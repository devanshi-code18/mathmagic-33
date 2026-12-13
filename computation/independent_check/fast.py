"""Level-synchronous exact DP (same model as core.py), parallel, for larger K, N.

Forward: canonical game-count-matrix orbits S_n for depths n = 0..D (D = Nmax-VL-1),
child index arrays (2P children per state, pair-major, outcome i-beats-j first).
Bottom: for target N, states at depth n_b = N-VL-1 get exact V_{VL+1} computed
vectorised from the posterior (no canonicalisation below n_b).
  W: from weights E_s = 2^{a_s} using exact block marginals (float64 BLAS, all
     integers < 2^52, checked):  S_x = sum_{s: top x} E_s,  T_xp = sum E_s [p],
     U_xpq = sum E_s [p][q]   ([p] = 1 iff p's first player is above its second).
  R: from exponents a_s with masked maxima.
Backward: V_n = max_p (V_{n+1}[child p, i wins] + V_{n+1}[child p, j wins]).
usage: python3 fast.py OBJ K NMIN NMAX [--vl 2] [--procs 24] [--nosym]
"""
import argparse
import json
import math
import os
import sys
import time

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np  # noqa: E402
from multiprocessing import Pool, get_context  # noqa: E402

from core import Game  # noqa: E402

G = None
NOSYM = False
LIM = float(2 ** 52)


def setup(obj, K, nosym):
    global G, NOSYM, Ab, Amask, FAC, K_, P_, BLK
    G = Game(K, obj)
    NOSYM = nosym
    K_, P_, BLK = K, G.P, G.blk
    A = G.inc[0::2]  # (P, nO) indicator i above j for pair p=(i,j)
    Amask = A.astype(bool)
    Ab = A.astype(np.float64).reshape(P_, K_, BLK)
    FAC = np.empty((2 * P_, G.nO), dtype=np.float64)
    FAC[0::2] = 1.0 + A
    FAC[1::2] = 2.0 - A


def canon(c):
    if NOSYM:
        return bytes(c)
    return G.canon(c)


def fw_chunk(keys):
    K = K_
    out = []
    for key in keys:
        c = list(key)
        lst = []
        for (i, j) in G.pairs:
            c[i * K + j] += 1
            lst.append(canon(c))
            c[i * K + j] -= 1
            c[j * K + i] += 1
            lst.append(canon(c))
            c[j * K + i] -= 1
        out.append(lst)
    return out


# ---------------- W bottom (exact block marginals) ----------------
def w_v(E, r):
    m = E.shape[0]
    K, P, blk = K_, P_, BLK
    if r >= 3:
        res = np.empty(m)
        step = max(1, 8 // (2 * P) ** (r - 3))
        for s0 in range(0, m, step):
            e = E[s0:s0 + step]
            mm = e.shape[0]
            ch = (e[:, None, :] * FAC[None]).reshape(mm * 2 * P, -1)
            v = w_v(ch, r - 1).reshape(mm, P, 2).sum(axis=2)
            res[s0:s0 + mm] = v.max(axis=1)
        return res
    Eb = E.reshape(m, K, blk)
    S = Eb.sum(axis=2)  # (m,K)
    if r == 0:
        return S.max(axis=1)
    # T[m,x,p]
    T = np.matmul(Eb.transpose(1, 0, 2), Ab.transpose(1, 2, 0)).transpose(1, 0, 2)
    if r == 1:
        v = (S[:, :, None] + T).max(axis=1) + (2 * S[:, :, None] - T).max(axis=1)  # (m,P)
        return v.max(axis=1)
    out = np.empty(m)
    step = max(1, (1 << 22) // (P * K * blk))
    for s0 in range(0, m, step):
        eb = Eb[s0:s0 + step]
        mm = eb.shape[0]
        X = eb[:, None, :, :] * Ab[None]  # (mm,P,K,blk)
        U = np.matmul(X.transpose(2, 0, 1, 3).reshape(K, mm * P, blk), Ab.transpose(1, 2, 0))
        U = U.reshape(K, mm, P, P).transpose(1, 2, 0, 3)  # [m,p,x,q]
        s = S[s0:s0 + mm]
        t = T[s0:s0 + mm]
        tp = t.transpose(0, 2, 1)  # [m,p,x]
        # outcome + : weights E(1+A_p)
        Sp = s[:, None, :] + tp  # [m,p,x]
        Tp = t[:, None, :, :] + U  # [m,p,x,q]
        vp = ((Sp[..., None] + Tp).max(axis=2) + (2 * Sp[..., None] - Tp).max(axis=2)).max(axis=2)
        # outcome - : weights E(2-A_p)
        Sm = 2 * s[:, None, :] - tp
        Tm = 2 * t[:, None, :, :] - U
        vm = ((Sm[..., None] + Tm).max(axis=2) + (2 * Sm[..., None] - Tm).max(axis=2)).max(axis=2)
        out[s0:s0 + mm] = (vp + vm).max(axis=1)
    return out


# ---------------- R bottom (masked maxima on exponents) ----------------
def r_v(a, r):
    m = a.shape[0]
    P = P_
    if r == 0:
        return np.left_shift(np.int64(1), a.max(axis=1).astype(np.int64))
    if r == 1:
        neg = np.int16(-30000)
        mp = np.where(Amask[None], a[:, None, :], neg).max(axis=2).astype(np.int64)
        mn = np.where(~Amask[None], a[:, None, :], neg).max(axis=2).astype(np.int64)
        one = np.int64(1)
        v = np.left_shift(one, np.maximum(mp + 1, mn)) + np.left_shift(one, np.maximum(mp, mn + 1))
        return v.max(axis=1)
    res = np.empty(m, dtype=np.int64)
    step = max(1, 1024 // (2 * P) ** (r - 1))
    for s0 in range(0, m, step):
        e = a[s0:s0 + step]
        mm = e.shape[0]
        ch = (e[:, None, :] + G.inc[None].astype(np.int16)).reshape(mm * 2 * P, -1)
        v = r_v(ch, r - 1).reshape(mm, P, 2).sum(axis=2)
        res[s0:s0 + mm] = v.max(axis=1)
    return res


def r_v1_closed(a):
    """R value with one game left: 2^M * (3 + [at least two orders attain M]).
    Proof: a pair splitting two maximisers gives 2^{M+1}+2^{M+1}; with a unique maximiser s*
    every pair gives 2^{M+1} (outcome agreeing with s*) + 2^M (others are <= M-1 before the game)."""
    M = a.max(axis=1)
    cnt = (a == M[:, None]).sum(axis=1)
    return np.left_shift(np.int64(1), M.astype(np.int64)) * (3 + (cnt >= 2))


def r_v_sub(a, inc, r, closed=True):
    """R value on a column subset of orders (inc: (2P, n) increments for these orders)."""
    m = a.shape[0]
    P = P_
    if r == 0:
        return np.left_shift(np.int64(1), a.max(axis=1).astype(np.int64))
    if r == 1 and closed:
        return r_v1_closed(a)
    if r == 1:
        neg = np.int16(-30000)
        msk = inc[0::2].astype(bool)
        mp = np.where(msk[None], a[:, None, :], neg).max(axis=2).astype(np.int64)
        mn = np.where(~msk[None], a[:, None, :], neg).max(axis=2).astype(np.int64)
        one = np.int64(1)
        v = np.left_shift(one, np.maximum(mp + 1, mn)) + np.left_shift(one, np.maximum(mp, mn + 1))
        return v.max(axis=1)
    res = np.empty(m, dtype=np.int64)
    step = max(1, (1 << 22) // ((2 * P) ** (r - 1) * max(1, a.shape[1])))
    for s0 in range(0, m, step):
        e = a[s0:s0 + step]
        mm = e.shape[0]
        ch = (e[:, None, :] + inc[None]).reshape(mm * 2 * P, -1)
        v = r_v_sub(ch, inc, r - 1, closed).reshape(mm, P, 2).sum(axis=2)
        res[s0:s0 + mm] = v.max(axis=1)
    return res


def bottom_chunk(args):
    keys, r = args
    C = np.frombuffer(b"".join(keys), dtype=np.uint8).reshape(len(keys), K_ * K_).astype(np.int64)
    out = []
    step = 32
    for s0 in range(0, len(keys), step):
        a = C[s0:s0 + step] @ G.above  # (m, nO) exponents
        if G.obj == "R":
            # exact pruning: after r games only orders within r of the current max can attain the max
            M = a.max(axis=1)
            for k in range(a.shape[0]):
                sel = a[k] >= M[k] - r
                out.append(int(r_v_sub(a[k, sel].astype(np.int16)[None, :], G.inc[:, sel].astype(np.int16), r)[0]))
            continue
        E = np.left_shift(np.int64(1), a).astype(np.float64)
        del a
        v = w_v(E, r)
        if not np.all(v < LIM) or not np.all(v == np.round(v)):
            raise RuntimeError("float exactness bound violated")
        out.extend(int(x) for x in v)
    return out


def chunks(lst, n):
    return [lst[i:i + n] for i in range(0, len(lst), n)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("obj")
    ap.add_argument("K", type=int)
    ap.add_argument("N0", type=int)
    ap.add_argument("N1", type=int)
    ap.add_argument("--vl", type=int, default=2)
    ap.add_argument("--procs", type=int, default=24)
    ap.add_argument("--chunk", type=int, default=0)
    ap.add_argument("--nosym", action="store_true")
    a = ap.parse_args()
    from friedman import FRIEDMAN

    setup(a.obj, a.K, a.nosym)
    K, P = a.K, G.P
    root = bytes(K * K)
    D = max(0, a.N1 - a.vl - 1)
    t0 = time.time()
    levels = [[canon(list(root))]]
    childidx = []
    pool = get_context("forkserver").Pool(a.procs, initializer=setup, initargs=(a.obj, a.K, a.nosym), maxtasksperchild=200)
    for n in range(D):
        keys = levels[n]
        cs = a.chunk or max(1, min(2000, len(keys) // (4 * a.procs) + 1))
        nxt = {}
        ch = np.empty((len(keys), 2 * P), dtype=np.int32)
        row = 0
        for res in pool.imap(fw_chunk, chunks(keys, cs)):
            for lst in res:
                for t, k in enumerate(lst):
                    idx = nxt.get(k)
                    if idx is None:
                        idx = len(nxt)
                        nxt[k] = idx
                    ch[row, t] = idx
                row += 1
        levels.append(list(nxt.keys()))
        del nxt
        childidx.append(ch)
        print(json.dumps({"forward_depth": n + 1, "states": len(levels[-1]), "secs": round(time.time() - t0, 1)}),
              file=sys.stderr, flush=True)
    for N in range(a.N0, a.N1 + 1):
        t1 = time.time()
        nb = max(0, N - a.vl - 1)
        r = N - nb
        keys = levels[nb]
        cs = a.chunk or max(1, min(256, len(keys) // (4 * a.procs) + 1))
        vals = []
        for res in pool.imap(bottom_chunk, [(c, r) for c in chunks(keys, cs)]):
            vals.extend(res)
        v = np.array(vals, dtype=np.int64) if max(vals) < 2 ** 62 else np.array(vals, dtype=object)
        for n in range(nb - 1, -1, -1):
            v = v[childidx[n]].reshape(-1, P, 2).sum(axis=2).max(axis=1)
        num = int(v[0])
        den = math.factorial(K) * 3 ** N
        from fractions import Fraction
        fr = Fraction(num, den)
        f = FRIEDMAN[a.obj].get((K, N))
        cmp = "n/a" if f is None else ("equal" if f == fr else ("BETTER_than_Friedman" if f < fr else "FRIEDMAN_IMPOSSIBLE"))
        print(json.dumps(dict(obj=a.obj, K=K, N=N, num=num, den=den, value=f"{fr.numerator}/{fr.denominator}",
                              dec=f"{float(fr):.10f}", friedman=(f"{f.numerator}/{f.denominator}" if f else None),
                              cmp=cmp, states=sum(len(levels[n]) for n in range(nb + 1)), canon_calls=0,
                              bottom_states=len(keys), secs=round(time.time() - t1, 2), engine="fast",
                              vl=a.vl, nosym=a.nosym)), flush=True)
    pool.close()


if __name__ == "__main__":
    main()
