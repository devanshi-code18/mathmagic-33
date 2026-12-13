"""W (winner) exact DP over normalised posterior exponent vectors (independent of the d-reduction).

State: e_s = a_s - min_t a_t over all K! orders (posterior likelihood vector up to scale),
canonical up to player relabelling (no reversal symmetry for W).  With r games left:
  F(c, r) = 2^{min a} H(e, r),  H(e, r) = max_pair sum_outcome 2^{t} H(e + inc - t, r-1),
  t = min(e + inc) in {0, 1};  bottom r <= R0: exact block marginals (integer arithmetic,
  int64 when the bound allows, Python ints otherwise).
usage: python3 wpost.py K NMIN NMAX [--r0 2] [--procs 16]
"""
import argparse
import itertools
import json
import zlib
import math
import os
import sys
import time
from fractions import Fraction

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import numpy as np  # noqa: E402
from multiprocessing import get_context  # noqa: E402

import fast  # noqa: E402
import rtrunc  # noqa: E402

K_ = None


def setup(K):
    global K_, P_, NO, BLK, INC, ABI, POS, PERMMAP
    rtrunc.setup(K)  # builds ORD, POS, PERMMAP (W-independent tables)
    fast.setup("W", K, False)
    K_ = K
    P_ = fast.G.P
    NO = fast.G.nO
    BLK = fast.G.blk
    INC = fast.G.inc.astype(np.int64)  # (2P, nO)
    ABI = INC[0::2].reshape(P_, K, BLK)
    POS = rtrunc.POS
    PERMMAP = rtrunc.PERMMAP


def canon(e):
    """canonical bytes of exponent vector e (nO,) under relabelling."""
    K = K_
    nl = int(e.max()) + 1
    code = (np.arange(K)[None, :] * (nl * K) + e[:, None] * K + POS).ravel()
    H = np.bincount(code, minlength=K * nl * K).reshape(K, nl * K)
    rows = [tuple(H[x]) for x in range(K)]
    order = sorted(range(K), key=lambda x: rows[x])
    groups = []
    for x in order:
        if groups and rows[groups[-1][0]] == rows[x]:
            groups[-1].append(x)
        else:
            groups.append([x])
    best = None
    out = np.empty(NO, dtype=np.uint8)
    for parts in itertools.product(*[itertools.permutations(g) for g in groups]):
        p = [x for part in parts for x in part]
        inv = np.empty(K, dtype=np.int64)
        inv[p] = np.arange(K)
        pi = int(rtrunc.lehmer(inv[None, :])[0])
        out[PERMMAP[pi]] = e
        key = out.tobytes()
        if best is None or key < best:
            best = key
    return best


def unpack(key):
    return np.frombuffer(zlib.decompress(key), dtype=np.uint8).astype(np.int64)


def children(key):
    e = unpack(key)
    ch = e[None, :] + INC
    t = ch.min(axis=1)
    ch -= t[:, None]
    return [zlib.compress(canon(ch[c]), 1) for c in range(2 * P_)], t


def fw_chunk(args):
    keys, = args
    uniq = {}
    rows = []
    for key in keys:
        ks, ts = children(key)
        row = []
        for k, t in zip(ks, ts):
            u = uniq.get(k)
            if u is None:
                u = len(uniq)
                uniq[k] = u
            row.append((u, int(t)))
        rows.append(row)
    return list(uniq.keys()), rows


# ---------- exact bottom: block marginals in integer arithmetic ----------
def w_exact(E, r):
    """E: (m, nO) integer weights 2^{e_s} (int64 or object). exact optimal value with r games."""
    m = E.shape[0]
    K, P, blk = K_, P_, BLK
    if r >= 3:
        res = []
        for i in range(m):
            ch = E[i][None, :] * np.where(INC == 1, 2, 1).astype(E.dtype)  # (2P, nO)
            # outcome rows: inc=1 -> weight x2, inc=0 -> x1 ; matches (1 + [agree])
            v = w_exact(ch, r - 1).reshape(P, 2).sum(axis=1)
            res.append(v.max())
        return np.array(res, dtype=E.dtype)
    Eb = E.reshape(m, K, blk)
    S = Eb.sum(axis=2)
    if r == 0:
        return S.max(axis=1)
    Ab = ABI.astype(E.dtype)
    T = np.matmul(Eb.transpose(1, 0, 2), Ab.transpose(1, 2, 0)).transpose(1, 0, 2)  # (m,K,P)
    if r == 1:
        v = (S[:, :, None] + T).max(axis=1) + (2 * S[:, :, None] - T).max(axis=1)
        return v.max(axis=1)
    X = Eb[:, None, :, :] * Ab[None]
    U = np.matmul(X.transpose(2, 0, 1, 3).reshape(K, m * P, blk), Ab.transpose(1, 2, 0))
    U = U.reshape(K, m, P, P).transpose(1, 2, 0, 3)  # [m,p,x,q]
    tp = T.transpose(0, 2, 1)
    Sp = S[:, None, :] + tp
    Tp = T[:, None, :, :] + U
    vp = ((Sp[..., None] + Tp).max(axis=2) + (2 * Sp[..., None] - Tp).max(axis=2)).max(axis=2)
    Sm = 2 * S[:, None, :] - tp
    Tm = 2 * T[:, None, :, :] - U
    vm = ((Sm[..., None] + Tm).max(axis=2) + (2 * Sm[..., None] - Tm).max(axis=2)).max(axis=2)
    return (vp + vm).max(axis=1)


def bottom_chunk(args):
    keys, r = args
    out = []
    for key in keys:
        e = unpack(key)
        bits = int(e.max()) + 2 * r + int(NO).bit_length() + 3
        if bits < 50:  # float64 BLAS path, every intermediate is an integer < 2^50: exact
            E = np.ldexp(1.0, e)[None, :]
            v = w_exact(E, r)[0]
            assert v == round(v) and v < 2.0 ** 50
            out.append(int(v))
            continue
        if bits < 62:
            E = np.left_shift(np.int64(1), e)[None, :]
        else:
            E = np.array([1 << int(x) for x in e], dtype=object)[None, :]
        out.append(int(w_exact(E, r)[0]))
    return out


def chunks(lst, n):
    return [lst[i:i + n] for i in range(0, len(lst), n)]


def solve(K, N, r0, pool, procs, log, work):
    nO = math.factorial(K)
    root = zlib.compress(canon(np.zeros(nO, dtype=np.int64)), 1)
    levels = [root]
    links = []
    sizes = [1]
    t0 = time.time()
    n = 0
    keys = [root]
    while N - n > r0:
        cs = max(1, min(1000, len(keys) // (4 * procs) + 1))
        nxt = {}
        ch = np.empty((len(keys), 2 * P_), dtype=np.int32)
        ex = np.empty((len(keys), 2 * P_), dtype=np.int8)
        row = 0
        for ukeys, rows in pool.imap(fw_chunk, [(c,) for c in chunks(keys, cs)]):
            gidx = []
            for k in ukeys:
                i = nxt.get(k)
                if i is None:
                    i = len(nxt)
                    nxt[k] = i
                gidx.append(i)
            for rw in rows:
                for t, (u, e) in enumerate(rw):
                    ch[row, t] = gidx[u]
                    ex[row, t] = e
                row += 1
        keys = list(nxt.keys())
        del nxt
        sizes.append(len(keys))
        lp = os.path.join(work, f"wlinks_N{N}_d{n}.npz")
        np.savez(lp, ch=ch, ex=ex)
        del ch, ex
        links.append(lp)
        n += 1
        log({"N": N, "depth": n, "r": N - n, "states": len(keys), "secs": round(time.time() - t0, 1)})
    r = N - n
    cs = max(1, min(200, len(keys) // (4 * procs) + 1))
    vals = []
    for res in pool.imap(bottom_chunk, [(c, r) for c in chunks(keys, cs)]):
        vals.extend(res)
    v = vals
    for m in range(n - 1, -1, -1):
        z = np.load(links[m])
        ch, ex = z["ch"], z["ex"]
        os.remove(links[m])
        vmax = max(v)
        if vmax.bit_length() + 3 < 62:
            va = np.array(v, dtype=np.int64)
            w = np.left_shift(va[ch], ex.astype(np.int64))
            v = [int(x) for x in w.reshape(-1, P_, 2).sum(axis=2).max(axis=1)]
            continue
        nv = []
        for rr in range(ch.shape[0]):
            best = -1
            for p in range(P_):
                s = (v[ch[rr, 2 * p]] << int(ex[rr, 2 * p])) + (v[ch[rr, 2 * p + 1]] << int(ex[rr, 2 * p + 1]))
                if s > best:
                    best = s
            nv.append(best)
        v = nv
    return Fraction(v[0], nO * 3 ** N), sizes


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("K", type=int)
    ap.add_argument("N0", type=int)
    ap.add_argument("N1", type=int)
    ap.add_argument("--r0", type=int, default=2)
    ap.add_argument("--procs", type=int, default=16)
    a = ap.parse_args()
    setup(a.K)
    work = f"/tmp/m2work/w{os.getpid()}"
    os.makedirs(work, exist_ok=True)
    from friedman import FRIEDMAN
    pool = get_context("forkserver").Pool(a.procs, initializer=setup, initargs=(a.K,), maxtasksperchild=500)

    def log(d):
        print(json.dumps(d), file=sys.stderr, flush=True)

    for N in range(a.N0, a.N1 + 1):
        t = time.time()
        fr, sizes = solve(a.K, N, a.r0, pool, a.procs, log, work)
        f = FRIEDMAN["W"].get((a.K, N))
        cmp = "n/a" if f is None else ("equal" if f == fr else ("BETTER_than_Friedman" if f < fr else "FRIEDMAN_IMPOSSIBLE"))
        print(json.dumps(dict(obj="W", K=a.K, N=N, value=f"{fr.numerator}/{fr.denominator}", dec=f"{float(fr):.10f}",
                              friedman=(f"{f.numerator}/{f.denominator}" if f else None), cmp=cmp,
                              states=sum(sizes), canon_calls=0, level_sizes=sizes, secs=round(time.time() - t, 2),
                              engine="wpost", r0=a.r0)), flush=True)
    pool.close()


if __name__ == "__main__":
    main()
