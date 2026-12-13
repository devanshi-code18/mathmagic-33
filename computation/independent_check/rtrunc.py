"""R (full ranking) exact DP over TRUNCATED posterior states, independent of the d-reduction.

With r games left and current max exponent M = max_s a_s, an order with a_s <= M - r can
never exceed the final maximum (it gains at most r, the current leader gains >= 0), so the
value depends only on L = {(s, l_s)}: orders with a_s >= M - r + 1 and their levels
l_s = a_s - (M - r + 1) in [0, r-1].  F(c, r) = 2^{M-r+1} H(L, r) with
  H(L, r) = max_pair sum_outcome 2^{t} H(L', r-1),
  l'_s = l_s + [s agrees with outcome], m' = max l', t = m' - r + 2,
  L' = {(s, l'_s - t) : l'_s >= t}   (closed: dropped orders stay irrelevant).
Bottom (r <= R0): H(L, r) = exact sum_h max_{s in L} 2^{l_s + b_s(h)} (fast.r_v_sub, with the
closed-form one-game value).  Symmetry: player relabelling and order reversal, canonical form
= minimum over signature-respecting relabellings (both orientations) of the sorted codes.
usage: python3 rtrunc.py K NMIN NMAX [--r0 3] [--procs 24]
"""
import argparse
import json
import math
import os
import sys
import time
from fractions import Fraction

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import itertools  # noqa: E402
import zlib  # noqa: E402

import numpy as np  # noqa: E402
from multiprocessing import get_context  # noqa: E402

import fast  # noqa: E402

V3_CLOSED = True
K_ = None
WORK = f"/tmp/m2work/{os.getpid()}"
ORD = POS = AB = INC16 = LW = None


def setup(K):
    global K_, ORD, POS, AB, INC16, LW, P_, NO
    fast.setup("R", K, False)
    G = fast.G
    K_ = K
    ORD = np.array(G.orders, dtype=np.int64)  # (nO, K) player at position
    POS = G.rank  # (nO, K) position of player
    AB = G.inc[0::2].astype(np.int64)  # (P, nO) 1 iff i above j
    INC16 = G.inc.astype(np.int16)
    LW = np.array([math.factorial(K - 1 - k) for k in range(K)], dtype=np.int64)
    P_ = G.P
    NO = G.nO
    load_permmap(K)


def load_permmap(K):
    """PERMMAP[pi, s] = index of order (pi[s_0], ..., pi[s_{K-1}]) (pi given by its order index);
    REV[s] = index of reversed order.  Built once per K, memory-mapped (shared page cache)."""
    global PERMMAP, REV
    path = f"/tmp/m2_permmap_K{K}.npy"
    if not os.path.exists(path):
        base = K ** np.arange(K - 1, -1, -1)
        tbl = np.full(K ** K, -1, dtype=np.int64)
        tbl[ORD @ base] = np.arange(NO)
        pm = np.empty((NO, NO), dtype=np.int16)
        for pi in range(NO):
            pm[pi] = tbl[ORD[pi][ORD] @ base]
        tmp = path + f".tmp{os.getpid()}"
        np.save(tmp, pm)
        os.replace(tmp + ".npy", path)
    PERMMAP = np.load(path, mmap_mode="r")
    REV = lehmer(ORD[:, ::-1])


def lehmer(O):
    """O: (m, K) orders as player tuples -> lexicographic index (matches itertools order)."""
    K = K_
    less = O[:, None, :] < O[:, :, None]  # [a,k,j] = O[a,j] < O[a,k]
    tri = np.triu(np.ones((K, K), dtype=bool), 1)
    cnt = (less & tri[None]).sum(axis=2)
    return cnt @ LW


LV = 128  # code = idx * LV + level, levels < LV (set per solve)
CDT = np.int32


def set_code(lv, nO):
    global LV, CDT
    LV = lv
    CDT = np.uint16 if nO * lv < 65536 else np.int32


def encode(idx, lev):
    codes = np.sort(idx * LV + lev).astype(CDT)
    return codes.tobytes()


def pack(raw):
    """storage form of a canonical key: delta-encode the sorted codes, zlib (deterministic, injective)."""
    c = np.frombuffer(raw, dtype=CDT)
    d = np.empty_like(c)
    if len(c):
        d[0] = c[0]
        d[1:] = np.diff(c)
    return zlib.compress(d.tobytes(), 1)


def decode(key):
    d = np.frombuffer(zlib.decompress(key), dtype=CDT).astype(np.int64)
    codes = np.cumsum(d)
    return codes // LV, codes % LV


def canon(idx, lev):
    K = K_
    O = ORD[idx]  # (m, K)
    nlev = int(lev.max()) + 1
    best = None
    for rev in (False, True):
        Oc = O[:, ::-1] if rev else O
        # player signature: histogram over (level, position)
        posx = np.empty_like(Oc)
        posx[np.arange(len(idx))[:, None], Oc] = np.arange(K)[None, :]  # posx[a, x] = position of x
        code = (np.arange(K)[None, :] * (nlev * K) + lev[:, None] * K + posx).ravel()
        H = np.bincount(code, minlength=K * nlev * K).reshape(K, nlev * K)
        rows = [tuple(H[x]) for x in range(K)]
        order = sorted(range(K), key=lambda x: rows[x])
        groups = []
        for x in order:
            if groups and rows[groups[-1][0]] == rows[x]:
                groups[-1].append(x)
            else:
                groups.append([x])
        src = REV[idx] if rev else idx
        for parts in itertools.product(*[itertools.permutations(g) for g in groups]):
            p = [x for part in parts for x in part]  # new label a <- old player p[a]
            inv = np.empty(K, dtype=np.int64)
            inv[p] = np.arange(K)
            pi = int(lehmer(inv[None, :])[0])
            key = encode(PERMMAP[pi, src].astype(np.int64), lev)
            if best is None or key < best:
                best = key
    return best


SENT = np.int64(2 ** 40)


def children_canon(idx, lev, r):
    """canonical keys and exponents of all 2P children of state (idx, lev) with r games left.
    Same keys as canon() on each child (tie-free children batched, others via canon())."""
    K = K_
    m = len(idx)
    P2 = 2 * P_
    A = AB[:, idx]
    beta = np.empty((P2, m), dtype=np.int64)
    beta[0::2] = A
    beta[1::2] = 1 - A
    l2 = lev[None, :] + beta
    t = l2.max(axis=1) - r + 2
    keep = l2 >= t[:, None]
    cl = l2 - t[:, None]
    NL = max(1, int(cl.max()) + 1)
    posx = POS[idx]  # (m, K)
    ci, ai = np.nonzero(keep)
    lv_k = cl[ci, ai]
    xs = np.arange(K)
    base = (lv_k * K)[:, None] + 0 * xs[None, :]
    c0 = ((ci * 2)[:, None] * K + xs[None, :]) * (NL * K) + base + posx[ai]
    c1 = ((ci * 2 + 1)[:, None] * K + xs[None, :]) * (NL * K) + base + (K - 1 - posx[ai])
    H = np.bincount(np.concatenate([c0.ravel(), c1.ravel()]), minlength=P2 * 2 * K * NL * K)
    H = H.reshape(P2 * 2 * K, NL * K)
    _, rid = np.unique(H, axis=0, return_inverse=True)
    rid = rid.reshape(P2, 2, K)
    order = np.argsort(rid, axis=2, kind="stable")
    srt = np.take_along_axis(rid, order, axis=2)
    tie = (srt[:, :, 1:] == srt[:, :, :-1]).any(axis=2).any(axis=1)  # (P2,)
    inv = np.empty_like(order)
    np.put_along_axis(inv, order, np.broadcast_to(xs, order.shape), axis=2)
    good = np.nonzero(~tie)[0]
    keys = [None] * P2
    if len(good):
        pis = lehmer(inv[good].reshape(-1, K)).reshape(len(good), 2)
        src = np.stack([idx, REV[idx]])  # (2, m)
        idx2 = PERMMAP[pis[:, :, None], src[None, :, :]].astype(np.int64)  # (G, 2, m)
        codes = idx2 * LV + cl[good][:, None, :]
        codes = np.where(keep[good][:, None, :], codes, SENT)
        codes.sort(axis=2)
        cnt = keep[good].sum(axis=1)
        for gi, c in enumerate(good):
            k0 = codes[gi, 0, :cnt[gi]].astype(CDT).tobytes()
            k1 = codes[gi, 1, :cnt[gi]].astype(CDT).tobytes()
            keys[c] = k0 if k0 < k1 else k1
    for c in np.nonzero(tie)[0]:
        kp = keep[c]
        keys[c] = canon(idx[kp], cl[c][kp])
    return keys, t


def fw_chunk(args):
    keys, r, lv = args
    set_code(lv, NO)
    uniq = {}
    rows = []
    for key in keys:
        idx, lev = decode(key)
        ks, ts = children_canon(idx, lev, r)
        row = []
        for k, t in zip(ks, ts):
            k = pack(k)
            u = uniq.get(k)
            if u is None:
                u = len(uniq)
                uniq[k] = u
            row.append((u, int(t)))
        rows.append(row)
    return list(uniq.keys()), rows


def r_v2_closed(a, inc):
    """exact R value with two games left, from top-two-level counts split by each pair.
    a: (n, m) exponents; inc: (2P, m) with inc[2p] = 1 iff order agrees with 'i beats j'."""
    M = a.max(axis=1)
    l0 = (a == M[:, None]).astype(np.int64)
    l1 = (a == (M - 1)[:, None]).astype(np.int64)
    Ap = inc[0::2].astype(np.int64).T  # (m, P)
    n0p = l0 @ Ap
    n0m = l0.sum(axis=1)[:, None] - n0p
    n1p = l1 @ Ap
    n1m = l1.sum(axis=1)[:, None] - n1p
    Mc = M.astype(np.int64)[:, None]
    up_p = n0p >= 1
    Mp = np.where(up_p, Mc + 1, Mc)
    cp = np.where(up_p, n0p, n0m + n1p)
    up_m = n0m >= 1
    Mm = np.where(up_m, Mc + 1, Mc)
    cm = np.where(up_m, n0m, n0p + n1m)
    one = np.int64(1)
    v = np.left_shift(one, Mp) * (3 + (cp >= 2)) + np.left_shift(one, Mm) * (3 + (cm >= 2))
    return v.max(axis=1)


def r_v3_closed(a, inc):
    """exact R value with three games left, from the top three levels split by pairs of pairs.
    For each first pair p and outcome, the child's top two levels are unions of parent cells
    (level t in {0,1,2}, orientation of p, orientation of q); V2 of the child then follows from
    the closed form used in r_v2_closed."""
    n, m = a.shape
    Ap = inc[0::2].astype(np.float64)  # (P, m)
    P = Ap.shape[0]
    M = a.max(axis=1).astype(np.int64)
    Z = np.empty((3, n), dtype=np.int64)
    T = np.empty((3, n, P), dtype=np.int64)
    U = np.empty((3, n, P, P), dtype=np.int64)
    for t in range(3):
        Lt = (a == (M - t)[:, None]).astype(np.float64)  # (n, m)
        Z[t] = Lt.sum(axis=1).astype(np.int64)
        T[t] = np.rint(Lt @ Ap.T).astype(np.int64)
        X = Lt[:, None, :] * Ap[None]  # (n, P, m)
        U[t] = np.rint(X @ Ap.T).astype(np.int64)  # (n, P, P) [p, q]

    def C(t, sp, sq):
        """counts of level t with orientation sp of p and sq of q, shape (n, P, P) [p, q]."""
        Tp = T[t][:, :, None]
        Tq = T[t][:, None, :]
        u = U[t]
        if sp == 1 and sq == 1:
            return u
        if sp == 1 and sq == 0:
            return Tp - u
        if sp == 0 and sq == 1:
            return Tq - u
        return Z[t][:, None, None] - Tp - Tq + u

    one = np.int64(1)
    best = None
    tot = None
    for g in (1, 0):  # outcome: orders with A_p = g gain a point
        top_g = T[0] if g == 1 else (Z[0][:, None] - T[0])  # (n, P): #{level0, A_p = g}
        up = (top_g >= 1)[:, :, None]  # (n, P, 1)
        Mb = M[:, None, None] + up.astype(np.int64)
        res = {}
        for sq in (1, 0):
            # level-0 / level-1 counts of the child restricted to A_q = sq
            l0_up = C(0, g, sq)
            l1_up = C(0, 1 - g, sq) + C(1, g, sq)
            l0_fl = C(0, 1 - g, sq) + C(1, g, sq)
            l1_fl = C(1, 1 - g, sq) + C(2, g, sq)
            res[("0", sq)] = np.where(up, l0_up, l0_fl)
            res[("1", sq)] = np.where(up, l1_up, l1_fl)
        n0p, n0m, n1p, n1m = res[("0", 1)], res[("0", 0)], res[("1", 1)], res[("1", 0)]
        upp = n0p >= 1
        Mp = np.where(upp, Mb + 1, Mb)
        cp = np.where(upp, n0p, n0m + n1p)
        upm = n0m >= 1
        Mm = np.where(upm, Mb + 1, Mb)
        cm = np.where(upm, n0m, n0p + n1m)
        v2 = (np.left_shift(one, Mp) * (3 + (cp >= 2)) + np.left_shift(one, Mm) * (3 + (cm >= 2))).max(axis=2)  # (n, P)
        tot = v2 if tot is None else tot + v2
    return tot.max(axis=1)


def r_h(a, inc, r):
    """exact sum over outcome sequences of max_s 2^{a_s + b_s}, optimised over r games."""
    if r == 0:
        return np.left_shift(np.int64(1), a.max(axis=1).astype(np.int64))
    if r == 1:
        return fast.r_v1_closed(a)
    if r == 2:
        return r_v2_closed(a, inc)
    if r == 3 and V3_CLOSED:
        out = np.empty(a.shape[0], dtype=np.int64)
        for s0 in range(0, a.shape[0], 64):
            out[s0:s0 + 64] = r_v3_closed(a[s0:s0 + 64], inc)
        return out
    n, m = a.shape
    P2 = inc.shape[0]
    res = np.empty(n, dtype=np.int64)
    step = max(1, (1 << 22) // (P2 ** (r - 2) * max(1, m)))
    for s0 in range(0, n, step):
        e = a[s0:s0 + step]
        k = e.shape[0]
        ch = (e[:, None, :] + inc[None]).reshape(k * P2, m)
        v = r_h(ch, inc, r - 1).reshape(k, P2 // 2, 2).sum(axis=2)
        res[s0:s0 + k] = v.max(axis=1)
    return res


def bottom_chunk(args):
    keys, r, lv = args
    set_code(lv, NO)
    out = []
    for key in keys:
        idx, lev = decode(key)
        v = r_h(lev.astype(np.int16)[None, :], INC16[:, idx], r)[0]
        out.append(int(v))
    return out


def chunks(lst, n):
    return [lst[i:i + n] for i in range(0, len(lst), n)]


def solve(K, N, r0, pool, procs, log):
    nO = math.factorial(K)
    if N == 0:
        return Fraction(1, nO), [1]
    lv = max(N, 2)
    set_code(lv, nO)
    idx0 = np.arange(nO, dtype=np.int64)
    root = pack(canon(idx0, np.full(nO, N - 1, dtype=np.int64)))
    levels = [[root]]
    sizes = [1]
    links = []  # per level: (child index array (S, 2P), exponent array (S, 2P))
    t0 = time.time()
    n = 0
    while N - n > r0 and N - n > 1:
        r = N - n
        keys = levels[n]
        cs = max(1, min(500, len(keys) // (4 * procs) + 1))
        nxt = {}
        ch = np.empty((len(keys), 2 * P_), dtype=np.int32)
        ex = np.empty((len(keys), 2 * P_), dtype=np.int8)
        row = 0
        for ukeys, rows in pool.imap(fw_chunk, [(c, r, lv) for c in chunks(keys, cs)]):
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
        levels[n] = None  # free processed level
        levels.append(list(nxt.keys()))
        del nxt
        sizes.append(len(levels[-1]))
        lp = os.path.join(WORK, f"links_N{N}_d{n}.npz")
        np.savez(lp, ch=ch, ex=ex)
        del ch, ex
        links.append(lp)
        n += 1
        log({"N": N, "depth": n, "r": N - n, "states": len(levels[n]),
             "avg_key_bytes": round(sum(len(k) for k in levels[n]) / len(levels[n]), 1),
             "secs": round(time.time() - t0, 1)})
    r = N - n
    keys = levels[n]
    cs = max(1, min(200, len(keys) // (4 * procs) + 1))
    vals = []
    for res in pool.imap(bottom_chunk, [(c, r, lv) for c in chunks(keys, cs)]):
        vals.extend(res)
    v = vals
    for m in range(n - 1, -1, -1):
        z = np.load(links[m])
        ch, ex = z["ch"], z["ex"]
        os.remove(links[m])
        vmax = max(v)
        if vmax.bit_length() + int(ex.max()) + 2 < 63:
            va = np.array(v, dtype=np.int64)
            w = np.left_shift(va[ch], ex.astype(np.int64))
            v = [int(x) for x in w.reshape(-1, P_, 2).sum(axis=2).max(axis=1)]
            continue
        nv = []
        for row in range(ch.shape[0]):
            best = -1
            for p in range(P_):
                s = (v[ch[row, 2 * p]] << int(ex[row, 2 * p])) + (v[ch[row, 2 * p + 1]] << int(ex[row, 2 * p + 1]))
                if s > best:
                    best = s
            nv.append(best)
        v = nv
    H = v[0]
    # F(root, N) = 2^{M - N + 1} H with M = 0
    return Fraction(H, 2 ** (N - 1) * nO * 3 ** N), sizes


def _write_keys(fh, keys):
    for k in keys:
        fh.write(len(k).to_bytes(4, "little"))
        fh.write(k)


def _read_batches(path, batch):
    out = []
    with open(path, "rb") as fh:
        while True:
            h = fh.read(4)
            if not h:
                break
            out.append(fh.read(int.from_bytes(h, "little")))
            if len(out) >= batch:
                yield out
                out = []
    if out:
        yield out


def solve_disk(K, N, r0, pool, procs, log, batch=200000):
    """Same recursion as solve(); frontier keys live on disk and the dedupe dict is keyed by a
    128-bit BLAKE2b digest of the canonical key (collision probability < 1e-20 at 1e8 keys)."""
    import hashlib
    nO = math.factorial(K)
    lv = max(N, 2)
    set_code(lv, nO)
    idx0 = np.arange(nO, dtype=np.int64)
    root = pack(canon(idx0, np.full(nO, N - 1, dtype=np.int64)))
    path = os.path.join(WORK, f"lev_N{N}_d0.bin")
    with open(path, "wb") as fh:
        _write_keys(fh, [root])
    sizes = [1]
    links = []
    t0 = time.time()
    n = 0
    while N - n > r0 and N - n > 1:
        r = N - n
        npath = os.path.join(WORK, f"lev_N{N}_d{n + 1}.bin")
        nxt = {}
        chs, exs = [], []
        with open(npath, "wb") as out:
            for keys in _read_batches(path, batch):
                cs = max(1, min(500, len(keys) // (4 * procs) + 1))
                ch = np.empty((len(keys), 2 * P_), dtype=np.int32)
                ex = np.empty((len(keys), 2 * P_), dtype=np.int8)
                row = 0
                for ukeys, rows in pool.imap(fw_chunk, [(c, r, lv) for c in chunks(keys, cs)]):
                    gidx = []
                    for k in ukeys:
                        d = hashlib.blake2b(k, digest_size=16).digest()
                        i = nxt.get(d)
                        if i is None:
                            i = len(nxt)
                            nxt[d] = i
                            out.write(len(k).to_bytes(4, "little"))
                            out.write(k)
                        gidx.append(i)
                    for rw in rows:
                        for t, (u, e) in enumerate(rw):
                            ch[row, t] = gidx[u]
                            ex[row, t] = e
                        row += 1
                chs.append(ch)
                exs.append(ex)
        os.remove(path)
        path = npath
        sizes.append(len(nxt))
        del nxt
        lp = os.path.join(WORK, f"links_N{N}_d{n}.npz")
        np.savez(lp, ch=np.concatenate(chs), ex=np.concatenate(exs))
        del chs, exs
        links.append(lp)
        n += 1
        log({"N": N, "depth": n, "r": N - n, "states": sizes[-1], "secs": round(time.time() - t0, 1), "disk": True})
    r = N - n
    vals = []
    for keys in _read_batches(path, batch):
        cs = max(1, min(200, len(keys) // (4 * procs) + 1))
        for res in pool.imap(bottom_chunk, [(c, r, lv) for c in chunks(keys, cs)]):
            vals.extend(res)
    os.remove(path)
    v = vals
    for m in range(n - 1, -1, -1):
        z = np.load(links[m])
        ch, ex = z["ch"], z["ex"]
        os.remove(links[m])
        vmax = max(v)
        if vmax.bit_length() + int(ex.max()) + 2 < 63:
            va = np.array(v, dtype=np.int64)
            w = np.left_shift(va[ch], ex.astype(np.int64))
            v = [int(x) for x in w.reshape(-1, P_, 2).sum(axis=2).max(axis=1)]
            continue
        nv = []
        for row in range(ch.shape[0]):
            best = -1
            for p in range(P_):
                s_ = (v[ch[row, 2 * p]] << int(ex[row, 2 * p])) + (v[ch[row, 2 * p + 1]] << int(ex[row, 2 * p + 1]))
                if s_ > best:
                    best = s_
            nv.append(best)
        v = nv
    return Fraction(v[0], 2 ** (N - 1) * nO * 3 ** N), sizes


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("K", type=int)
    ap.add_argument("N0", type=int)
    ap.add_argument("N1", type=int)
    ap.add_argument("--r0", type=int, default=3)
    ap.add_argument("--procs", type=int, default=16)
    ap.add_argument("--disk", action="store_true")
    a = ap.parse_args()
    setup(a.K)
    os.makedirs(WORK, exist_ok=True)
    from friedman import FRIEDMAN
    pool = get_context("forkserver").Pool(a.procs, initializer=setup, initargs=(a.K,), maxtasksperchild=500)

    def log(d):
        print(json.dumps(d), file=sys.stderr, flush=True)

    for N in range(a.N0, a.N1 + 1):
        t = time.time()
        if a.disk and N > 0:
            fr, sizes = solve_disk(a.K, N, a.r0, pool, a.procs, log)
        else:
            fr, sizes = solve(a.K, N, a.r0, pool, a.procs, log)
        f = FRIEDMAN["R"].get((a.K, N))
        cmp = "n/a" if f is None else ("equal" if f == fr else ("BETTER_than_Friedman" if f < fr else "FRIEDMAN_IMPOSSIBLE"))
        print(json.dumps(dict(obj="R", K=a.K, N=N, value=f"{fr.numerator}/{fr.denominator}", dec=f"{float(fr):.10f}",
                              friedman=(f"{f.numerator}/{f.denominator}" if f else None), cmp=cmp,
                              states=sum(sizes), canon_calls=0, level_sizes=sizes, secs=round(time.time() - t, 2),
                              engine="rtrunc", r0=a.r0, disk=a.disk)), flush=True)
    pool.close()


if __name__ == "__main__":
    main()
