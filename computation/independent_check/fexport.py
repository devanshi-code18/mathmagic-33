"""Export an optimal strategy tree using the fast engine (for large K, N).
usage: python3 fexport.py OBJ K N out.json [--procs 16] [--letters]
Ties between pairs: first pair in (0,1),(0,2),...,(K-2,K-1) order."""
import argparse
import json
import math
import sys
from fractions import Fraction
from multiprocessing import Pool, get_context

import numpy as np

import fast
from fast import bottom_chunk, canon, chunks, fw_chunk, setup


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("obj")
    ap.add_argument("K", type=int)
    ap.add_argument("N", type=int)
    ap.add_argument("out")
    ap.add_argument("--vl", type=int, default=2)
    ap.add_argument("--procs", type=int, default=16)
    ap.add_argument("--letters", action="store_true")
    a = ap.parse_args()
    setup(a.obj, a.K, False)
    G = fast.G
    K, P, N = a.K, G.P, a.N
    nb = max(0, N - a.vl - 1)
    pool = get_context("forkserver").Pool(a.procs, initializer=setup, initargs=(a.obj, a.K, False), maxtasksperchild=200)
    levels = [[canon(list(bytes(K * K)))]]
    childidx = []
    for n in range(nb):
        keys = levels[n]
        nxt = {}
        ch = np.empty((len(keys), 2 * P), dtype=np.int32)
        row = 0
        cs = max(1, min(2000, len(keys) // (4 * a.procs) + 1))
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
        childidx.append(ch)
    r = N - nb
    keys = levels[nb]
    cs = max(1, min(256, len(keys) // (4 * a.procs) + 1))
    vals = []
    for res in pool.imap(bottom_chunk, [(c, r) for c in chunks(keys, cs)]):
        vals.extend(res)
    V = [None] * (nb + 1)
    V[nb] = np.array(vals, dtype=np.int64)
    for n in range(nb - 1, -1, -1):
        V[n] = V[n + 1][childidx[n]].reshape(-1, P, 2).sum(axis=2).max(axis=1)
    pool.close()
    index = [{k: i for i, k in enumerate(levels[n])} for n in range(nb + 1)]
    lab = (lambda x: chr(ord("A") + x)) if a.letters else (lambda x: x)

    def child_vals_bottom(c, rr):
        """values (2P,) of the 2P children of c, each with rr-1 games left, exact."""
        cc = np.array(c, dtype=np.int64)
        av = cc @ G.above
        ch = av[None, :] + G.inc
        if a.obj == "R":
            out = []
            for row in ch:
                M = row.max()
                sel = row >= M - (rr - 1)
                out.append(int(fast.r_v_sub(row[sel].astype(np.int16)[None, :],
                                            G.inc[:, sel].astype(np.int16), rr - 1)[0]))
            return out
        E = np.left_shift(np.int64(1), ch).astype(np.float64)
        v = fast.w_v(E, rr - 1)
        assert np.all(v == np.round(v)) and np.all(v < 2.0 ** 52)
        return [int(x) for x in v]

    def node(c, n):
        rr = N - n
        if rr == 0:
            gs = G.best_guess(c)
            return {"guess": [lab(x) for x in gs] if a.obj == "R" else lab(gs)}
        kids = []
        for (i, j) in G.pairs:
            c1 = list(c)
            c1[i * K + j] += 1
            c2 = list(c)
            c2[j * K + i] += 1
            kids += [c1, c2]
        if n < nb:
            cv = [int(V[n + 1][index[n + 1][canon(k)]]) for k in kids]
        else:
            cv = child_vals_bottom(c, rr)
        pv = [cv[2 * p] + cv[2 * p + 1] for p in range(P)]
        b = max(range(P), key=lambda p: (pv[p], -p))
        i, j = G.pairs[b]
        return {"play": [lab(i), lab(j)], "win": node(kids[2 * b], n + 1), "loss": node(kids[2 * b + 1], n + 1)}

    num = int(V[0][0])
    fr = Fraction(num, math.factorial(K) * 3 ** N)
    tree = node([0] * (K * K), 0)
    s = {"K": K, "N": N, "objective": a.obj, "claimed_value": f"{fr.numerator}/{fr.denominator}",
         "source": "M2 exact DP export (fast engine)", "tree": tree}
    with open(a.out, "w") as f:
        json.dump(s, f, separators=(",", ":"))
    print(a.out, s["claimed_value"])


if __name__ == "__main__":
    main()
