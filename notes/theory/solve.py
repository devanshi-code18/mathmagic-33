#!/usr/bin/env python3
"""Exact optimum of the noisy-tournament problem (Math Magic #33) for small K.

p = a/(a+b) with a > b > 0 integers. A leaf with net-win vector d after N games has
probability sum over orders s of a^{(N+S_s)/2} b^{(N-S_s)/2} / (K! (a+b)^N).
Value(R) = max_strategy sum_leaves max_s w_s / (K! (a+b)^N)
Value(W) = max_strategy sum_leaves max_x sum_{s: s[0]=x} w_s / (K! (a+b)^N)
Exact integers throughout. Player-relabelling symmetry is used.
usage: solve.py K Nmax mode(R|W) a b
"""
import sys, itertools
from fractions import Fraction

def solve(K, Nmax, mode, a, b, verbose=True):
    pairs = list(itertools.combinations(range(K), 2))
    pidx = {pr: i for i, pr in enumerate(pairs)}
    perms = list(itertools.permutations(range(K)))
    sig = []
    for s in perms:
        pos = {x: r for r, x in enumerate(s)}
        sig.append(tuple(1 if pos[i] < pos[j] else -1 for (i, j) in pairs))
    relab = []
    for g in perms:
        m = []
        for (i, j) in pairs:
            gi, gj = g[i], g[j]
            if gi < gj: m.append((pidx[(gi, gj)], 1))
            else: m.append((pidx[(gj, gi)], -1))
        relab.append(m)
    def canon(d):
        best = None
        for m in relab:
            e = [0] * len(pairs)
            for k, (t, sgn) in enumerate(m):
                e[t] = sgn * d[k]
            e = tuple(e)
            if best is None or e < best: best = e
        return best
    res = []
    for N in range(Nmax + 1):
        powa = [a ** k for k in range(N + 1)]; powb = [b ** k for k in range(N + 1)]
        def w(S):
            return powa[(N + S) // 2] * powb[(N - S) // 2]
        def leaf(d):
            Ss = [sum(x * y for x, y in zip(sg, d)) for sg in sig]
            if mode == 'R':
                return max(w(S) for S in Ss)
            tot = [0] * K
            for s, S in zip(perms, Ss):
                tot[s[0]] += w(S)
            return max(tot)
        memo = {}
        def V(d, r):
            if r == 0: return leaf(d)
            key = (canon(d), r)
            v = memo.get(key)
            if v is not None: return v
            best = -1
            dl = list(d)
            for k in range(len(pairs)):
                dl[k] += 1; v1 = V(tuple(dl), r - 1); dl[k] -= 2; v2 = V(tuple(dl), r - 1); dl[k] += 1
                if v1 + v2 > best: best = v1 + v2
            memo[key] = best
            return best
        val = V(tuple([0] * len(pairs)), N)
        fr = Fraction(val, len(perms) * (a + b) ** N)
        res.append(fr)
        if verbose: print(N, fr, float(fr), len(memo), flush=True)
    return res

if __name__ == '__main__':
    solve(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5]))
