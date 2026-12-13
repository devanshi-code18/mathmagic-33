#!/usr/bin/env python3
"""Board shapes and optimal zero trees for the e=1 strategy on Ford-Johnson leaves.
Board at cut c of a leaf (best-first order pi, direct comparisons P): u_i = pi[c-1-i] (i>=0),
v_j = pi[c+j]. Cell (i,j) is free iff no direct cross comparison (u_i', v_j') with i'<=i,
j'<=j, (i',j') != (0,0). Rows r_0 >= r_1 >= ... (trailing zeros dropped).
Zero tree identifies the Ferrers sub-diagram mu (cells where v_j is above u_i).
Output: shapes table (Lean-parsable string) + robustness check."""
import sys
from functools import lru_cache
from itertools import permutations
sys.setrecursionlimit(100000)
sys.path.insert(0, '/tmp/q1')
from fjbf import fj_bf

def board(k, pi_pos_pairs, c):
    # pi positions: 0 = best. pairs (p,q) with p<q positions directly compared.
    rows = []
    for i in range(c):
        p = c - 1 - i
        r = k - c
        for (a, b) in pi_pos_pairs:
            # cross pair: a in upper (a<=c-1), b in lower (b>=c)
            if a < c <= b:
                ii = c - 1 - a
                jj = b - c
                if (ii, jj) != (0, 0) and ii <= i:
                    r = min(r, jj)
        if r == 0:
            break
        rows.append(r)
    return tuple(rows)

def subdiagrams(lam):
    out = []
    def rec(i, prev, cur):
        if i == len(lam):
            out.append(tuple(cur)); return
        for v in range(0, min(prev, lam[i]) + 1):
            rec(i + 1, v, cur + [v])
    rec(0, 10**9, [])
    return out

memo = {}
def solve(cands, lam):
    key = cands
    if key in memo: return memo[key]
    if len(cands) <= 1:
        memo[key] = (0, None); return memo[key]
    lower = (len(cands) - 1).bit_length()
    best = (99, None)
    qs = []
    for i in range(len(lam)):
        for j in range(lam[i]):
            A = tuple(m for m in cands if m[i] > j)
            if 0 < len(A) < len(cands):
                B = tuple(m for m in cands if m[i] <= j)
                qs.append((max(len(A), len(B)), i, j, A, B))
    qs.sort(key=lambda t: (t[0], t[1] + t[2], t[1]))
    for mx, i, j, A, B in qs:
        if 1 + (mx - 1).bit_length() >= best[0]: continue
        v = 1 + max(solve(A, lam)[0], solve(B, lam)[0])
        if v < best[0]: best = (v, (i, j, A, B))
        if best[0] == lower: break
    memo[key] = best
    return best

def tree_str(cands, lam):
    d, q = solve(cands, lam)
    if q is None:
        return 'L' + ','.join(map(str, cands[0])) + ';'
    i, j, A, B = q
    return f'Q{i},{j};' + tree_str(A, lam) + tree_str(B, lam)

def depth(lam):
    return solve(tuple(subdiagrams(lam)), lam)[0]

def main(k):
    shapes = {}
    worst = 0
    leaves = []
    for perm in permutations(range(k)):
        comps = []
        def better(x, y):
            comps.append((x, y)); return perm[x] < perm[y]
        out = fj_bf(list(range(k)), better)
        assert [perm[x] for x in out] == list(range(k))
        P = frozenset(tuple(sorted((perm[x], perm[y]))) for x, y in comps)
        lams = [board(k, P, c) for c in range(1, k)]
        for l in lams: shapes[l] = None
        leaves.append((len(comps), lams))
        worst = max(worst, len(comps))
    S = worst
    bad = 0
    for ell, lams in leaves:
        h = [depth(l) for l in lams]
        hs = sorted(h, reverse=True)
        F = max(hs[r] + r - (k - 1) for r in range(k - 1))
        if F > S - ell: bad += 1
    print(f'K={k} S={S} leaves={len(leaves)} shapes={len(shapes)} robustness violations={bad}', file=sys.stderr)
    out = []
    for l in sorted(shapes):
        cands = tuple(subdiagrams(l))
        out.append(','.join(map(str, l)) + ':' + tree_str(cands, l))
    return S, out

if __name__ == '__main__':
    k = int(sys.argv[1])
    S, out = main(k)
    with open(sys.argv[2], 'w') as f:
        f.write('\n'.join(out) + '\n')
    print(S)
