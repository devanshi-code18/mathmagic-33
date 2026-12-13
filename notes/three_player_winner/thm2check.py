# check Theorem 2 against the exact atlas at r = 1: optimal set is ALL iff p R_b <= q R_a; else {a-b} when R_b > R_c, {a-b, a-c} when R_b = R_c
import pickle
from fractions import Fraction
import flint
from pwio import load, alg
from pw import rational_between, peval, roots_in, X
from w3 import PAIRS, ORDERS, S
D = load(32)
bad = 0; n = 0
for (d, r), arg in D['ARG'].items():
    if r != 1: continue
    M = sum(map(abs, d)); Z = [flint.fmpz_poly([0]) for _ in range(3)]
    for s in ORDERS: Z[s[0]] += X**((M + S(d, s))//2)
    for lo, hi, Sset in arg:
        a, b = alg(lo), alg(hi)
        cuts = set()
        for u in range(3):
            for v in range(u+1, 3):
                Dp = Z[u] - Z[v]
                if not Dp.is_zero(): cuts.update(roots_in(Dp, a, b))
            for v in range(3):
                Dp = Z[u] - X*Z[v]
                if not Dp.is_zero(): cuts.update(roots_in(Dp, a, b))
        cuts = [a] + sorted(cuts) + [b]
        for k in range(len(cuts)-1):
            c = rational_between(cuts[k], cuts[k+1]); n += 1
            z = [peval(p, c) for p in Z]
            o = sorted(range(3), key=lambda i: -z[i]); A, B_, C = o
            if c * z[B_] <= z[A] or z[A] == z[C]: exp = {0,1,2}
            elif z[B_] > z[C]: exp = {e for e,(i,j) in enumerate(PAIRS) if {i,j} == {A,B_}}
            else: exp = {e for e,(i,j) in enumerate(PAIRS) if A in (i,j)}
            if set(Sset) != exp: bad += 1; print('MISMATCH', d, float(c), Sset, exp)
print('Theorem 2 vs atlas r=1:', n, 'sample intervals, mismatches', bad)
