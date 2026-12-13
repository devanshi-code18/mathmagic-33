# independent check of listed thresholds with the exact rational DP: sets just below/above each breakpoint, and ties at rational ones
import sys
from fractions import Fraction
from pwio import load, alg
from w3 import make, PN
sys.setrecursionlimit(100000)
D = load(28)
cases = [((1,0,0),r) for r in (6,8,10,12,14)] + [((1,1,0),r) for r in (5,7,9,11,13,15)] + [((1,0,1),r) for r in (5,7,9,11)] + [((2,1,0),r) for r in (4,6,8,10)] + [((2,0,1),r) for r in (4,6,8,10)]
cache = {}
def optset(rho, d, r):
    if rho not in cache: cache[rho] = make(rho.numerator, rho.denominator)
    F, opt = cache[rho]
    return set(opt(d, r)[1])
bad = 0
for d, r in cases:
    arg = D['ARG'][(d, r)]
    for (lo, hi, S), (lo2, hi2, S2) in zip(arg, arg[1:]):
        b = alg(hi)
        x = b.lower() if b.f.degree() > 1 else None
        if b.f.degree() == 1:
            cs = b.f.coeffs(); x = Fraction(-int(cs[0]), int(cs[1]))
            at = optset(x, d, r)
            exp_at = set(PN[e] for e in S) | set(PN[e] for e in S2)
            ok_at = exp_at <= at
        else:
            ok_at = True
        eps = Fraction(1, 10**7)
        # rationals just below / above (refine ball first)
        while b.f.degree() > 1 and (b.upper() - b.lower()) > eps/10: b.refine()
        below = (b.lower() if b.f.degree() > 1 else x) - eps
        above = (b.upper() if b.f.degree() > 1 else x) + eps
        sb, sa = optset(below, d, r), optset(above, d, r)
        ok = sb == set(PN[e] for e in S) and sa == set(PN[e] for e in S2) and ok_at
        bad += not ok
        print(d, r, float(b), 'below', sorted(sb), 'above', sorted(sa), 'tie-at' if b.f.degree()==1 else '', sorted(at) if b.f.degree()==1 else '', 'OK' if ok else 'FAIL')
print('failures', bad)
