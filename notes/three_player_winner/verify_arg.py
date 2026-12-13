# independent check of the symbolic argmax structure against the exact rational DP at random rationals
import sys, pickle, random
from fractions import Fraction
from pwio import load, alg
from w3 import make, canon
sys.setrecursionlimit(100000)
R = int(sys.argv[1]); npts = int(sys.argv[2]); nst = int(sys.argv[3])
D = load(R)
keys = [k for k in D['ARG'] if k[1] >= 1]
random.seed(11)
bad = 0; tot = 0
for t in range(npts):
    rho = Fraction(random.randint(10**6+1, 6*10**6), 10**6) if t % 2 == 0 else Fraction(random.randint(10**5, 10**8), 10**5)
    F, opt = make(rho.numerator, rho.denominator)
    for k in random.sample(keys, nst):
        d, r = k
        m, games, vals = opt(d, r)
        exact = frozenset(['AB','AC','BC'].index(g) for g in games)
        S = None
        for lo, hi, Sset in D['ARG'][k]:
            a, b = alg(lo), alg(hi)
            if (a is None or a.cmp_frac(rho) < 0) and (b is None or b.cmp_frac(rho) > 0):
                S = frozenset(Sset); break
        tot += 1
        if S is None: continue   # rho is a breakpoint (measure zero)
        if S != exact: bad += 1; print('MISMATCH', k, rho, S, exact)
print('argmax checks:', tot, 'mismatches:', bad)
