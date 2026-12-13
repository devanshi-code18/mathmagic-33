# value of simple policies vs optimum, exact, at rho = u/v
import sys
from fractions import Fraction
from functools import lru_cache
from w3 import make, canon, PAIRS, PN, ORDERS, S, Zvec
from classify_lib import mm_games
sys.setrecursionlimit(100000)
rho = Fraction(sys.argv[1]); Nmax = int(sys.argv[2])
u, v = rho.numerator, rho.denominator
F, opt = make(u, v)
def rewards(d):
    return Zvec(d, u, v)
def pol_L2(d, r):
    Z = rewards(d); o = sorted(range(3), key=lambda x: -Z[x]); a, b = o[0], o[1]
    cands = [e for e,(i,j) in enumerate(PAIRS) if {i,j} == {a,b}]
    return cands[0]
def pol_mmL2(d, r):
    # R-min-margin game; among them prefer one involving the leader and runner-up
    mm = mm_games(d)
    Z = rewards(d); o = sorted(range(3), key=lambda x: -Z[x])
    rank = {e: (0 if set(PAIRS[e]) == {o[0],o[1]} else 1 if o[0] in PAIRS[e] else 2) for e in range(3)}
    return min(mm, key=lambda e: rank[e])
def pol_mmNL(d, r):
    mm = mm_games(d)
    Z = rewards(d); o = sorted(range(3), key=lambda x: -Z[x])
    rank = {e: (0 if o[0] not in PAIRS[e] else 1 if set(PAIRS[e]) == {o[0],o[1]} else 2) for e in range(3)}
    return min(mm, key=lambda e: rank[e])
def evalpol(pol):
    @lru_cache(maxsize=None)
    def G(d, r):
        if r == 0: return max(rewards(d))
        e = pol(d, r); tot = 0
        for sg in (1,-1):
            d1 = list(d); d1[e] += sg; d1 = tuple(d1)
            c = 1 if abs(d1[e]) > abs(d[e]) else u*v
            tot += c * G(d1, r-1)
        return tot
    return G
pols = {'L2': evalpol(pol_L2), 'mmL2': evalpol(pol_mmL2), 'mmNL': evalpol(pol_mmNL)}
for N in range(Nmax+1):
    o = F((0,0,0), N)
    row = [N, f"{float(Fraction(o, 6*(u+v)**N)):.6f}"]
    for k, G in pols.items():
        g = G((0,0,0), N)
        row.append(f"{k}:{'=' if g==o else float(Fraction(o-g, 6*(u+v)**N))}")
    print(*row)
