import sys
from fractions import Fraction
from w3 import *
sys.setrecursionlimit(100000)
rho = Fraction(sys.argv[1]); r0 = int(sys.argv[2]); d0 = tuple(int(v) for v in sys.argv[3].split(',')); maxd = int(sys.argv[4])
u, v = rho.numerator, rho.denominator
F, opt = make(u, v)
def games_at(d, r):
    vals = []
    for e in range(3):
        tot = 0
        for sg in (1,-1):
            d1 = list(d); d1[e]+=sg; d1=tuple(d1)
            c = 1 if abs(d1[e])>abs(d[e]) else u*v
            tot += c*F(canon(d1), r-1)
        vals.append(tot)
    m = max(vals); return [PN[e] for e in range(3) if vals[e]==m]
def show(d, r, ind, path):
    if r == 0: return
    g = games_at(d, r)
    print('  '*ind + f"{path:10s} d={d} r={r} play {'/'.join(g)}")
    if len(g) == 3 or ind >= maxd: return
    e = PN.index(g[0]); i,j = PAIRS[e]
    for sg in (1,-1):
        d1 = list(d); d1[e]+=sg
        show(tuple(d1), r-1, ind+1, path + ('ABC'[i] if sg==1 else 'ABC'[j]))
show(d0, r0, 0, '')
