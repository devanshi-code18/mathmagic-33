import sys
from fractions import Fraction
from w3 import *
sys.setrecursionlimit(100000)
rho = Fraction(sys.argv[1]); r0 = int(sys.argv[2]); maxdepth = int(sys.argv[3]) if len(sys.argv)>3 else 99
u, v = rho.numerator, rho.denominator
F, opt = make(u, v)
def desc(d):
    a,b,c = d
    s = [a+b, -a+c, -b-c]
    Z = Zvec(d,u,v)
    zs = sorted(range(3), key=lambda x:-Z[x])
    return f"rec AB{a:+d} AC{b:+d} BC{c:+d} | lead {'ABC'[zs[0]]}>{'ABC'[zs[1]]}{'=' if Z[zs[1]]==Z[zs[2]] else '>'}{'ABC'[zs[2]]}"
def show(d, r, ind, path):
    if r == 0: return
    m, games, vals = opt(canon(d), r)
    # map canonical games back: recompute directly
    vals = []
    for e in range(3):
        tot = 0
        for sg in (1,-1):
            d1 = list(d); d1[e]+=sg; d1=tuple(d1)
            c = 1 if abs(d1[e])>abs(d[e]) else u*v
            tot += c*F(canon(d1), r-1)
        vals.append(tot)
    mx = max(vals); games = [PN[e] for e in range(3) if vals[e]==mx]
    print('  '*ind + f"{path:8s} {desc(d)} r={r} play {'/'.join(games)}")
    if (len(games) == 3 and ind>0) or ind >= maxdepth: return
    e = PN.index(games[0]); i,j = PAIRS[e]
    for sg in (1,-1):
        d1 = list(d); d1[e]+=sg
        w = 'ABC'[i] if sg==1 else 'ABC'[j]
        show(tuple(d1), r-1, ind+1, path + w)
show((0,0,0), r0, 0, '')
