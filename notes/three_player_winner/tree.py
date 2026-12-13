import sys
from w3 import *
sys.setrecursionlimit(100000)
u,v,r0 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
d0 = tuple(int(x) for x in sys.argv[4].split(','))
F, opt = make(u,v)
def lab(d):
    Z = Zvec(d,u,v)
    return ' '.join(f"{n}:{z}" for n,z in zip('ABC',Z))
def show(d, r, ind):
    m, games, vals = opt(d, r) if r>0 else (F(canon(d),0),[],[])
    Z = Zvec(d,u,v)
    print('  '*ind + f"d={d} r={r} opt={'/'.join(games)} vals={vals} Z={Z}")
    if r == 0 or len(games)==3: return
    g = games[0]; e = PN.index(g)
    for sg in (1,-1):
        d1 = list(d); d1[e]+=sg
        show(tuple(d1), r-1, ind+1)
show(d0, r0, 0)
