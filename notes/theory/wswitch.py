import sys, itertools
from fractions import Fraction
sys_argv=list(sys.argv)
sys.argv=['x','2']
exec(open('wthresh.py').read().split("N=int(sys.argv[1])")[0])
import mpmath
mpmath.mp.dps=40
N=int(sys_argv[1])
# canonical relabeling: states up to player permutation
def canon(d):
    best=None
    for perm in itertools.permutations(range(3)):
        # new d for pair (i,j): d'[(perm[i],perm[j])]
        nd={}
        for e,(i,j) in enumerate(pairs):
            a,b=perm[i],perm[j]
            if a<b: nd[(a,b)]=d[e]
            else: nd[(b,a)]=-d[e]
        t=tuple(nd[pq] for pq in pairs)
        if best is None or t>best: best=t
    return best
# collect states reachable in N games (all states, not only optimal paths), r = N - games played
states={}
front={(0,0,0)}
for t in range(N-1):
    for d in front: states.setdefault((canon(d),N-t),None)
    nf=set()
    for d in front:
        for e in range(3):
            for s in (1,-1):
                d1=list(d); d1[e]+=s; nf.add(tuple(d1))
    front=nf
out=[]
for (d,r) in sorted(states, key=lambda k:-k[1]):
    if r<2: continue
    grid=[Fraction(51+2*k,100) for k in range(25)]
    sets=[optset(d,r,p)[0] for p in grid]
    for i in range(len(grid)-1):
        if sets[i]!=sets[i+1]:
            a,b=grid[i],grid[i+1]; sa=sets[i]
            for _ in range(100):
                m=(a+b)/2
                if optset(d,r,m)[0]==sa: a=m
                else: b=m
            x=mpmath.mpf(a.numerator)/a.denominator; rho=x/(1-x)
            pol=mpmath.findpoly(rho,8,maxcoeff=5000)
            out.append((d,r,'/'.join(PN[e] for e in sorted(sets[i])),'/'.join(PN[e] for e in sorted(sets[i+1])),mpmath.nstr(x,10),mpmath.nstr(rho,10),pol))
for o in out: print(o)
