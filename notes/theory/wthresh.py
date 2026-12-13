import sys, itertools
from fractions import Fraction
from functools import lru_cache
pairs=[(0,1),(0,2),(1,2)]; PN=['AB','AC','BC']
perms=list(itertools.permutations(range(3)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def optset(d,r,p):
    q=1-p; rho=p/q
    @lru_cache(maxsize=None)
    def V(d,r):
        if r==0:
            tot=[Fraction(0)]*3
            for s,sg in zip(perms,sig):
                S=sum(x*y for x,y in zip(sg,d)); tot[s[0]]+=rho**S
            return max(tot)
        best=None
        for e in range(3):
            d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
            v=V(tuple(d1),r-1)+V(tuple(d2),r-1)
            if best is None or v>best: best=v
        return best
    vals=[]
    for e in range(3):
        d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
        vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
    m=max(vals); return frozenset(e for e in range(3) if vals[e]==m), vals
def thresholds(d,r,lo=Fraction(51,100),hi=Fraction(99,100),steps=49):
    grid=[lo+(hi-lo)*k/steps for k in range(steps+1)]
    sets=[optset(d,r,p)[0] for p in grid]
    out=[]
    for i in range(len(grid)-1):
        if sets[i]!=sets[i+1]:
            a,b=grid[i],grid[i+1]; sa=sets[i]
            for _ in range(30):
                m=(a+b)/2; sm=optset(d,r,m)[0]
                if sm==sa: a=m
                else: b=m
            out.append((float(a),'/'.join(PN[e] for e in sorted(sets[i])),'->','/'.join(PN[e] for e in sorted(sets[i+1]))))
    return out
N=int(sys.argv[1])
for d in [(1,0,0),(1,1,0),(1,-1,0),(0,-1,-1),(1,0,1)]:
    for r in range(2,N):
        t=thresholds(d,r)
        if t: print('d',d,'r',r,t,flush=True)
