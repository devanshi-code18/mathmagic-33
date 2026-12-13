# K=3 W: find states (d, r) whose optimal game set depends on p. Exact rationals; p grid.
import sys, itertools
from fractions import Fraction
from functools import lru_cache
pairs=[(0,1),(0,2),(1,2)]; PN=['AB','AC','BC']
perms=list(itertools.permutations(range(3)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
Nmax=int(sys.argv[1])
def analyze(p):
    q=1-p; rho=p/q
    @lru_cache(maxsize=None)
    def V(d,r):
        # value relative: sum over leaves of max_x sum_{s top x} rho^{S_s}  (leaf weight up to common factor (pq)^{N/2})
        if r==0:
            tot=[Fraction(0)]*3
            for s,sg in zip(perms,sig):
                S=sum(x*y for x,y in zip(sg,d)); tot[s[0]]+=rho**S
            return max(tot)
        return max(V(c1,r-1)+V(c2,r-1) for c1,c2 in children(d))
    def children(d):
        out=[]
        for e in range(3):
            d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1; out.append((tuple(d1),tuple(d2)))
        return out
    res={}
    def explore(d,r):
        if r==0 or (d,r) in res: return
        vals=[V(c1,r-1)+V(c2,r-1) for c1,c2 in children(d)]
        m=max(vals); opt=frozenset(e for e in range(3) if vals[e]==m)
        res[(d,r)]=opt
        for e in opt:
            for c in children(d)[e]: explore(c,r-1)
    explore((0,0,0),Nmax)
    return res
grid=[Fraction(k,100) for k in range(51,100)]
allres={p:analyze(p) for p in grid}
# states on optimal paths for some p: compare optimal sets across p where defined
keys=set()
for p in grid: keys|=set(allres[p].keys())
switch=[]
for k in keys:
    sets=[(p,allres[p].get(k)) for p in grid if k in allres[p]]
    distinct=set(s for p,s in sets)
    if len(distinct)>1: switch.append((k,sets))
print('states on optimal paths',len(keys),'with p-dependent optimal set',len(switch))
for k,sets in sorted(switch,key=lambda t:-t[0][1])[:12]:
    (d,r)=k
    # summarize intervals
    segs=[]; cur=None
    for p,s in sets:
        lab='/'.join(PN[e] for e in sorted(s))
        if cur is None or cur[0]!=lab: cur=[lab,p,p]; segs.append(cur)
        else: cur[2]=p
    print('d=(AB,AC,BC)=',d,'r=',r,' '.join(f"{lab}:[{float(a):.2f},{float(b):.2f}]" for lab,a,b in segs))
