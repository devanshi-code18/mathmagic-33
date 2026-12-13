import sys, itertools
from functools import lru_cache
K=4
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
RHO=int(sys.argv[1]) if len(sys.argv)>1 else 2   # weight base: rho^S with rho^2 = p/q
@lru_cache(maxsize=None)
def V(d,r):
    if r==0:
        S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig)
        return RHO**(S+40)
    best=0
    for e in range(P):
        d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
        v=V(tuple(d1),r-1)+V(tuple(d2),r-1)
        if v>best: best=v
    return best
def optset(d,r):
    vals=[]
    for e in range(P):
        d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
        vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
    m=max(vals); return frozenset(e for e in range(P) if vals[e]==m)
def Dvals(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]; Sm=max(Ss); return [(Sm-S)//2 for S in Ss]
states=set([tuple([0]*P)]); frontier=set(states)
for t in range(int(sys.argv[2]) if len(sys.argv)>2 else 4):
    nf=set()
    for d in frontier:
        for e in range(P):
            for s in (1,-1):
                d1=list(d); d1[e]+=s; nf.add(tuple(d1))
    states|=nf; frontier=nf
R=int(sys.argv[3]) if len(sys.argv)>3 else 7
bad=0; out=[]
for d in sorted(states):
    sets=[optset(d,r) for r in range(2,R+1)]
    U=frozenset.intersection(*sets)
    if not U: bad+=1
    out.append((d,U))
print('states',len(states),'no universal game:',bad)
import pickle; pickle.dump(out,open('k4U_%d.pkl'%RHO,'wb'))
