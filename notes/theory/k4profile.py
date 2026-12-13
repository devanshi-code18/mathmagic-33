import itertools
from functools import lru_cache
from collections import defaultdict
K=4
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
RHO=2
def Smax(d): return max(sum(x*y for x,y in zip(sg,d)) for sg in sig)
@lru_cache(maxsize=None)
def V(d,r):
    if r==0: return RHO**(Smax(d)+40)
    return max(V(tuple(d[:e])+(d[e]+1,)+tuple(d[e+1:]),r-1)+V(tuple(d[:e])+(d[e]-1,)+tuple(d[e+1:]),r-1) for e in range(P))
def Dvals(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]; Sm=max(Ss); return [(Sm-S)//2 for S in Ss]
states=set([tuple([0]*P)]); fr=set(states)
for t in range(5):
    nf=set()
    for d in fr:
        for e in range(P):
            for s in (1,-1):
                d1=list(d); d1[e]+=s; nf.add(tuple(d1))
    states|=nf; fr=nf
for r in (2,3,4):
    groups=defaultdict(set)
    for d in states:
        D=Dvals(d); L=r+1
        prof=tuple(sum(1 for x in D if x==l) for l in range(L+1))
        val=V(d,r)//RHO**(Smax(d))  # normalize by current S*
        groups[prof].add(val)
    incons=sum(1 for v in groups.values() if len(v)>1)
    print('r',r,'profiles',len(groups),'inconsistent',incons)
