# T3-style policy for general K (adjacent pairs of canonical leader; tie phase: optimal noiseless sorting query).
import sys, itertools
from functools import lru_cache
K=int(sys.argv[1]) if len(sys.argv)>1 else 4
pairs=list(itertools.combinations(range(K),2)); P=len(pairs); idx={pr:e for e,pr in enumerate(pairs)}
perms=list(itertools.permutations(range(K)))
PI={p:i for i,p in enumerate(perms)}
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Svals(d): return [sum(x*y for x,y in zip(sg,d)) for sg in sig]
@lru_cache(maxsize=None)
def isocost(ext):   # ext: frozenset of order indices; noiseless minimax comparisons to reduce to one order
    if len(ext)<=1: return 0
    best=None
    for e in range(P):
        A=frozenset(o for o in ext if sig[o][e]==1); B=ext-A
        if not A or not B: continue
        v=1+max(isocost(A),isocost(B))
        if best is None or v<best: best=v
    return best
def leader_info(d):
    Ss=Svals(d); Sm=max(Ss); Z=[i for i,S in enumerate(Ss) if S==Sm]
    return Ss,Sm,Z
def choose(d):
    Ss,Sm,Z=leader_info(d)
    if len(Z)>=2:
        ext=frozenset(Z); best=None
        for e in range(P):
            A=frozenset(o for o in ext if sig[o][e]==1); B=ext-A
            if not A or not B: continue
            v=max(isocost(A),isocost(B))
            if best is None or v<best[0]: best=(v,e)
        return best[1]
    o=Z[0]; s=perms[o]
    adj=[]
    for r in range(K-1):
        a,b=s[r],s[r+1]; e=idx[(min(a,b),max(a,b))]
        val=d[e] if a<b else -d[e]
        adj.append((val,r,e))
    m=min(v for v,_,_ in adj)
    cands=[(r,e) for v,r,e in adj if v==m]
    # remaining noiseless sorting cost if this pair were set to 0: leader set = orders with D(pi,tau) subset of zero pairs (after zeroing)
    best=None
    for r,e in cands:
        d2=list(d); d2[e]=0; Ss2=Svals(d2); Sm2=max(Ss2)
        # orders tied with pi after zeroing e (gap 0 relative to pi)
        Spi=Ss2[o]; ext=frozenset(i for i,S in enumerate(Ss2) if S==Spi and S==Sm2)
        c=isocost(ext)
        key=(-c,r)
        if best is None or key<best[0]: best=(key,e)
    return best[1]
