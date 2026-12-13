import itertools
from functools import lru_cache
K=4; perms=list(itertools.permutations(range(K))); pairs=list(itertools.combinations(range(K),2))
pos=[{x:i for i,x in enumerate(p)} for p in perms]
hist0=((1,0),(1,0),(1,0),(3,0),(2,1),(3,1),(3,1),(3,1))
# leaf-count vector of the strategy that is optimal for ALL w if one exists: compute envelope candidates by brute force
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def dom(b,a):  # b >= a for all w>1 via tail sums
    tb=ta=0
    for x,y in zip(reversed(b),reversed(a)):
        tb+=x; ta+=y
        if tb<ta: return False
    return True
@lru_cache(maxsize=None)
def V(hist, r):
    n=len(hist)+r
    if r==0:
        c=max(sum(1 for (w,l) in hist if ps[w]<ps[l]) for ps in pos)
        v=[0]*(n+1); v[c]=1; return (tuple(v),)
    cands=set()
    for (i,j) in pairs:
        for a in V(tuple(sorted(hist+((i,j),))),r-1):
            for b in V(tuple(sorted(hist+((j,i),))),r-1): cands.add(add(a,b))
    cands=list(cands)
    return tuple(c for c in cands if not any(d!=c and dom(d,c) for d in cands))
h=tuple(sorted(hist0))
for (i,j) in pairs:
    S=set(add(a,b) for a in V(tuple(sorted(h+((i,j),))),5) for b in V(tuple(sorted(h+((j,i),))),5))
    print('ABCD'[i]+'ABCD'[j], [s[9:] for s in S])
