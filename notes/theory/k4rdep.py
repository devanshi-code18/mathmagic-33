import sys, itertools
from collections import defaultdict
K=4; a,b=2,1
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
# optimal value relative to leaf: use x-form polynomial-free approach: values at p=2/3 with leaves 2^{(N+S)/2}; for comparing across r, use V_r(d) defined w.r.t. own horizon.
from functools import lru_cache
@lru_cache(maxsize=None)
def V(d,r):
    # sum over leaves of 2^{S*_final} (scale-free in N): leaf weight 2^{(S*)/... } use rho^2=2: weight = 2^{S*/2} -> use integer 2^{S*} with rho^2... keep exact: weight = 2^(S*) with p/q=4? no: use p/q = 2 -> weight 2^{S*/2}; S* parity varies; multiply by 2^{r}... 
    if r==0:
        S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig)
        return 2**(S+64)  # monotone surrogate: weight 2^{S} ~ p/q=4 (p=4/5)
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
# collect states reachable within 6 games, and compare optimal sets for r=1..6
states=set([tuple([0]*P)]); frontier=set(states)
for t in range(5):
    nf=set()
    for d in frontier:
        for e in range(P):
            for s in (1,-1):
                d1=list(d); d1[e]+=s; nf.add(tuple(d1))
    states|=nf; frontier=nf
diff=0; tot=0; ex=[]
for d in states:
    sets=[optset(d,r) for r in range(1,6)]
    tot+=1
    # check nested/compatible: is there a game optimal for all r in 2..5 ?
    inter=frozenset.intersection(*sets[1:])
    if not inter: diff+=1; ex.append((d,[sorted(pairs[e] for e in S) for S in sets]))
print('states',tot,'with no common optimal game across r=2..5:',diff)
for e in ex[:5]: print(e)
