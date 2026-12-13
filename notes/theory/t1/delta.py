# Exact liar-game values for sorting K=4: Delta(d, r) = max over questioner min over adversary of the increase of u_(2) over r games.
import sys, itertools, pickle
from functools import lru_cache
K=4
pairs=list(itertools.combinations(range(K),2)); P=len(pairs); idx={pr:e for e,pr in enumerate(pairs)}
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
# symmetry maps on d: relabel g and optional global negation (reversal)
symmaps=[]
for g in itertools.permutations(range(K)):
    m=[]
    for (i,j) in pairs:
        a,b=g[i],g[j]
        m.append((idx[(min(a,b),max(a,b))], 1 if a<b else -1))
    symmaps.append(m)
def canon(d):
    best=None
    for m in symmaps:
        nd=[0]*P
        for e,(t,sg) in enumerate(m): nd[t]=sg*d[e]
        for s in (1,-1):
            tt=tuple(s*v for v in nd)
            if best is None or tt<best: best=tt
    return best
def S2(d):
    Ss=sorted((sum(x*y for x,y in zip(sg,d)) for sg in sig),reverse=True); return Ss[1]
@lru_cache(maxsize=None)
def Delta(d,r):
    if r==0: return 0
    s2=S2(d); best=-1
    for e in range(P):
        worst=None
        for o in (1,-1):
            c=list(d); c[e]+=o; c=tuple(c)
            inc=(1-(S2(c)-s2))//2
            v=inc+Delta(canon(c),r-1)
            if worst is None or v<worst: worst=v
        if worst>best: best=worst
    return best
if __name__=='__main__':
    R=int(sys.argv[1])
    for r in range(1,R+1):
        print('r',r,'Delta(0,r)=',Delta(tuple([0]*P),r),'cache',Delta.cache_info().currsize,flush=True)
