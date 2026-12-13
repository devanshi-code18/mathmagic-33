# Fixed adversary vs all-game questioner: can the questioner reach u_(2) >= e+1 at N?
import sys, itertools
from functools import lru_cache
K=4
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Ssorted(d): return sorted((sum(x*y for x,y in zip(sg,d)) for sg in sig),reverse=True)
mode=sys.argv[1]; e=int(sys.argv[2]); N=int(sys.argv[3])
def adv(d,g):
    best=None
    for o in (1,-1):
        d1=list(d); d1[g]+=o; d1=tuple(d1); Ss=Ssorted(d1)
        if mode=='A1': key=(Ss[1], -Ss[0])        # maximize runner-up S, then minimize leader S
        elif mode=='A2': key=(Ss[1], Ss[0])
        elif mode=='A3': key=(Ss[1]-0*Ss[0], Ss[2])
        if best is None or key>best[0]: best=(key,d1)
    return best[1]
def canonkey(d):
    # canonical under relabeling+reversal for memo
    best=None
    for g in itertools.permutations(range(K)):
        for rev in (1,-1):
            nd=[0]*P
            for e_,(i,j) in enumerate(pairs):
                a,b=g[i],g[j]; v=d[e_]*rev
                if a<b: nd[pairs.index((a,b))]=v
                else: nd[pairs.index((b,a))]=-v
            t=tuple(nd)
            if best is None or t<best: best=t
    return best
@lru_cache(maxsize=None)
def qwin(dc,rem):
    t=N-rem
    Ss=Ssorted(dc)
    if rem==0: return (t-Ss[1])//2>=e+1
    for g in range(P):
        if qwin(canonkey(adv(dc,g)),rem-1): return True
    return False
print(mode,'e',e,'N',N,'questioner wins' if qwin(tuple([0]*P),N) else 'ADVERSARY HOLDS',flush=True)
