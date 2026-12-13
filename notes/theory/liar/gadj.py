# Adjacent-only policy: MLE order (first in perms list among maximizers); play its adjacent pair with smallest d (oriented), ties lowest position.
import sys, itertools
K=int(sys.argv[1]); T=int(sys.argv[2]); mode=sys.argv[3] if len(sys.argv)>3 else 'first'
pairs=list(itertools.combinations(range(K),2)); P=len(pairs); idx={pr:e for e,pr in enumerate(pairs)}
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Svals(d): return [sum(x*y for x,y in zip(sg,d)) for sg in sig]
memo={}
def move(d):
    if d in memo: return memo[d]
    Ss=Svals(d); Sm=max(Ss); opts=[i for i,S in enumerate(Ss) if S==Sm]
    best=None
    for o in (opts if mode=='allmle' else opts[:1]):
        s=perms[o]
        for r in range(K-1):
            a,b=s[r],s[r+1]; e=idx[(min(a,b),max(a,b))]
            val=d[e] if a<b else -d[e]
            key=(val,r)
            if best is None or key<best[0]: best=(key,e)
    memo[d]=best[1]; return best[1]
layer={tuple([0]*P)}; worst=-99; out=[]
for t in range(1,T+1):
    nl=set()
    for d in layer:
        e=move(d)
        for s in (1,-1):
            d1=list(d); d1[e]+=s; nl.add(tuple(d1))
    layer=nl
    g=max(t-K*((t-sorted(Svals(d),reverse=True)[1])//2) for d in layer)
    worst=max(worst,g); out.append('%d:%d'%(t,g))
print('K',K,mode,'running max',worst,' '.join(out))
