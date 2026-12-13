# Worst case of G(t) = t - K*u_(2) under a fixed min-margin strategy (first min-margin pair), all answer sequences.
import sys, itertools
K=int(sys.argv[1]); T=int(sys.argv[2]); tb=sys.argv[3] if len(sys.argv)>3 else 'first'
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Svals(d): return [sum(x*y for x,y in zip(sg,d)) for sg in sig]
memo={}
def moves(d):
    if d in memo: return memo[d]
    Ss=Svals(d); Sm=max(Ss); opt=[i for i,S in enumerate(Ss) if S==Sm]
    mgs=[]
    for e in range(P):
        mg=None
        for o in opt:
            for i in range(len(perms)):
                if sig[i][e]!=sig[o][e]:
                    v=(Sm-Ss[i])//2
                    if mg is None or v<mg: mg=v
        mgs.append(mg)
    mm=min(mgs); memo[d]=[e for e in range(P) if mgs[e]==mm]
    return memo[d]
layer={tuple([0]*P)}
worst=-99
for t in range(1,T+1):
    nl=set()
    for d in layer:
        ms=moves(d)
        e=ms[0] if tb=='first' else ms[-1]
        for s in (1,-1):
            d1=list(d); d1[e]+=s; nl.add(tuple(d1))
    layer=nl
    g=max(t-K*((t-sorted(Svals(d),reverse=True)[1])//2) for d in layer)
    worst=max(worst,g)
    print('t',t,'states',len(layer),'max G',g,'running max',worst,flush=True)
