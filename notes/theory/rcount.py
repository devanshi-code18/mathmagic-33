# Counting framework test: min-margin R strategy, process labels (+1 iff side of the (first) MLE wins).
# Over all leaves: max of S2 - lam*Phi_s (unweighted alternating functional with <= s switches), lam=(K-2)/K.
import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); smax=int(sys.argv[3])
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Svals(d): return [sum(x*y for x,y in zip(sg,d)) for sg in sig]
memo={}
def move(d):
    if d in memo: return memo[d]
    Ss=Svals(d); Sm=max(Ss); opt=[i for i,S in enumerate(Ss) if S==Sm]
    best=None
    for e in range(P):
        mg=None
        for o in opt:
            for i in range(len(perms)):
                if sig[i][e]!=sig[o][e]:
                    v=(Sm-Ss[i])//2
                    if mg is None or v<mg: mg=v
        if best is None or mg<best[0]: best=(mg,e)
    e=best[1]; o=opt[0]
    memo[d]=(e,sig[o][e])   # direction: +1 label means d[e] += sig[o][e]
    return memo[d]
lam=(K-2)/K
def upd(B,x):
    nb=[B[0]+x]
    for k in range(1,len(B)):
        sg=1 if k%2==0 else -1
        nb.append(max(B[k-1],B[k])+sg*x)
    return nb
for N in range(1,Nmax+1):
    worst={s:-1e9 for s in range(1,smax+1,2)}
    stack=[(tuple([0]*P),[0]*(smax+1),0)]
    while stack:
        d,B,t=stack.pop()
        if t==N:
            Ss=sorted(Svals(d),reverse=True); S2=Ss[1]
            for s in worst:
                Phi=max(B[:s+1])
                worst[s]=max(worst[s],S2-lam*Phi)
            continue
        e,dr=move(d)
        for lab in (1,-1):
            d1=list(d); d1[e]+=dr*lab
            stack.append((tuple(d1),upd(B,lab),t+1))
    print('K',K,'N',N,' '.join(f"s={s}:{worst[s]:.2f}" for s in worst),flush=True)
