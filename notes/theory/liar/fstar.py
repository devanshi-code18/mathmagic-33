# Minimal step-potential F* for target tau(d) = (3 S2 + S*)/2 under a fixed K=4 policy, finite horizon T.
import sys, itertools, collections
K=4; T=int(sys.argv[1]); pol=sys.argv[2] if len(sys.argv)>2 else 'adj'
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
    if pol=='adj':
        s=perms[opts[0]]; best=None
        for r in range(K-1):
            a,b=s[r],s[r+1]; e=idx[(min(a,b),max(a,b))]
            val=d[e] if a<b else -d[e]
            if best is None or (val,r)<best[0]: best=((val,r),e)
        memo[d]=best[1]
    else:
        mg=[]
        for e in range(P):
            m=None
            for o in opts:
                for i in range(len(perms)):
                    if sig[i][e]!=sig[o][e]:
                        v=(Sm-Ss[i])//2
                        if m is None or v<m: m=v
            mg.append(m)
        memo[d]=mg.index(min(mg))
    return memo[d]
def tau(d):
    Ss=sorted(Svals(d),reverse=True); return (3*Ss[1]+Ss[0])/2
layers=[{tuple([0]*P)}]
for t in range(1,T+1):
    nl=set()
    for d in layers[-1]:
        e=move(d)
        for s in (1,-1):
            d1=list(d); d1[e]+=s; nl.add(tuple(d1))
    layers.append(nl)
# backward: F_t(d) = max(tau(d), max_child F_{t+1}(child) - 1); at T: tau
F={d:tau(d) for d in layers[T]}
allF={}
for t in range(T-1,-1,-1):
    nF={}
    for d in layers[t]:
        e=move(d); v=tau(d)
        for s in (1,-1):
            d1=list(d); d1[e]+=s; v=max(v,F[tuple(d1)]-1)
        nF[d]=v
    F=nF
    if t<=T-12: allF[t]=dict(F)
print('F*(0) =',F[tuple([0]*P)])
# check: does F*-tau depend only on a local type? collect by t<=T-12 the distribution of F*-tau
cnt=collections.Counter()
for t,Fd in allF.items():
    for d,v in Fd.items(): cnt[v-tau(d)]+=1
print('values of F*-tau over states with t<=T-12:',sorted(cnt.items()))
import pickle; pickle.dump((allF,),open('fstar_%s.pkl'%pol,'wb'))
