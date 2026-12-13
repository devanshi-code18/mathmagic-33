# R min-margin strategy (play a game separating the MLE from a runner-up; deterministic tie-break), truth = identity.
# For error paths (truth not unique MLE at end), compute max over paths of F_s = min over <=s-segment alternating-weight sums.
import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); smax=int(sys.argv[3])
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
truth=perms.index(tuple(range(K)))
def Svals(d): return [sum(x*y for x,y in zip(sg,d)) for sg in sig]
def move(d):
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
    return best[1]
w=[1.0/(K-1),1.0]
def Fs(labels,s):
    INF=1e18; best=INF
    for start in (0,1):
        dp=[0.0]+[INF]*(s-1)
        for x in labels:
            nd=[INF]*s
            for k in range(s):
                prev=dp[k] if k==0 else min(dp[k],dp[k-1])
                if prev<INF: nd[k]=prev+w[(start+k)%2]*x
            dp=nd
        best=min(best,min(dp))
    return best
memo={}
def mv(d):
    if d not in memo: memo[d]=move(d)
    return memo[d]
for N in range(2,Nmax+1):
    worst={s:-1e9 for s in range(1,smax+1)}; nerr=0
    stack=[(tuple([0]*P),[],0)]
    while stack:
        d,labs,t=stack.pop()
        if t==N:
            Ss=Svals(d); St=Ss[truth]
            if sum(1 for S in Ss if S>=St)>1:
                nerr+=1
                for s in worst: worst[s]=max(worst[s],Fs(labs,s))
            continue
        e=mv(d)
        for lab in (1,-1):
            d1=list(d); d1[e]+=lab   # truth identity: pair (i<j) has i above j; label +1 => d[e]+=1
            stack.append((tuple(d1),labs+[lab],t+1))
    print('K',K,'N',N,'err paths',nerr,' '.join(f"s={s}:{worst[s]:.2f}" for s in worst),flush=True)
