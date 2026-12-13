import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); smax=int(sys.argv[3])
exec(open('wpath.py').read().split("# DFS over label sequences")[0].split("K=int(sys.argv[1]); Nmax=int(sys.argv[2])")[1])
w=[1.0/(K-1),1.0]
def Fs(labels,s):
    # min over segmentations with <= s segments, weights alternate starting with either w0 or w1
    INF=1e18; best=INF
    for start in (0,1):
        # dp[k] = min weighted sum with current segment index k (weight w[(start+k)%2])
        dp=[0.0]+[INF]*(s-1)
        for x in labels:
            nd=[INF]*s
            for k in range(s):
                prev=dp[k] if k==0 else min(dp[k],dp[k-1])
                if prev<INF: nd[k]=prev+w[(start+k)%2]*x
            dp=nd
        best=min(best,min(dp))
    return best
for N in range(2,Nmax+1):
    worst={s:-1e9 for s in range(1,smax+1)}
    stack=[(tuple([0]*len(pairs)),[],0)]
    while stack:
        d,labs,t=stack.pop()
        if t==N:
            mT=min(dget(d,0,j) for j in range(1,K))
            if mT<=0:
                for s in worst: worst[s]=max(worst[s],Fs(labs,s))
            continue
        a,b=move(d); e=idx[(a,b)]
        for lab in (1,-1):
            d1=list(d); d1[e]+=lab
            stack.append((tuple(d1),labs+[lab],t+1))
    print('K',K,'N',N,' '.join(f"s={s}:{worst[s]:.2f}" for s in worst),flush=True)
