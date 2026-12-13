import sys, itertools
K=int(sys.argv[1]); N=int(sys.argv[2])
exec(open('wpath.py').read().split("# DFS over label sequences")[0].split("K=int(sys.argv[1]); Nmax=int(sys.argv[2])")[1])
exec(open('wpath2.py').read().split("def Fs")[1].join(["def Fs",""]).split("for N in range")[0]) if False else None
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
res=[]
stack=[(tuple([0]*len(pairs)),[],[],0)]
while stack:
    d,labs,games,t=stack.pop()
    if t==N:
        mT=min(dget(d,0,j) for j in range(1,K))
        if mT<=0: res.append((Fs(labs,6),labs,games,d))
        continue
    a,b=move(d); e=idx[(a,b)]
    for lab in (1,-1):
        d1=list(d); d1[e]+=lab
        stack.append((tuple(d1),labs+[lab],games+['%d%d'%(a,b)],t+1))
res.sort(key=lambda r:-r[0])
for F,labs,games,d in res[:3]:
    print('F6',F,'final d',d)
    print('  ',' '.join(g+('+' if l>0 else '-') for g,l in zip(games,labs)))
