# K>=4 R: check at every reachable state whether (a) some min-margin pair is optimal, (b) every min-margin pair is optimal.
import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); a,b=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>4 else (2,1)
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Svals(d): return [sum(x*y for x,y in zip(sg,d)) for sg in sig]
def margins(d):
    Ss=Svals(d); Sm=max(Ss); opt=[i for i,S in enumerate(Ss) if S==Sm]
    out=[]
    for e in range(P):
        best=None
        for o in opt:
            for i,S in enumerate(Ss):
                if sig[i][e]!=sig[o][e]:
                    v=(Sm-S)//2
                    if best is None or v<best: best=v
        out.append(best)
    return out
for N in range(1,Nmax+1):
    pa=[a**k for k in range(N+1)]; pb=[b**k for k in range(N+1)]
    memo={}
    stats={'states':0,'some':0,'every':0}
    def V(d,r):
        if r==0:
            S=max(Svals(d)); return pa[(N+S)//2]*pb[(N-S)//2]
        if (d,r) in memo: return memo[(d,r)]
        vals=[]
        for e in range(P):
            d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
            vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
        m=max(vals); mg=margins(d); mm=min(mg)
        MM=[e for e in range(P) if mg[e]==mm]
        stats['states']+=1
        if any(vals[e]==m for e in MM): stats['some']+=1
        if all(vals[e]==m for e in MM): stats['every']+=1
        memo[(d,r)]=m; return m
    V(tuple([0]*P),N)
    print('K',K,'N',N,stats,flush=True)
