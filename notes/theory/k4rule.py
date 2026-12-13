import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); a,b=2,1
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def info(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]; Sm=max(Ss)
    D=[(Sm-S)//2 for S in Ss]
    opt=[i for i,x in enumerate(D) if x==0]
    mg=[]
    for e in range(P):
        best=None
        for o in opt:
            for i in range(len(perms)):
                if sig[i][e]!=sig[o][e] and (best is None or D[i]<best): best=D[i]
        mg.append(best)
    return D,mg
def rule_choices(d):
    D,mg=info(d); m=min(mg); MM=[e for e in range(P) if mg[e]==m]
    T=[i for i,x in enumerate(D) if x<=m]
    score={}
    for e in MM:
        c1=sum(1 for i in T if sig[i][e]==1); c2=len(T)-c1
        score[e]=min(c1,c2)
    best=max(score.values())
    return [e for e in MM if score[e]==best], MM
for N in range(1,Nmax+1):
    pa=[a**k for k in range(N+1)]; pb=[b**k for k in range(N+1)]
    memo={}; st={'states':0,'rule_all_opt':0,'rule_some_opt':0}
    def V(d,r):
        if r==0:
            S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig); return pa[(N+S)//2]*pb[(N-S)//2]
        if (d,r) in memo: return memo[(d,r)]
        vals=[]
        for e in range(P):
            d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
            vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
        m=max(vals); ch,MM=rule_choices(d)
        st['states']+=1
        if all(vals[e]==m for e in ch): st['rule_all_opt']+=1
        if any(vals[e]==m for e in ch): st['rule_some_opt']+=1
        memo[(d,r)]=m; return m
    V(tuple([0]*P),N); print('K',K,'N',N,st,flush=True)
