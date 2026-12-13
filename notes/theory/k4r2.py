import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); variant=sys.argv[3]; a,b=2,1
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Dvals(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]; Sm=max(Ss); return [(Sm-S)//2 for S in Ss]
def key(D,e,r):
    Z=[i for i,x in enumerate(D) if x==0]
    zs=set(sig[i][e] for i in Z)
    L=r+2
    A=[0]*(L+1); B=[0]*(L+1)
    for i,x in enumerate(D):
        if x<=L: (A if sig[i][e]==1 else B)[x]+=1
    if len(zs)>1:  # margin 0: splits MLE set
        if variant=='a': return (1, min(A[0],B[0]), )
        if variant=='b': return (1, min(A[0],B[0]), min(A[0]+A[1],B[0]+B[1]))
        if variant=='c': return (1, min(A[0],B[0]), -abs(A[1]-B[1]))
    side=zs.pop()
    far = B if side==1 else A
    near= A if side==1 else B
    m=next((l for l in range(L+1) if far[l]>0), L+1)
    # higher key better: smaller margin first
    if variant=='a': return (0, -m, far[m] if m<=L else 0)
    if variant=='b': return (0, -m) + tuple(far[l] for l in range(m, L+1))
    if variant=='c': return (0, -m, far[m] if m<=L else 0, -(near[m] if m<=L else 0))
for N in range(1,Nmax+1):
    pa=[a**k for k in range(N+1)]; pb=[b**k for k in range(N+1)]
    memo={}; st={'states':0,'all_opt':0,'some_opt':0}
    def V(d,r):
        if r==0:
            S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig); return pa[(N+S)//2]*pb[(N-S)//2]
        if (d,r) in memo: return memo[(d,r)]
        vals=[]
        for e in range(P):
            d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
            vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
        m=max(vals); D=Dvals(d)
        keys={e:key(D,e,r) for e in range(P)}
        best=max(keys.values()); ch=[e for e in range(P) if keys[e]==best]
        st['states']+=1
        if all(vals[e]==m for e in ch): st['all_opt']+=1
        if any(vals[e]==m for e in ch): st['some_opt']+=1
        memo[(d,r)]=m; return m
    V(tuple([0]*P),N); print('variant',variant,'K',K,'N',N,st,flush=True)
