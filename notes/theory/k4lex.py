import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); a,b=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>4 else (2,1)
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Dvals(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]; Sm=max(Ss); return [(Sm-S)//2 for S in Ss]
def lexkey(D,e,L):
    A=[0]*(L+1); B=[0]*(L+1)
    for i,x in enumerate(D):
        if x<=L: (A if sig[i][e]==1 else B)[x]+=1
    key=[]; ca=cb=0
    for l in range(L+1):
        ca+=A[l]; cb+=B[l]; key.append(min(ca,cb))
    return tuple(key)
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
        L=min(r+1, max(D))
        keys={e:lexkey(D,e,L) for e in range(P)}
        best=max(keys.values()); ch=[e for e in range(P) if keys[e]==best]
        st['states']+=1
        if all(vals[e]==m for e in ch): st['all_opt']+=1
        if any(vals[e]==m for e in ch): st['some_opt']+=1
        memo[(d,r)]=m; return m
    V(tuple([0]*P),N); print('K',K,'N',N,st,flush=True)
