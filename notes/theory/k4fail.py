import sys, itertools
K=4; Nmax=int(sys.argv[1]); a,b=2,1
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Dvals(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]; Sm=max(Ss); return [(Sm-S)//2 for S in Ss]
def margins(D):
    opt=[i for i,x in enumerate(D) if x==0]; mg=[]
    for e in range(P):
        best=None
        for o in opt:
            for i in range(len(perms)):
                if sig[i][e]!=sig[o][e] and (best is None or D[i]<best): best=D[i]
        mg.append(best)
    return mg
def profile(D,e,maxl=4):
    # counts of orders at each D level on side +1 and side -1 of pair e
    A=[0]*(maxl+1); B=[0]*(maxl+1)
    for i,x in enumerate(D):
        if x<=maxl:
            (A if sig[i][e]==1 else B)[x]+=1
    return A,B
N=Nmax
pa=[a**k for k in range(N+1)]; pb=[b**k for k in range(N+1)]
memo={}; fails=[]
def V(d,r):
    if r==0:
        S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig); return pa[(N+S)//2]*pb[(N-S)//2]
    if (d,r) in memo: return memo[(d,r)]
    vals=[]
    for e in range(P):
        d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
        vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
    m=max(vals); D=Dvals(d); mg=margins(D); mm=min(mg)
    MM=[e for e in range(P) if mg[e]==mm]
    T=[i for i,x in enumerate(D) if x<=mm]
    sc={e:min(sum(1 for i in T if sig[i][e]==1), sum(1 for i in T if sig[i][e]==-1)) for e in MM}
    bs=max(sc.values()); ch=[e for e in MM if sc[e]==bs]
    if not all(vals[e]==m for e in ch):
        fails.append((d,r,mm,[(pairs[e],mg[e],sc.get(e),vals[e]==m,profile(D,e)) for e in range(P)]))
    memo[(d,r)]=m; return m
V(tuple([0]*P),N)
print('fails',len(fails))
seen=set()
for d,r,mm,info in fails:
    key=(r,mm)
    print('d',d,'r',r,'minmargin',mm)
    for pr,mgv,scv,opt,(A,B) in info:
        print('   pair',pr,'margin',mgv,'Tbal',scv,'OPT' if opt else '   ','side+',A,'side-',B)
    if len(seen)>3: break
    seen.add(d)
