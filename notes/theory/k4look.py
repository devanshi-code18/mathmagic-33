import itertools, pickle
K=4
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
NM='ABCD'
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Dvals(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]; Sm=max(Ss); return [(Sm-S)//2 for S in Ss]
out=pickle.load(open('k4U_2.pkl','rb'))
def prof(D,e,L=4):
    A=[0]*(L+1); B=[0]*(L+1)
    for i,x in enumerate(D):
        if x<=L: (A if sig[i][e]==1 else B)[x]+=1
    return A,B
def keyb(D,e):
    Z=[i for i,x in enumerate(D) if x==0]; zs=set(sig[i][e] for i in Z)
    A,B=prof(D,e,6)
    if len(zs)>1: return (1,min(A[0],B[0]),min(A[0]+A[1],B[0]+B[1]))
    side=zs.pop(); far=B if side==1 else A
    m=next((l for l in range(7) if far[l]>0),7)
    return (0,-m)+tuple(far[l] for l in range(m,7))
cnt=0
for d,U in out:
    D=Dvals(d)
    ks={e:keyb(D,e) for e in range(P)}; best=max(ks.values()); ch=set(e for e in range(P) if ks[e]==best)
    if not ch<=U:
        cnt+=1
        if cnt<=6:
            res=', '.join(f"{NM[i]}{NM[j]}:{d[e]:+d}" for e,(i,j) in enumerate(pairs) if d[e])
            mles=[''.join(NM[x] for x in perms[i]) for i,x in enumerate(D) if x==0]
            r1=[''.join(NM[x] for x in perms[i]) for i,x in enumerate(D) if x==1]
            print('results',res,'| MLE',mles,'| level1',r1)
            for e,(i,j) in enumerate(pairs):
                A,B=prof(D,e)
                print('   ',NM[i]+NM[j],'U' if e in U else ' ','rule' if e in ch else '    ','side',NM[i]+'>'+NM[j],A,'side',NM[j]+'>'+NM[i],B)
print('fail count',cnt,'of',len(out))
