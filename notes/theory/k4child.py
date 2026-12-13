import sys, itertools, pickle
K=4
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Dvals(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]; Sm=max(Ss); return [(Sm-S)//2 for S in Ss]
def childkey(D,e,L=6):
    # absolute level counts of the two children; key = lexicographic over L of min(cum_A, cum_B), then max(...)?
    cA=[0]*(L+2); cB=[0]*(L+2)
    for i,x in enumerate(D):
        if sig[i][e]==1:   # side A
            if x+1<=L: cA[x+1]+=1
            if x<=L: cB[x]+=1
        else:
            if x<=L: cA[x]+=1
            if x+1<=L: cB[x+1]+=1
    k=[]; sa=sb=0
    for l in range(L+1):
        sa+=cA[l]; sb+=cB[l]; k.append(min(sa,sb))
    return tuple(k)
for RHO in (2,3):
    out=pickle.load(open('k4U_%d.pkl'%RHO,'rb'))
    good=0; bad=[]
    for d,U in out:
        D=Dvals(d)
        keys={e:childkey(D,e) for e in range(P)}
        best=max(keys.values()); ch=set(e for e in range(P) if keys[e]==best)
        if ch<=U: good+=1
        else: bad.append((d,sorted(pairs[e] for e in ch),sorted(pairs[e] for e in U)))
    print('RHO',RHO,'rule argmax subset of universal set:',good,'of',len(out)); 
    for x in bad[:4]: print('  ',x)
