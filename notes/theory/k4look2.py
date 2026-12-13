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
def margins(D):
    opt=[i for i,x in enumerate(D) if x==0]; mg=[]
    for e in range(P):
        best=None
        for o in opt:
            for i in range(24):
                if sig[i][e]!=sig[o][e] and (best is None or D[i]<best): best=D[i]
        mg.append(best)
    return mg
def childstats(d,e,L=3):
    out=[]
    for s in (1,-1):
        d1=list(d); d1[e]+=s; D=Dvals(tuple(d1))
        out.append(tuple(sum(1 for x in D if x==l) for l in range(L+1)))
    return sorted(out)
out=pickle.load(open('k4U_2.pkl','rb'))
import collections
pat=collections.Counter(); shown=0
for d,U in out:
    D=Dvals(d); mg=margins(D); mm=min(mg); MM=[e for e in range(P) if mg[e]==mm]
    if set(MM)<=U: continue
    # states where some min-margin game is not universal
    rows=[(pairs[e],e in U,childstats(d,e)) for e in MM]
    if shown<10:
        res=', '.join(f"{NM[i]}{NM[j]}:{d[e]:+d}" for e,(i,j) in enumerate(pairs) if d[e])
        print('results',res,'margin',mm)
        for pr,u,cs in rows: print('    ',NM[pr[0]]+NM[pr[1]],'U' if u else '-',cs)
        shown+=1
print('states with non-universal min-margin games:',sum(1 for d,U in out if not set([e for e in range(P) if margins(Dvals(d))[e]==min(margins(Dvals(d)))])<=U),'of',len(out))
