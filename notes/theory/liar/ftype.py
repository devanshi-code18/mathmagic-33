import itertools, pickle, collections, sys
exec(open('fstar.py').read().split("layers=[{tuple([0]*P)}]")[0].replace("T=int(sys.argv[1]); pol=sys.argv[2] if len(sys.argv)>2 else 'adj'","T=0; pol='adj'"))
(allF,)=pickle.load(open('fstar_adj.pkl','rb'))
PI={p:i for i,p in enumerate(perms)}
syms=[]
for g in itertools.permutations(range(K)):
    for rev in (False,True):
        m=[]
        for s in perms:
            t=tuple(g[x] for x in s)
            if rev: t=t[::-1]
            m.append(PI[t])
        syms.append(m)
def gaps(d):
    Ss=Svals(d); Sm=max(Ss); return [(Sm-S)//2 for S in Ss]
def key(d,L,M0):
    D=gaps(d); nz=[x for x in D if x>0]; m=min(nz) if nz else 0
    if D.count(0)>=2: m=0
    def f(x):
        if x==0: return 0
        return 1+min(x-m, L) if m>0 else min(x,L+1)
    v=[f(x) for x in D]
    best=None
    for mp in syms:
        w=[0]*24
        for i in range(24): w[mp[i]]=v[i]
        t=tuple(w)
        if best is None or t<best: best=t
    return (min(m,M0),best)
for L,M0 in [(2,2),(3,2),(3,3),(4,3),(5,4)]:
    tab=collections.defaultdict(set)
    for t,Fd in allF.items():
        for d,val in Fd.items():
            Ss=sorted(Svals(d),reverse=True); tau=(3*Ss[1]+Ss[0])/2
            tab[key(d,L,M0)].add(val-tau)
    bad=sum(1 for v in tab.values() if len(v)>1)
    print('L',L,'M0',M0,'types',len(tab),'inconsistent',bad,flush=True)
