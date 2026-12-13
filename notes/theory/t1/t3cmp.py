import sys, collections, pickle, itertools
K=int(sys.argv[1]); T=int(sys.argv[2])
exec(open('t3test.py').read().split("layer={tuple([0]*P)}")[0].replace("K=int(sys.argv[1]); T=int(sys.argv[2])",""))
depth,ch,F=pickle.load(open('t3pot_K%d.pkl'%K,'rb'))
def hitting(o,W):
    # min number of pairs separating order o from every order in W
    sets=[frozenset(w for w in W if sig[w][e]!=sig[o][e]) for e in range(P)]
    for k in range(0,P+1):
        for comb in itertools.combinations(range(P),k):
            cov=set()
            for e in comb: cov|=sets[e]
            if cov>=set(W): return k
def kcost(d):
    Ss=Svals(d); Sm=max(Ss); Z=[i for i,S in enumerate(Ss) if S==Sm]
    if len(Z)>=2: return isocost(frozenset(Z)),'tie'
    o=Z[0]; m=min((Sm-S)//2 for i,S in enumerate(Ss) if i!=o)
    W=[i for i,S in enumerate(Ss) if (Sm-S)//2==m]
    return hitting(o,W),'m=%d'%min(m,3)
diff=collections.Counter(); ex={}
for d,t in depth.items():
    if t>T-12: continue
    k,typ=kcost(d)
    key=(typ,F[d]-(k-1)); diff[key]+=1
    ex.setdefault(key,d)
for k,v in sorted(diff.items()): print(k,v,'example',ex[k])
