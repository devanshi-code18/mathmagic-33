import sys; sys.argv=[sys.argv[0]]+sys.argv[1:]
K=int(sys.argv[1]); T=int(sys.argv[2])
exec(open('t3pol.py').read().replace("K=int(sys.argv[1]) if len(sys.argv)>1 else 4","K=%d"%K))
# canonical representation by relabeling (symmetry) for BFS dedup
symmaps=[]
for g in itertools.permutations(range(K)):
    m=[]
    for (i,j) in pairs:
        a,b=g[i],g[j]; m.append((idx[(min(a,b),max(a,b))], 1 if a<b else -1))
    symmaps.append(m)
def canonD(d):
    best=None
    for m in symmaps:
        nd=[0]*P
        for e,(t,sg) in enumerate(m): nd[t]=sg*d[e]
        tt=tuple(nd)
        if best is None or tt<best: best=tt
    return best
layer={tuple([0]*P)}; worstG=-99; worstPsi=-99; out=[]
for t in range(1,T+1):
    nl=set()
    for d in layer:
        e=choose(d)
        for o in (1,-1):
            c=list(d); c[e]+=o; nl.add(canonD(tuple(c)))
    layer=nl
    g=-99; ps=-99
    for d in layer:
        Ss=sorted(Svals(d),reverse=True); u2=(t-Ss[1])//2; us=(t-Ss[0])//2
        g=max(g,t-K*u2); ps=max(ps,t-(K-1)*u2-us)
    worstG=max(worstG,g); worstPsi=max(worstPsi,ps); out.append('%d:%d/%d'%(t,g,ps))
print('K',K,'states',len(layer),'max G',worstG,'max Psi',worstPsi); print(' '.join(out))
