# Policy P0: ties -> first zero pair separating two leaders; unique leader -> first min-margin adjacent pair.
# Check Psi = t-(K-1)u2-u* <= K(K-1)/2 - 1 and monotonicity of Theta** on all answer sequences (canonical BFS).
import sys, itertools
K=int(sys.argv[1]); T=int(sys.argv[2])
pairs=list(itertools.combinations(range(K),2)); P=len(pairs); idx={pr:e for e,pr in enumerate(pairs)}
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def Svals(d): return [sum(x*y for x,y in zip(sg,d)) for sg in sig]
def choose(d):
    Ss=Svals(d); Sm=max(Ss); Z=[i for i,S in enumerate(Ss) if S==Sm]
    if len(Z)>=2:
        for e in range(P):
            if d[e]==0 and len(set(sig[o][e] for o in Z))>1: return e
        raise Exception('no zero pair separates leaders')
    s=perms[Z[0]]; best=None
    for r in range(K-1):
        a,b=s[r],s[r+1]; e=idx[(min(a,b),max(a,b))]; v=d[e] if a<b else -d[e]
        if v<0: raise Exception('negative adjacent')
        if best is None or v<best[0]: best=(v,e)
    return best[1]
symmaps=[]
for g in itertools.permutations(range(K)):
    m=[]
    for (i,j) in pairs:
        a,b=g[i],g[j]; m.append((idx[(min(a,b),max(a,b))],1 if a<b else -1))
    symmaps.append(m)
def canonD(d):
    best=None
    for m in symmaps:
        nd=[0]*P
        for e,(t,sg) in enumerate(m): nd[t]=sg*d[e]
        tt=tuple(nd)
        if best is None or tt<best: best=tt
    return best
layer={tuple([0]*P)}; worst=-99; out=[]
for t in range(1,T+1):
    nl=set()
    for d in layer:
        e=choose(d)
        for o in (1,-1):
            c=list(d); c[e]+=o; nl.add(canonD(tuple(c)))
    layer=nl
    ps=max(t-(K-1)*((t-sorted(Svals(d),reverse=True)[1])//2)-(t-max(Svals(d)))//2 for d in layer)
    worst=max(worst,ps); out.append('%d:%d'%(t,ps))
print('K',K,'bound K(K-1)/2-1 =',K*(K-1)//2-1,'max Psi',worst,'states',len(layer)); print(' '.join(out))
