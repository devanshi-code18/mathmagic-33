# Pathwise test for maximin-champion W strategy: over all label sequences (truth = identity order, T=0),
# among error paths (m_T(N) <= 0) find max of F = min over u of [ S_u/(K-1) + (S_N - S_u) ]  (S = sum of ALL game labels)
# Also variant with S over T-games only.
import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2])
pairs=list(itertools.combinations(range(K),2)); idx={pr:e for e,pr in enumerate(pairs)}
def dget(d,x,y): return d[idx[(x,y)]] if x<y else -d[idx[(y,x)]]
def champion(d):
    best=None
    for x in range(K):
        m=min(dget(d,x,j) for j in range(K) if j!=x)
        if best is None or m>best[0]: best=(m,x)
    return best[1]
def move(d):
    c=champion(d)
    j=min((j for j in range(K) if j!=c), key=lambda j:(dget(d,c,j),j))
    return min(c,j),max(c,j)
# DFS over label sequences; truth identity: lower index = stronger; label +1 => stronger wins => d[e]+=1 for e=(a,b), a<b
def Fval(Ss):
    N=len(Ss)-1; SN=Ss[-1]
    return min(Ss[u]/(K-1)+(SN-Ss[u]) for u in range(N+1))
for N in range(2,Nmax+1):
    worst_all=-1e9; worst_T=-1e9; nerr=0
    stack=[(tuple([0]*len(pairs)),[0],[0],0)]
    while stack:
        d,Sa,St,t=stack.pop()
        if t==N:
            mT=min(dget(d,0,j) for j in range(1,K))
            if mT<=0:
                nerr+=1
                worst_all=max(worst_all,Fval(Sa)); worst_T=max(worst_T,Fval(St))
            continue
        a,b=move(d); e=idx[(a,b)]
        for lab in (1,-1):
            d1=list(d); d1[e]+=lab
            isT = (a==0)
            stack.append((tuple(d1),Sa+[Sa[-1]+lab],St+[St[-1]+(lab if isT else 0)],t+1))
    print('K',K,'N',N,'error paths',nerr,'max F(all labels)',round(worst_all,3),'max F(T labels)',round(worst_T,3),flush=True)
