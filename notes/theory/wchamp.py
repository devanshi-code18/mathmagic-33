# W, K players: maximin-champion strategy. Forward DP on d-states for each true order; error = P(final champion != true top).
import sys, itertools, math
K=int(sys.argv[1]); Nmax=int(sys.argv[2]); p=float(sys.argv[3]) if len(sys.argv)>3 else 2/3
q=1-p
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
    return c,j
def run(truth):
    rank={x:r for r,x in enumerate(truth)}
    dist={tuple([0]*len(pairs)):1.0}
    errs=[]
    for N in range(1,Nmax+1):
        nd={}
        for d,pr in dist.items():
            c,j=move(d)
            a,b=min(c,j),max(c,j); e=idx[(a,b)]
            pa = p if rank[a]<rank[b] else q   # prob a beats b
            d1=list(d); d1[e]+=1; d2=list(d); d2[e]-=1
            t1,t2=tuple(d1),tuple(d2)
            nd[t1]=nd.get(t1,0)+pr*pa; nd[t2]=nd.get(t2,0)+pr*(1-pa)
        dist=nd
        err=sum(pr for d,pr in dist.items() if champion(d)!=truth[0])
        errs.append(err)
    return errs,len(dist)
tot=None
truths=list(itertools.permutations(range(K)))
for t in truths:
    e,ns=run(t)
    tot=e if tot is None else [x+y for x,y in zip(tot,e)]
tot=[x/len(truths) for x in tot]
C=-math.log(p**(1/K)*q**(1-1/K)+p**(1-1/K)*q**(1/K))
print('K',K,'p',p,'C_1/K',round(C,5),'states at end',ns)
for N in range(10,Nmax+1,10):
    r=-(math.log(tot[N-1])-math.log(tot[N-5]))/4
    print(N,'err %.3e'%tot[N-1],'local rate %.5f'%r)
