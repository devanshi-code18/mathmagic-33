# K-player R: optimal strategy's success polynomial (coefficients by u*) at different p; check p-independence.
import sys, itertools
K=int(sys.argv[1]); Nmax=int(sys.argv[2])
pairs=list(itertools.combinations(range(K),2)); P=len(pairs)
perms=list(itertools.permutations(range(K)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def run(N,a,b):
    pa=[a**k for k in range(N+1)]; pb=[b**k for k in range(N+1)]
    memo={}
    def V(d,r):
        if r==0:
            S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig); k=(N+S)//2
            return (pa[k]*pb[N-k], ((k,1),))
        if (d,r) in memo: return memo[(d,r)]
        best=None
        for e in range(P):
            d1=list(d);d1[e]+=1;d2=list(d);d2[e]-=1
            v1,p1=V(tuple(d1),r-1); v2,p2=V(tuple(d2),r-1)
            v=v1+v2
            if best is None or v>best[0]:
                dd=dict(p1)
                for k,c in p2: dd[k]=dd.get(k,0)+c
                best=(v,tuple(sorted(dd.items())))
        memo[(d,r)]=best; return best
    return V(tuple([0]*P),N)[1]
for N in range(1,Nmax+1):
    polys=[run(N,a,b) for a,b in [(2,1),(3,1),(11,10),(9,1)]]
    print(N,'SAME' if len(set(polys))==1 else 'DIFF', polys[0] if len(set(polys))==1 else polys, flush=True)
