"""K=3: optimal strategy at p=a/(a+b), returns its success polynomial sum_k c_k p^k q^(N-k) (times 1/6).
Also reports whether the optimal polynomial is unique (ties with different polys)."""
import sys, itertools
from functools import lru_cache
pairs=[(0,1),(0,2),(1,2)]
perms=list(itertools.permutations(range(3)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}
    sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
def run(N,mode,a,b):
    powa=[a**k for k in range(N+1)]; powb=[b**k for k in range(N+1)]
    def leaf(d):
        Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]
        if mode=='R':
            S=max(Ss); k=(N+S)//2
            return powa[k]*powb[N-k], {k:1}
        tot={}
        for s,S in zip(perms,Ss):
            tot.setdefault(s[0],[]).append((N+S)//2)
        best=None
        for x,ks in tot.items():
            v=sum(powa[k]*powb[N-k] for k in ks)
            if best is None or v>best[0]:
                poly={}
                for k in ks: poly[k]=poly.get(k,0)+1
                best=(v,poly)
        return best
    memo={}
    ties=[0]
    def V(d,r):
        if r==0: return leaf(d)
        key=(d,r)
        if key in memo: return memo[key]
        cands=[]
        for k in range(3):
            d1=list(d); d1[k]+=1; d2=list(d); d2[k]-=1
            v1,p1=V(tuple(d1),r-1); v2,p2=V(tuple(d2),r-1)
            poly=dict(p1)
            for e,c in p2.items(): poly[e]=poly.get(e,0)+c
            cands.append((v1+v2,poly))
        m=max(c[0] for c in cands)
        bestpolys=[c[1] for c in cands if c[0]==m]
        if any(bp!=bestpolys[0] for bp in bestpolys): ties[0]+=1
        memo[key]=(m,bestpolys[0])
        return memo[key]
    v,poly=V((0,0,0),N)
    return v,poly,ties[0]
if __name__=='__main__':
    mode=sys.argv[1]; Nmax=int(sys.argv[2])
    ps=[(2,1),(3,1),(3,2),(9,1),(11,10),(5,4)]
    for N in range(Nmax+1):
        polys=[]
        for a,b in ps:
            v,poly,t=run(N,mode,a,b)
            polys.append((tuple(sorted(poly.items())),t))
        same=all(p[0]==polys[0][0] for p in polys)
        print(N,'same' if same else 'DIFF', [p[1] for p in polys], polys[0][0] if same else [p[0] for p in polys])
