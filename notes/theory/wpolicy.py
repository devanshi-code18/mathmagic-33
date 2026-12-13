# K=3 W: compare simple policies with the exact optimum (p=a/(a+b)).
import sys, itertools
from fractions import Fraction
from functools import lru_cache
pairs=[(0,1),(0,2),(1,2)]
perms=list(itertools.permutations(range(3)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
a,b=int(sys.argv[1]),int(sys.argv[2]); Nmax=int(sys.argv[3])
def topweights(d,N):
    tot=[0,0,0]
    for s,sg in zip(perms,sig):
        S=sum(x*y for x,y in zip(sg,d)); tot[s[0]]+=a**((N+S)//2)*b**((N-S)//2)
    return tot
def run(N,policy):
    @lru_cache(maxsize=None)
    def V(d,r):
        if r==0: return max(topweights(d,N))
        ks=policy(d,r) if policy else range(3)
        best=-1
        for k in ks:
            d1=list(d);d1[k]+=1;d2=list(d);d2[k]-=1
            v=V(tuple(d1),r-1)+V(tuple(d2),r-1)
            if v>best: best=v
        return best
    return V((0,0,0),N)
def pol_top2(d,r):
    # play the game between the two most likely winners (by posterior with p) 
    w=topweights(d,0) if False else None
    # use relative weights with exponent from S only (N irrelevant for ordering): weight ~ r^(S/2)
    tot=[Fraction(0)]*3
    for s,sg in zip(perms,sig):
        S=sum(x*y for x,y in zip(sg,d)); tot[s[0]]+=Fraction(a,b)**S if S>=0 else Fraction(b,a)**(-S)
    order=sorted(range(3),key=lambda i:-tot[i])
    i,j=sorted(order[:2]); return [pairs.index((i,j))]
for N in range(1,Nmax+1):
    opt=run(N,None); t2=run(N,pol_top2)
    print(N, 'opt',Fraction(opt,6*(a+b)**N), 'top2-policy', 'EQUAL' if t2==opt else float(Fraction(t2,opt)))
