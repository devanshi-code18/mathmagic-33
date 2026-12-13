# Optimal value function F_r(state) for K=3 R as polynomial in x (coeffs of x^k, k=delta u*), states as (a,b,L) MLE-relative.
import sys, itertools
from k3poly import sig
from functools import lru_cache
# d=(AB,AC,BC). MLE ABC: a=d_AB, b=d_BC, L=d_AC.
def ustar(d,n):
    S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig); return (n-S)//2
@lru_cache(maxsize=None)
def F(d,r):
    # returns tuple poly in x of sum over leaves x^{u*_final - u*_now}; use n=0 baseline: u* relative computed via S
    S0=max(sum(x*y for x,y in zip(sg,d)) for sg in sig)
    if r==0: return (1,)
    best=None
    for k in range(3):
        tot=[0]*(r+1)
        for s in (1,-1):
            d1=list(d); d1[k]+=s; d1=tuple(d1)
            S1=max(sum(x*y for x,y in zip(sg,d1)) for sg in sig)
            inc=(1-(S1-S0))//2  # S1-S0=+1 -> 0, -1 -> 1
            sub=F(d1,r-1)
            for i,c in enumerate(sub): tot[i+inc]+=c
        tot=tuple(tot)
        if best is None or tot>best: best=tot  # lexicographic on low powers first = dominance check below
    return best
r=int(sys.argv[1])
rows={}
for a in range(0,5):
  for b in range(a,6):
    for L in range(-a,6):
        d=(a,L,b)
        rows[(a,b,L)]=F(d,r)
groups={}
for k,v in rows.items(): groups.setdefault(v,[]).append(k)
for v,ks in sorted(groups.items(), key=lambda kv: kv[0], reverse=True):
    print(v, ks)
