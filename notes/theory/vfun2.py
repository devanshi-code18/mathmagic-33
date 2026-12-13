import sys
from k3poly import sig
from functools import lru_cache
sys.setrecursionlimit(10000)
@lru_cache(maxsize=None)
def F(d,r):
    S0=max(sum(x*y for x,y in zip(sg,d)) for sg in sig)
    if r==0: return (1,)
    best=None
    for k in range(3):
        tot=[0]*(r+1)
        for s in (1,-1):
            d1=list(d); d1[k]+=s; d1=tuple(d1)
            S1=max(sum(x*y for x,y in zip(sg,d1)) for sg in sig)
            inc=(1-(S1-S0))//2
            for i,c in enumerate(F(d1,r-1)): tot[i+inc]+=c
        tot=tuple(tot)
        if best is None or tot>best: best=tot
    return best
def wsorted(d):
    Ss=sorted(set(abs(sum(x*y for x,y in zip(sg,d))) for sg in sig))
    vals=sorted([abs(sum(x*y for x,y in zip(sg,d))) for sg in sig],reverse=True)
    return tuple(vals[::2])  # each |w| appears twice (s and reverse)
r=int(sys.argv[1]); B=int(sys.argv[2])
groups={}
bad=0
for x in range(-B,B+1):
  for y in range(-B,B+1):
    for z in range(-B,B+1):
      d=(x,y,z); key=wsorted(d)
      v=F(d,r)
      if key in groups and groups[key][0]!=v:
          bad+=1
          if bad<5: print('MISMATCH',key,d,v,groups[key])
      groups.setdefault(key,(v,d))
print('r',r,'B',B,'classes',len(groups),'mismatches',bad)
