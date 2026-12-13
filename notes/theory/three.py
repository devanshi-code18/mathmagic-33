# Unconstrained 3-particle model: positions m (same parity, >=0). Each step choose partition (eps up to sign),
# coin applies +eps or -eps with reflection |.|. Value = sum over 2^r leaves of x^{#down steps of max} (poly coeffs).
import sys
from functools import lru_cache
PARTS=[(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]
def step(m,e,s):
    return tuple(sorted((abs(mi+s*ei) for mi,ei in zip(m,e)),reverse=True))
@lru_cache(maxsize=None)
def V(m,r):
    if r==0: return (1,)
    best=None; vals={}
    for e in PARTS:
        tot=[0]*(r+1)
        for s in (1,-1):
            c=step(m,e,s); inc=0 if c[0]>m[0] else 1
            for i,cc in enumerate(V(c,r-1)): tot[i+inc]+=cc
        vals[e]=tuple(tot)
    best=max(vals.values())
    return best
def opts(m,r):
    vals={}
    for e in PARTS:
        tot=[0]*(r+1)
        for s in (1,-1):
            c=step(m,e,s); inc=0 if c[0]>m[0] else 1
            for i,cc in enumerate(V(c,r-1)): tot[i+inc]+=cc
        vals[e]=tuple(tot)
    return vals
if __name__=='__main__':
    R=int(sys.argv[1])
    # check: optimum equals K=3 R table from (0,0,0)
    for r in range(R+1):
        print(r, V((0,0,0),r))
    # check top-two split optimal (patterns (1,-1,1) and (-1,1,1)) and whether both are; and z-independence
    nonopt=0; notboth=0; zdep=0
    for r in range(1,R+1):
      for x in range(0,12):
        for y in range(0,x+1):
          for z in range(0,y+1):
            if (x-y)%2 or (y-z)%2: continue
            m=(x,y,z); vals=opts(m,r); b=max(vals.values())
            c,d=vals[(1,-1,1)],vals[(-1,1,1)]
            if max(c,d)!=b: nonopt+=1; print('NONOPT',m,r,vals) if nonopt<4 else None
            if c!=d: notboth+=1
            if z>=2 and V(m,r)!=V((x,y,z-2),r): zdep+=1
    print('nonopt',nonopt,'C!=D',notboth,'z-dependence',zdep)
