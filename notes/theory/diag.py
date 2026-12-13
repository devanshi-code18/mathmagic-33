import sys; sys.path.insert(0,'.')
from hexpol import run
from math import comb
from fractions import Fraction
Nmax=int(sys.argv[1])
res,_=run(Nmax)
E={}
for N,t in enumerate(res):
    for j in range(N+1):
        E[(N,j)]=6*comb(N,j)-t.get(j,0)
def polyfit(pts):
    # Newton forward differences to find degree
    vals=[v for _,v in pts]; deg=None
    diffs=[vals]
    while len(diffs[-1])>1:
        nd=[b-a for a,b in zip(diffs[-1],diffs[-1][1:])]; diffs.append(nd)
        if all(x==0 for x in nd) and len(nd)>=3: return len(diffs)-2
    return None
for t in range(0,7):
    pts=[]
    for j in range(1,60):
        N=3*j+2-t
        if 0<=N<=Nmax: pts.append((j,E[(N,j)]))
    print('t',t,'first vals',[v for _,v in pts[:10]])
    for s in range(0,8):
        d=polyfit(pts[s:])
        if d is not None: print('   from j=',pts[s][0],'poly degree',d); break
