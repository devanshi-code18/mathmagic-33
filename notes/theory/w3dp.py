# K=3 winner DP for a single N (exact ints), relabelling symmetry; prints value and error.
import sys, itertools, time
from fractions import Fraction
sys.setrecursionlimit(100000)
pairs=[(0,1),(0,2),(1,2)]; pidx={pr:i for i,pr in enumerate(pairs)}
perms=list(itertools.permutations(range(3)))
sig=[]
for s in perms:
    pos={x:r for r,x in enumerate(s)}; sig.append(tuple(1 if pos[i]<pos[j] else -1 for (i,j) in pairs))
relab=[]
for g in perms:
    m=[]
    for (i,j) in pairs:
        gi,gj=g[i],g[j]
        m.append((pidx[(gi,gj)],1) if gi<gj else (pidx[(gj,gi)],-1))
    relab.append(m)
def canon(d):
    best=None
    for m in relab:
        e=[0,0,0]
        for k,(t,sg) in enumerate(m): e[t]=sg*d[k]
        e=tuple(e)
        if best is None or e<best: best=e
    return best
def run(N,a,b):
    pa=[a**k for k in range(N+1)]; pb=[b**k for k in range(N+1)]
    memo={}
    def leaf(d):
        tot=[0,0,0]
        for s,sg in zip(perms,sig):
            S=sg[0]*d[0]+sg[1]*d[1]+sg[2]*d[2]
            tot[s[0]]+=pa[(N+S)//2]*pb[(N-S)//2]
        return max(tot)
    def V(d,r):
        if r==0: return leaf(d)
        key=(canon(d),r)
        v=memo.get(key)
        if v is not None: return v
        best=-1
        for k in range(3):
            d1=list(d); d1[k]+=1; d2=list(d); d2[k]-=1
            v=V(tuple(d1),r-1)+V(tuple(d2),r-1)
            if v>best: best=v
        memo[key]=best; return best
    v=V((0,0,0),N)
    return Fraction(v,6*(a+b)**N)
if __name__=='__main__':
    a,b=int(sys.argv[1]),int(sys.argv[2])
    for N in [int(x) for x in sys.argv[3].split(',')]:
        t=time.time(); f=run(N,a,b)
        e=1-f
        import math
        print(N, f, 'err', float(e), 'logerr', math.log(e.numerator)-math.log(e.denominator), 'secs', round(time.time()-t,1), flush=True)
