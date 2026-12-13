# Check: for K=3 R, at every state (d, r) with r>=1 reachable or not (all |d_e|<=N), every edge with minimal |d_e| is optimal.
import sys
from k3poly import sig
def check(N,a,b):
    powa=[a**k for k in range(N+1)]; powb=[b**k for k in range(N+1)]
    def leaf(d):
        S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig); k=(N+S)//2
        return powa[k]*powb[N-k]
    memo={}
    bad=[]
    def V(d,r):
        if r==0: return leaf(d)
        if (d,r) in memo: return memo[(d,r)]
        vals=[]
        for k in range(3):
            d1=list(d); d1[k]+=1; d2=list(d); d2[k]-=1
            vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
        m=max(vals)
        mn=min(abs(x) for x in d)
        for k in range(3):
            if abs(d[k])==mn and vals[k]!=m: bad.append((d,r,vals))
        memo[(d,r)]=m
        return m
    V((0,0,0),N)
    return bad
for N in range(1,int(sys.argv[1])+1):
    for a,b in [(2,1),(3,1),(3,2),(9,1),(11,10),(99,1),(101,100)]:
        bad=check(N,a,b)
        if bad: print(N,a,b,'BAD',len(bad),bad[:3])
    print(N,'done',flush=True)
