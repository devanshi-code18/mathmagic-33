# Test rule: play an edge minimizing margin m_e = min over orders s with s disagreeing on e with SOME optimal order... variants
import sys, itertools
from k3poly import sig, perms
def margins(d):
    Ss=[sum(x*y for x,y in zip(sg,d)) for sg in sig]
    Smax=max(Ss)
    opt=[i for i,S in enumerate(Ss) if S==Smax]
    m=[]
    for e in range(3):
        best=None
        for o in opt:
            for i,S in enumerate(Ss):
                if sig[i][e]!=sig[o][e]:
                    v=(Smax-S)//2
                    if best is None or v<best: best=v
        m.append(best)
    return m
def check(N,a,b):
    powa=[a**k for k in range(N+1)]; powb=[b**k for k in range(N+1)]
    def leaf(d):
        S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig); k=(N+S)//2
        return powa[k]*powb[N-k]
    memo={}; bad=[]
    def V(d,r):
        if r==0: return leaf(d)
        if (d,r) in memo: return memo[(d,r)]
        vals=[]
        for k in range(3):
            d1=list(d); d1[k]+=1; d2=list(d); d2[k]-=1
            vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
        m=max(vals); mg=margins(d); mm=min(mg)
        for k in range(3):
            if mg[k]==mm and vals[k]!=m: bad.append((d,r,mg,vals))
        memo[(d,r)]=m
        return m
    V((0,0,0),N)
    return bad
if __name__=='__main__':
    for N in range(1,int(sys.argv[1])+1):
        nb=0
        for a,b in [(2,1),(3,1),(3,2),(9,1),(11,10),(99,1),(101,100)]:
            bad=check(N,a,b)
            if bad: print(N,a,b,'BAD',len(bad),bad[:4]); nb+=1
        print(N,'done',nb,flush=True)
