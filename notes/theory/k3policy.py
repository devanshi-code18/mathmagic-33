import sys, itertools
from k3poly import pairs, perms, sig
# R, K=3, p-independent? use p=2/3 and p=9/10, report optimal edge classes at each reachable state
def policy(N,a,b):
    powa=[a**k for k in range(N+1)]; powb=[b**k for k in range(N+1)]
    def leaf(d):
        S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig); k=(N+S)//2
        return powa[k]*powb[N-k]
    memo={}
    def V(d,r):
        if r==0: return leaf(d)
        if (d,r) in memo: return memo[(d,r)][0]
        vals=[]
        for k in range(3):
            d1=list(d); d1[k]+=1; d2=list(d); d2[k]-=1
            vals.append(V(tuple(d1),r-1)+V(tuple(d2),r-1))
        m=max(vals); memo[(d,r)]=(m,[k for k in range(3) if vals[k]==m],vals)
        return m
    V((0,0,0),N)
    return memo
def cls(d):
    # state description: abs values, cyclic flag (d=(AB,AC,BC); cyclic iff AB>0,BC>0,AC<0 or reverse)
    ab,ac,bc=d
    cyc = (ab>0 and bc>0 and ac<0) or (ab<0 and bc<0 and ac>0)
    return cyc
N=int(sys.argv[1])
out={}
for (a,b) in [(2,1),(9,1),(11,10)]:
    memo=policy(N,a,b)
    for (d,r),(m,opt,vals) in memo.items():
        ab=[abs(x) for x in d]
        key=(tuple(sorted(ab)),cls(d),r)
        # describe optimal edges by their |d| value
        desc=tuple(sorted(set(ab[k] for k in opt)))
        out.setdefault(key,{})[(a,b)]=desc
for key in sorted(out, key=lambda k:(-k[2],sum(k[0]),k)):
    v=out[key]
    flag='' if len(set(v.values()))==1 else '  <-- p-dependent'
    print(key, v[(2,1)], flag)
