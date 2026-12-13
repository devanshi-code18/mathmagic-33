# For K=3 R: for each N,e compute max #leaves with u*<=e (liar game) by DP and compare with policy's cumulative count
import sys; sys.path.insert(0,'.')
from k3poly import sig
from hexpol import run
def dp(N,e):
    memo={}
    def V(d,n):
        r=N-n
        S=max(sum(x*y for x,y in zip(sg,d)) for sg in sig)
        u=(n-S)//2
        if u>e: return 0
        if r==0: return 1
        # quick bound: if u+? ... no pruning beyond
        key=(d,n)
        if key in memo: return memo[key]
        best=0
        for k in range(3):
            d1=list(d); d1[k]+=1; d2=list(d); d2[k]-=1
            v=V(tuple(d1),n+1)+V(tuple(d2),n+1)
            if v>best: best=v
        memo[key]=best; return best
    return V((0,0,0),0)
Nmax=int(sys.argv[1])
res,_=run(Nmax)
for N in range(1,Nmax+1):
    row=[]
    for e in range(0,N//2+1):
        G=sum(c for j,c in res[N].items() if j<=e)
        m=dp(N,e)
        row.append('ok' if m==G else f'DIFF(e={e}:dp {m} pol {G})')
    print(N,row,flush=True)
