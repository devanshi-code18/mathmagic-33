import json, sys
from math import comb
P=2**61-1
res=json.load(open('k3R_coef_240.json'))
def seq_at(xn,xd):
    out=[]
    for N,t in enumerate(res):
        # error polynomial E_N(x) = sum_j (6C(N,j)-c_N(j)) x^j  evaluated at x=xn/xd, scaled by xd^N -> integer
        E=sum((6*comb(N,j)-int(t.get(str(j),0)))*xn**j*xd**(N-j) for j in range(N+1))
        out.append(E)
    return out
def rank_null(rows,ncols):
    rows=[[v%P for v in r] for r in rows]; piv=[]; R=0
    for c in range(ncols):
        p=None
        for i in range(R,len(rows)):
            if rows[i][c]: p=i;break
        if p is None: continue
        rows[R],rows[p]=rows[p],rows[R]
        inv=pow(rows[R][c],P-2,P); rows[R]=[v*inv%P for v in rows[R]]
        for i in range(len(rows)):
            if i!=R and rows[i][c]:
                f=rows[i][c]; rows[i]=[(a-f*b)%P for a,b in zip(rows[i],rows[R])]
        piv.append(c); R+=1
    return ncols-R
seq=seq_at(1,2)
found=False
for tot in range(2,26):
    for r in range(1,tot):
        d=tot-r
        nun=(r+1)*(d+1)
        if nun+10>len(seq)-r-5: continue
        rows=[]
        for N in range(r+5,len(seq)):
            rows.append([pow(N,k,P)*seq[N-i]%P for i in range(r+1) for k in range(d+1)])
        nl=rank_null(rows,nun)
        if nl>0:
            print('found recurrence order',r,'degree',d,'nullity',nl); found=True; break
    if found: break
if not found: print('none up to total 25')
