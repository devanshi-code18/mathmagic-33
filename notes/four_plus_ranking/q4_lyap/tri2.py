# 3D reduced problem: f(m1,m2,m3) on sorted triples, m1 >= 1; exact harmonicity at bulk / tie / triple-tie states
# (children with m1 = 0 excluded); look for f >= 1 in a span of s^{a m1 + b m2 + c m3} * poly(gaps).
import numpy as np, sys, itertools
from scipy.optimize import linprog
s=float(sys.argv[1]); M=int(sys.argv[2]); deg=int(sys.argv[3])
pF=s**3/(s*s+1); qF=1/(s*(s*s+1))
states=[(a,b,c) for a in range(1,M+1) for b in range(a,M+1) for c in range(b,M+1)]
def kids(x):
    m1,m2,m3=x
    if m1<m2:   # bulk: min pair alone
        up=tuple(sorted((m1+1,m2,m3))); dn=(m1-1,m2,m3); return [(qF,up),(pF,dn)]
    if m2<m3:   # tie of two
        return [(pF,(m1,m1+1,m3)),(pF,(m1-1,m1,m3))]
    return [(pF,(m1,m1,m1+1)),(pF,(m1-1,m1,m1))]
basis=[]
for a in [1,3]:
  for b in [-3,-2,-1,0,1]:
    for c in [-3,-2,-1,0,1]:
      for i in range(deg+1):
        for j in range(deg+1-i):
          basis.append((a,b,c,i,j))
def val(t,x):
    a,b,c,i,j=t; m1,m2,m3=x
    return s**(a*m1+b*m2+c*m3)*(m2**i)*((m3-m2)**j)
rows=[]; 
for x in states:
    if x[0]<=1: continue
    ks=kids(x)
    if any(max(k[1])>M for k in ks): continue
    rows.append([sum(w*val(t,k) for w,k in ks)-val(t,x) for t in basis])
Aeq=np.array(rows); r=np.maximum(np.abs(Aeq).max(1),1e-300); Aeq/=r[:,None]
Aub=-np.array([[val(t,x) for t in basis] for x in states]); bub=-np.ones(len(states))
ru=np.maximum(np.abs(Aub).max(1),1e-300); Aub/=ru[:,None]; bub/=ru
nb=len(basis)
from scipy.sparse import csr_matrix, hstack as sh, identity
# minimize sum |c|: c = u - v
Aub2=np.hstack([Aub,-Aub]); Aeq2=np.hstack([Aeq,-Aeq])
res=linprog(np.ones(2*nb),A_ub=Aub2,b_ub=bub,A_eq=Aeq2,b_eq=np.zeros(len(rows)),bounds=[(0,100)]*(2*nb),method='highs')
if res.status==0: res.x=res.x[:nb]-res.x[nb:]
print('s=%g M=%d deg=%d basis %d eq %d: status %d %s'%(s,M,deg,len(basis),len(rows),res.status,res.message[:60]))
if res.status==0:
    print([ (t,round(x,5)) for t,x in zip(basis,res.x) if abs(x)>1e-7][:30])
