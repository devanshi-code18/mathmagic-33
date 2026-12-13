"""K=3 ranking as noisy search on a hexagon. Vertices v0..v5 = ABC,BAC,BCA,CBA,CAB,ACB.
The three questions (pairs) split the cycle into two arcs of 3. Policy 'sep': ask a question separating an MLE vertex
from a second-best vertex. Forward-propagate exact leaf counts by u* = min lies. Returns c[N][j] = #leaves with u*=j."""
import sys
from collections import defaultdict
ARCS=[(4,5,0),(0,1,2),(5,0,1)]  # AB: A>B side ; BC: B>C side ; AC: A>C side
SYM=[]
for r in range(6):
    SYM.append([ (i+r)%6 for i in range(6)])
    SYM.append([ (r-i)%6 for i in range(6)])
def canon(D):
    return min(tuple(D[s[i]] for i in range(6)) for s in SYM)
def choose(D):
    m=min(D); Z=[i for i in range(6) if D[i]==m]
    if len(Z)>1:
        for H in ARCS:
            if any(z in H for z in Z) and any(z not in H for z in Z): return H
    z=Z[0]
    m2=min(D[i] for i in range(6) if i!=z)
    W=[i for i in range(6) if i!=z and D[i]==m2]
    for H in ARCS:
        if (z in H) != (W[0] in H): return H
    raise Exception
def children(D):
    H=choose(D)
    out=[]
    for side in (True,False):
        E=[D[i]+ (1 if ((i in H)!=side) else 0) for i in range(6)]
        m=min(E); out.append((tuple(x-m for x in E),m))
    return out
def run(Nmax, policy_choose=None):
    dist={ (0,0,0,0,0,0): {0:1} }
    res=[]
    for N in range(Nmax+1):
        tot=defaultdict(int)
        for D,cs in dist.items():
            for u,c in cs.items(): tot[u]+=c
        res.append(dict(tot))
        if N==Nmax: break
        nd=defaultdict(lambda: defaultdict(int))
        for D,cs in dist.items():
            for E,inc in children(D):
                cE=canon(E)
                for u,c in cs.items(): nd[cE][u+inc]+=c
        dist=nd
    return res, len(dist)
if __name__=='__main__':
    Nmax=int(sys.argv[1])
    res,ns=run(Nmax)
    for N,t in enumerate(res):
        print(N, ' '.join(f"j{j}:{t[j]}" for j in sorted(t)))
    print('profiles',ns)
