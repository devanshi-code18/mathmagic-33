import sys; sys.path.insert(0,'.')
from hexpol import run
from math import comb
from fractions import Fraction
Nmax=int(sys.argv[1])
res,_=run(Nmax)
def E(N,j):
    if N<0 or j<0 or j>N: return 0
    return 6*comb(N,j)-res[N].get(j,0)
def binbasis(vals, j0):
    # vals at j=j0,j0+1,...; express as sum a_k C(j-j0,k) via forward differences
    out=[]; cur=vals[:]
    while cur:
        out.append(cur[0]); cur=[b-a for a,b in zip(cur,cur[1:])]
        if all(x==0 for x in cur): break
    return out
for t in range(0,9):
    js=[j for j in range(0,40) if 0<=3*j+2-t<=Nmax and 3*j+2-t>=0]
    vals=[E(3*j+2-t,j) for j in js]
    # find start where polynomial of degree t+1 holds
    for s in range(len(js)):
        bb=binbasis(vals[s:],js[s])
        if len(bb)<=t+2 and len(vals[s:])>t+5:
            # convert to monomial-ish: express in basis C(j,k) from j=0 by re-expanding: compute values at j=0.. from poly
            # extrapolate polynomial values down to j=0
            def P(j):
                return sum(c*comb(j-js[s],k) if j>=js[s] else c*Fraction(1)*__import__('math').prod([(j-js[s]-i) for i in range(k)])/__import__('math').factorial(k) for k,c in enumerate(bb))
            v0=[P(j) for j in range(0,t+3)]
            print('t',t,'valid from j=',js[s],'N=',3*js[s]+2-t,' C(j,k)-basis:',binbasis(v0,0), ' actual small:',[ (j,E(3*j+2-t,j)) for j in js[:s]])
            break
