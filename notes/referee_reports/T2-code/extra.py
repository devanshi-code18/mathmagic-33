import sys
from fractions import Fraction
from w3ref import FixedX, step
from checks import canon_states
# Thm 8(b) larger range: r=0 and r=1 optimal sets constant for x>=2
xs=[(2,1),(20001,10000),(5,2),(4,1),(100,1),(10**6,1)]
for r,Mmax in ((0,70),(1,69)):
    ds=canon_states(Mmax); base=None; diff=0
    for U,V in xs:
        fx=FixedX(U,V); s={d:fx.opt_set(d,r) for d in ds}
        if base is None: base=s
        else: diff+=sum(1 for d in ds if s[d]!=base[d])
    print(f'thm8 r={r}: {len(ds)} canonical states M<={Mmax}; differences across x>=2: {diff}',flush=True)
# reduction at other p
from functools import lru_cache
for (U,V) in [(3,2),(3,1),(9,1),(11,10)]:
    x=Fraction(U,V); p=Fraction(U,U+V); q=1-p
    def sig(k): return x**k/(1+x**k)
    @lru_cache(None)
    def Vd(d,r):
        if r==0:
            pi=[sig(v) for v in d]
            return max(pi[0]*pi[1],(1-pi[0])*pi[2],(1-pi[1])*(1-pi[2]))
        return max((p*sig(d[t])+q*(1-sig(d[t])))*Vd(step(d,t,1),r-1)+(1-(p*sig(d[t])+q*(1-sig(d[t]))))*Vd(step(d,t,-1),r-1) for t in range(3))
    fx=FixedX(U,V)
    ok=all(Fraction(4,3)*Vd((0,0,0),N)==fx.PW(N) for N in range(11))
    print(f'reduction x={U}/{V}: (4/3)*duel == P_W for N<=10: {ok}',flush=True)
