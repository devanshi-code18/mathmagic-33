import sys
from solve import solve
from fractions import Fraction
K=3; Nmax=int(sys.argv[1]); mode=sys.argv[2]; a=int(sys.argv[3]); b=int(sys.argv[4])
res=solve(K,Nmax,mode,a,b,verbose=False)
for N,f in enumerate(res):
    T=f*6*(a+b)**N
    assert T.denominator==1
    print(N,T.numerator, f, float(1-f))
