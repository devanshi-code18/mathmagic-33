import sys
from fractions import Fraction
sys.argv=['x','2']
exec(open('wthresh.py').read().split("N=int(sys.argv[1])")[0])
import mpmath
mpmath.mp.dps=40
def refine(d,r,a,b,it=110):
    sa=optset(d,r,a)[0]
    for _ in range(it):
        m=(a+b)/2
        if optset(d,r,m)[0]==sa: a=m
        else: b=m
    return a
cases=[((1,1,0),5,0.68,0.70),((1,1,0),7,0.66,0.67),((1,1,0),9,0.655,0.663),((1,-1,0),5,0.63,0.64),((1,-1,0),7,0.58,0.59),((1,-1,0),9,0.57,0.575),((1,0,0),6,0.68,0.70),((1,0,0),8,0.66,0.67)]
for d,r,lo,hi in cases:
    p=refine(d,r,Fraction(lo),Fraction(hi))
    x=mpmath.mpf(p.numerator)/p.denominator; rho=x/(1-x)
    poly=mpmath.findpoly(rho,6,maxcoeff=2000)
    print(d,r,'p=',mpmath.nstr(x,15),'p/q=',mpmath.nstr(rho,15),'minpoly(p/q) coeffs',poly)
