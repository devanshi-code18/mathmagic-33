import sys; sys.path.insert(0,'.')
from hexpol import run
from fractions import Fraction
from math import comb
def bm(s):
    # Berlekamp-Massey over Q; returns connection polynomial C (C[0]=1) s.t. sum C[i] s[n-i]=0
    C=[Fraction(1)]; B=[Fraction(1)]; L=0; m=1; b=Fraction(1)
    for n in range(len(s)):
        d=s[n]+sum(C[i]*s[n-i] for i in range(1,L+1))
        if d==0: m+=1; continue
        T=C[:]; coef=d/b
        C=C+[Fraction(0)]*(len(B)+m-len(C))
        for i in range(len(B)): C[i+m]-=coef*B[i]
        if 2*L<=n: L=n+1-L; B=T; b=d; m=1
        else: m+=1
    return C[:L+1],L
Nmax=int(sys.argv[1])
res,_=run(Nmax)
for xn,xd in [(1,2),(1,3),(2,3)]:
    seq=[]
    for N,t in enumerate(res):
        # E_N(x)*xd^N
        E=sum((6*comb(N,j)-t.get(j,0))*xn**j*xd**(N-j) for j in range(N+1))
        seq.append(Fraction(E))
    C,L=bm(seq)
    print('x=',xn,'/',xd,'order',L,'of',len(seq))
    if L<40: print([str(c) for c in C])
