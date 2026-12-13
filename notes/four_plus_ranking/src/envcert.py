# envcert.py file N b1 b2 ... : certify exactly that the root candidate set's upper envelope on (1,inf) is given by
# pieces split at the rational breakpoints b1 < b2 < ...: on each interval the piece maximal at an interior point is
# >= every candidate (difference polynomial, after a Moebius map of the interval onto (0,inf), has nonnegative
# coefficients; intervals are bisected when the sufficient test is inconclusive). Since every strategy's polynomial
# is <= the envelope of the candidate set (candidates removed only when dominated), this fixes P*(p) exactly.
import sys
from fractions import Fraction as Fr
from math import comb
f=sys.argv[1]; N=int(sys.argv[2]); bps=[Fr(x) for x in sys.argv[3:]]
for line in open(f):
    t=line.split('|'); h=t[0].split()
    if int(h[3])==N: polys=[list(map(int,x.split())) for x in t[1:] if x.strip()]
def G(F,w):
    v=Fr(0)
    for c in reversed(F): v=v*w+c
    return v
def polymul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def nonneg_on(h, a, b):
    """sufficient test h >= 0 on [a,b] (b=None: [a,inf)); a,b rational"""
    n=len(h)-1
    if b is None:  # w = a + s
        an,ad=a.numerator,a.denominator
        # h(a+s) * ad^n = sum h_i (an + ad s)^i ad^(n-i)
        acc=[0]*(n+1)
        for i,c in enumerate(h):
            if not c: continue
            p=[1]
            for _ in range(i): p=polymul(p,[an,ad])
            p=[x*ad**(n-i) for x in p]
            for k,x in enumerate(p): acc[k]+=c*x
        return all(x>=0 for x in acc)
    # w = (a + b s)/(1+s): h * (1+s)^n * den^n
    L=a.denominator*b.denominator; A=a*L; B=b*L  # integers
    A=int(A); B=int(B)
    acc=[0]*(n+1)
    for i,c in enumerate(h):
        if not c: continue
        p=[1]
        for _ in range(i): p=polymul(p,[A,B])
        for _ in range(n-i): p=polymul(p,[L,L])
        for k,x in enumerate(p): acc[k]+=c*x
    return all(x>=0 for x in acc)
def cert(F, a, b, depth=0):
    bad=[]
    for g in polys:
        h=[x-y for x,y in zip(F,g)]
        if not any(h): continue
        if not nonneg_on(h,a,b): bad.append(g)
    return bad
ivs=[(Fr(1),bps[0])]+[(bps[i],bps[i+1]) for i in range(len(bps)-1)]+[(bps[-1],None)]
ok=True
for a,b in ivs:
    mid=(a+b)/2 if b is not None else a+1
    vals=[G(F,mid) for F in polys]; m=max(vals); F=polys[vals.index(m)]
    todo=[(a,b)]; fails=0
    while todo:
        x,y=todo.pop()
        bad=[]
        for g in polys:
            h=[u-v for u,v in zip(F,g)]
            if any(h) and not nonneg_on(h,x,y): bad.append(g)
        if bad:
            if y is not None and y-x < Fr(1,10**6): fails+=1; ok=False; break
            if y is None: todo+= [(x, x+16), (x+16, None)] if x < 10**6 else []; 
            else: todo+=[(x,(x+y)/2),((x+y)/2,y)]
            if y is None and x >= 10**6: fails+=1; ok=False
    lo=next(i for i,c in enumerate(F) if c)
    print('interval', a, b if b is not None else 'inf', 'piece F[%d..] =' % lo, F[lo:], 'certified' if not fails else 'FAILED')
print('ALL CERTIFIED' if ok else 'NOT CERTIFIED')
