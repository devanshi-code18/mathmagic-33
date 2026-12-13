import sys
from dineq import chl
from pathineq_dp2 import pareto
# track (B0,B1) with empty segments allowed; worst y - B1 and also 2y - B1, y - B0 etc.
Nmax=int(sys.argv[1])
def upd(B,x): return (B[0]+x, max(B[0],B[1])-x)
front={(0,0,0):[(0,0)]}
for N in range(1,Nmax+1):
    nf={}
    for st,Bs in front.items():
        for c,l in chl(st):
            for B in Bs: nf.setdefault(c,[]).append(upd(B,l))
    front={st:pareto(Bs) for st,Bs in nf.items()}
    if N%6==0:
        w1=max(m[1]-max(B) for m,Bs in front.items() for B in Bs)
        w2=max(2*m[1]-max(B) for m,Bs in front.items() for B in Bs)
        w3=max(3*m[1]-max(B) for m,Bs in front.items() for B in Bs)
        print(N,'max(y-B1)',w1,'max(2y-B1)',w2,'max(3y-B1)',w3,flush=True)
