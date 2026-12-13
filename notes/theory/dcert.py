# Search for a type-indexed linear certificate for the D-process 3-switch lemma.
import sys, itertools
from dineq import chl, upd, pareto
Nmax=int(sys.argv[1])
def typ(st):
    x,y,z=st; G=(x-y)//2; h=y-z
    return (min(G,2), min(h,4), min(y,2), min(z,1))
# linear forms L_k(cap,y): k=0: ?, 1: y, 2: 2cap - y, 3: 2cap + y ; also k=0: S >= 2cap - 3y? (test)
def L(k,st):
    x,y,z=st; cap=(x+y)//2
    return [2*cap-3*y, y, 2*cap-y, 2*cap+y][k]
front={(0,0,0):[(0,0,0,0)]}
worst={}
for N in range(1,Nmax+1):
    nf={}
    for st,Bs in front.items():
        for c,l in chl(st):
            for B in Bs: nf.setdefault(c,[]).append(upd(B,l))
    front={st:pareto(Bs) for st,Bs in nf.items()}
    for st,Bs in front.items():
        T=typ(st)
        for B in Bs:
            for k in range(4):
                d=L(k,st)-B[k]
                key=(T,k)
                if d>worst.get(key,-10**9): worst[key]=d
types=sorted(set(t for t,k in worst))
for T in types:
    print(T,[worst.get((T,k)) for k in range(4)])
