import sys
from dineq import chl, upd, pareto
Nmax=int(sys.argv[1]); s=int(sys.argv[2])
front={(0,0,0):[tuple([0]*(s+1))]}
for N in range(1,Nmax+1):
    nf={}
    for st,Bs in front.items():
        for c,l in chl(st):
            for B in Bs: nf.setdefault(c,[]).append(upd(B,l))
    front={st:pareto(Bs) for st,Bs in nf.items()}
    if N%6==0:
        # cap = (x+y)/2
        w=max((st[0]+st[1])+st[1]-max(B) for st,Bs in front.items() for B in Bs)
        w3=max(3*st[1]-max(B) for st,Bs in front.items() for B in Bs)
        print('s',s,'N',N,'max(2cap+y-Phi)',w,'max(3y-Phi)',w3,flush=True)
