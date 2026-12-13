import sys, itertools
from dineq import chl, upd, pareto
s=3; Nmax=int(sys.argv[1])
front={(0,0,0):[(0,0,0,0)]}
rows=[]
for N in range(1,Nmax+1):
    nf={}
    for st,Bs in front.items():
        for c,l in chl(st):
            for B in Bs: nf.setdefault(c,[]).append(upd(B,l))
    front={st:pareto(Bs) for st,Bs in nf.items()}
    for st,Bs in front.items():
        for B in Bs: rows.append((st,B))
print('rows',len(rows))
best={}
for k in range(4):
    cands=[]
    for a,b,c in itertools.product(range(-1,4),range(-1,4),range(-1,4)):
        m=min(B[k]-(a*x+b*y+c*z) for (x,y,z),B in rows)
        cands.append((m,a,b,c))
    # report forms with max total weight a+b+c among those with deficit >= -6
    good=[t for t in cands if t[0]>=-6]
    good.sort(key=lambda t:(-(t[1]+t[2]+t[3]),-t[0]))
    print('k',k,'best forms (deficit,a,b,c):',good[:8])
