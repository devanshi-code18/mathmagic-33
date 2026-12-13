import sys
from dineq import chl, upd, pareto
Nmax=int(sys.argv[1])
front={(0,0,0):[(0,0,0,0)]}
worst={'L1':-99,'D2':-99,'D3':-99,'hmax':0,'final':-99}
for N in range(1,Nmax+1):
    nf={}
    for st,Bs in front.items():
        for c,l in chl(st):
            for B in Bs: nf.setdefault(c,[]).append(upd(B,l))
    front={st:pareto(Bs) for st,Bs in nf.items()}
    for (x,y,z),Bs in front.items():
        cap=(x+y)//2; h=y-z
        worst['hmax']=max(worst['hmax'],h)
        for B in Bs:
            worst['L1']=max(worst['L1'], y-max(B[0],B[1]))
            worst['D2']=max(worst['D2'], (2*cap-y-2)-B[2])
            worst['D3']=max(worst['D3'], (2*cap+y-h-6)-B[3])
            worst['final']=max(worst['final'], 3*y-8-B[3])
print('N<=',Nmax,'max violations (<=0 means holds):',worst)
