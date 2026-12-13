import sys
from pathineq import children
from pathineq_dp2 import upd, pareto
NEG=-10**9
s=int(sys.argv[1]); Nmax=int(sys.argv[2])
front={(0,0,0):[tuple([0]*(s+1))]}   # empty segments allowed: all B_k start at 0
allrows=[]
for N in range(1,Nmax+1):
    nf={}
    for st,Bs in front.items():
        for ch,l,typ in children(st):
            for B in Bs: nf.setdefault(ch,[]).append(upd(B,l))
    front={st:pareto(Bs) for st,Bs in nf.items()}
    for (a,C,R),Bs in front.items():
        for B in Bs: allrows.append((N,a,C,R,B))
# For each k, report min over rows of B_k - f for candidate f
import itertools
cands={'3Q':lambda a,C,R:3*(C+R-a),'3C+3R-a':lambda a,C,R:3*(C+R)-a,'3max+min':lambda a,C,R:3*max(C,R)+min(C,R),
       '2C+3R-?':lambda a,C,R:2*C+3*R, '3C+R':lambda a,C,R:3*C+R,'C+3R':lambda a,C,R:C+3*R,'3C-a':lambda a,C,R:3*C-a,
       '3C+3R-3a':lambda a,C,R:3*(C+R-a)}
for k in range(s+1):
    out=[]
    for name,f in cands.items():
        out.append('%s:%d'%(name,min(B[k]-f(a,C,R) for N,a,C,R,B in allrows)))
    print('k',k,' '.join(out))
print('final check max_k B_k - 3Q min:',min(max(B)-3*(C+R-a) for N,a,C,R,B in allrows))
