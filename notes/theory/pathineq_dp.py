# Worst case of 3Q_N - Phi3_N over all paths of the 3-pile process, via forward DP with Pareto pruning.
# B = (b0,b1,b2,b3): b_k = max alternating sum with exactly<=k switches whose current segment sign is (+,-,+,-)[k].
import sys
from pathineq import children
NEG=-10**9
def upd(B,x):
    b0,b1,b2,b3=B
    n0=b0+x
    n1=max(b0,b1)-x
    n2=max(b1,b2)+x
    n3=max(b2,b3)-x
    return (n0,n1,n2,n3)
def pareto(vecs):
    vecs=sorted(set(vecs))
    out=[]
    for v in vecs:
        dominated=False
        for u in out:
            if all(ui<=vi for ui,vi in zip(u,v)): dominated=True; break
        if not dominated:
            out=[u for u in out if not all(vi<=ui for ui,vi in zip(u,v))]+[v]
    return out
Nmax=int(sys.argv[1]); lab=int(sys.argv[2]) if len(sys.argv)>2 else 0
front={(0,0,0):[(0,NEG,NEG,NEG)]}
for N in range(1,Nmax+1):
    nf={}
    for st,Bs in front.items():
        for ch,l,typ in children(st):
            x=l if (typ!='T' or lab==0) else -l
            for B in Bs:
                nf.setdefault(ch,[]).append(upd(B,x))
    front={st:pareto(Bs) for st,Bs in nf.items()}
    worst=max(3*(C+R-a)-max(B) for (a,C,R),Bs in front.items() for B in Bs)
    if N%4==0 or N==Nmax: print(N,'states',len(front),'vecs',sum(len(v) for v in front.values()),'max(3Q-Phi3)',worst,flush=True)
