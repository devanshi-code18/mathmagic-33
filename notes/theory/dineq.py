import sys
from dproc import srt
NEG=-10**9
def chl(m):
    x,y,z=m
    if x>y: return [(srt((x+1,y-1,z-1)),+1),(srt((x-1,y+1,z+1)),-1)]
    return [(srt((x+1,x-1,z-1)),+1),(srt((x+1,x-1,z+1)),-1)]
def upd(B,x):
    n=[B[0]+x]
    for k in range(1,len(B)):
        sg=1 if k%2==0 else -1
        n.append(max(B[k-1],B[k])+sg*x)
    return tuple(n)
def pareto(vecs):
    vecs=sorted(set(vecs),key=lambda v:sum(v)); out=[]
    for v in vecs:
        if any(all(ui<=vi for ui,vi in zip(u,v)) for u in out): continue
        out.append(v)
    return out
if __name__=='__main__':
    Nmax=int(sys.argv[1]); s=int(sys.argv[2])
    front={(0,0,0):[tuple([0]+[NEG]*s)]}
    for N in range(1,Nmax+1):
        nf={}
        for st,Bs in front.items():
            for c,l in chl(st):
                for B in Bs: nf.setdefault(c,[]).append(upd(B,l))
        front={st:pareto(Bs) for st,Bs in nf.items()}
        if N%6==0 or N==Nmax:
            worst=max(3*m[1]-max(B) for m,Bs in front.items() for B in Bs)
            print('s',s,'N',N,'max(3*m2-Phi)',worst,flush=True)
