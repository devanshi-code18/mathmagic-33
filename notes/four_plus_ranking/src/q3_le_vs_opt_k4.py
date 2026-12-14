import itertools, numpy as np, sys
from fractions import Fraction
from lp import make_chain
K=4; p=2/3; q=1/3; rho=p/q
pairs,Svals,step=make_chain(K)
P=list(itertools.permutations(range(K)))
sgn=np.array([[1 if {v:k for k,v in enumerate(sg)}[i]<{v:k for k,v in enumerate(sg)}[j] else -1 for (i,j) in pairs] for sg in P])
opt={}
for line in open('/var/twsvcscm/q4/mathmagic-33/computation/ranking_dp/results/R_K4.tsv'):
    if line.startswith('K'): continue
    f=line.split('\t'); n=int(f[1]); pr=Fraction(f[3]); opt[n]=1-pr
root=tuple([0]*len(pairs)); dist={root:1.0}
S1c={}
def S1(x): return sum(x)
out=[]
for n in range(1,78):
    nd={}
    for x,w in dist.items():
        s1=S1(x)
        for c in step(x):
            wt=p if S1(c)==s1+1 else q
            nd[c]=nd.get(c,0.0)+w*wt
    dist=nd
    if n in set(range(1,13))|{77}:
        err=0.0
        for x,w in dist.items():
            S=sgn@np.array(x); s1=S.max()
            e=np.exp(0.5*np.log(rho)*(S-s1)); e=e.sum()-1.0  # all S<=s1, the max term is exactly 1 (pi itself); others summed
            # avoid subtraction: recompute as sum of terms excluding one max index
            idx=int(np.argmax(S)); e=float(np.sum(np.delete(np.exp(0.5*np.log(rho)*(S-s1)),idx)))
            err+=w*e
        err/=24
        o=float(opt[n])
        out.append((n,err,o,err/o,len(dist)))
        print(n, err, o, err/o, len(dist), flush=True)
