# Space-time ansatz LP: V(x,t) = P + t Q + theta^t S. Constraints on states with depth in [d0,d1):
# C1: KtQ - Q <= 0 ; C2: KtP - P - KtQ <= 0 ; C3: Kt(P+S) - theta(P+S) - (1-theta)P - KtQ <= 0 ; C4: -(P+S) <= -1
# minimize total slack. Basis: s^{a m1 + b m2 + c m3 + e Y} * indicator.
import sys, os, itertools, numpy as np
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','q4_lyap'))
from lyap_lp import load
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack as sh, vstack as sv, identity
fn, p, d0, d1 = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
s=(p/(1-p))**0.25; th=2*s/(s*s+1)
dep, sc, ch, w = load(fn)
win=np.nonzero((dep>=d0)&(dep<d1))[0]; nw=len(win)
need=np.unique(np.concatenate([win,ch[win,0],ch[win,1]])); pos=-np.ones(len(dep),np.int64); pos[need]=np.arange(len(need))
X=sc[need].astype(float); m=np.sort(X[:,[0,3,5]],1); Y=X[:,[1,4,2]].sum(1)
ind={'1':np.ones(len(need)),'z':(m[:,0]==0)*1.,'t':((m[:,0]==m[:,1])&(m[:,0]>0))*1.,'tt':((m[:,0]==m[:,2])&(m[:,0]>0))*1.}
T=[(a,b,c,e,k) for a in (0,1,2,3) for b in (-3,-2,-1,0) for c in (-3,-2,-1,0) for e in (-1,0) for k in ind]
cols=[np.power(s,np.clip(a*m[:,0]+b*m[:,1]+c*m[:,2]+e*Y,-250,250))*ind[k] for (a,b,c,e,k) in T]
B=np.stack(cols,1); nb=B.shape[1]
Bw=B[pos[win]]; KB=w[win,0:1]*B[pos[ch[win,0]]]+w[win,1:2]*B[pos[ch[win,1]]]
Z=np.zeros_like(Bw)
# variable blocks [P, Q, S]
C1=np.hstack([Z, KB-Bw, Z]); C2=np.hstack([KB-Bw, -KB, Z]); C3=np.hstack([KB-th*Bw-(1-th)*Bw, -KB, KB-th*Bw]); C4=np.hstack([-Bw, Z, -Bw])
rows=[C1,C2,C3,C4]; rhs=[np.zeros(nw)]*3+[-np.ones(nw)]
A=[];b=[]
for R,r in zip(rows,rhs):
    sc_=np.maximum(np.abs(R).max(1),1e-300); A.append(csr_matrix(R/sc_[:,None])); b.append(r/sc_)
A=sv(A).tocsr(); b=np.concatenate(b); nr=A.shape[0]
A2=sh([A,-identity(nr)]).tocsr()
cost=np.concatenate([np.zeros(3*nb),np.ones(nr)])
res=linprog(cost,A_ub=A2,b_ub=b,bounds=[(-1e4,1e4)]*(3*nb)+[(0,None)]*nr,method='highs')
sl=res.x[3*nb:] if res.status==0 else None
print('s=%.4g theta=%.4g window [%d,%d) states %d basis %d: status %d'%(s,th,d0,d1,nw,nb,res.status))
if sl is not None:
    for i,nm in enumerate(['C1','C2','C3','C4']):
        part=sl[i*nw:(i+1)*nw]; print('  %s slack %.3g on %d states'%(nm,part.sum(),(part>1e-9).sum()))
