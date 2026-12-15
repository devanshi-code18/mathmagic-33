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
# positional features around the min pair (leftmost argmin of a01,a12,a23)
adj=X[:,[0,3,5]]; kpos=np.argmin(adj,1)   # argmin returns first (leftmost) minimum
b02=X[:,1]; b13=X[:,4]
incmin=np.where(kpos==0,b02,np.where(kpos==2,b13,np.minimum(b02,b13)))
ind['zi0']=((m[:,0]==0)&(incmin==0))*1.; ind['mid']=(kpos==1)*1.
a01=X[:,0]; a12=X[:,3]; a23=X[:,5]
outp=np.where(kpos==1,np.minimum(a01,a23),a12)
T=[(a,b,c,e,f,g,k) for a in (0,1,2,3) for b in (-3,-2,-1,0) for c in (-2,-1,0) for e in (-1,0) for f in (-1,0) for g in (-1,0) for k in ind]
cols=[np.power(s,np.clip(a*m[:,0]+b*m[:,1]+c*m[:,2]+e*Y+f*incmin+g*outp,-250,250))*ind[k] for (a,b,c,e,f,g,k) in T]
B=np.stack(cols,1); csc=np.maximum(np.abs(B).max(0),1e-300); B=B/csc; nb=B.shape[1]
import json
from fractions import Fraction
prs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; Sv=[]
for perm in itertools.permutations(range(4)):
    pp=[0]*4
    for k,x in enumerate(perm): pp[x]=k
    Sv.append(sc[need]@np.array([1 if pp[i]<pp[j] else -1 for i,j in prs]))
Sv=np.sort(np.stack(Sv,1),1)[:,::-1]; gg=(Sv[:,:1]-Sv)//2; S1=Sv[:,0].astype(float)
WJ=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','q4_lyap','W_s3_exact.json')))
W4=np.zeros(len(need))
for t,c in zip(WJ['fam'],WJ['c']):
    c=float(Fraction(c))
    if c==0: continue
    ex,ii=t; e=-S1.copy()
    for k,a in ex.items(): e=e+a*gg[:,int(k)]
    v=np.power(s,np.clip(e,-250,250))
    for (i,j) in ii: v=v*(gg[:,i]==gg[:,j])
    W4+=c*v
Bw=B[pos[win]]; KB=w[win,0:1]*B[pos[ch[win,0]]]+w[win,1:2]*B[pos[ch[win,1]]]
Ww=W4[pos[win]][:,None]; KW=(w[win,0]*W4[pos[ch[win,0]]]+w[win,1]*W4[pos[ch[win,1]]])[:,None]
Z=np.zeros_like(Bw)
# variable blocks [P, Q, S]
z1=np.zeros((nw,1))
C2=np.hstack([KB-Bw, -KW, Z]); C3=np.hstack([KB-th*Bw-(1-th)*Bw, -KW, KB-th*Bw]); C4=np.hstack([-Bw, z1, -Bw])
rows=[C2,C3,C4]; rhs=[np.zeros(nw)]*2+[-np.ones(nw)]
A=[];b=[]
for R,r in zip(rows,rhs):
    sc_=np.maximum(np.abs(R).max(1),1e-300); A.append(csr_matrix(R/sc_[:,None])); b.append(r/sc_)
A=sv(A).tocsr(); b=np.concatenate(b)
Ad=np.hstack([A.toarray(),b[:,None]]); key=np.round(Ad,10)
_,uidx,inv=np.unique(key,axis=0,return_index=True,return_inverse=True); inv=inv.ravel()
print('  rows %d -> unique %d'%(Ad.shape[0],len(uidx)))
A=csr_matrix(Ad[uidx,:-1]); b=Ad[uidx,-1]; nr=A.shape[0]
A2=sh([A,-identity(nr)]).tocsr()
cost=np.concatenate([np.zeros(2*nb+1),np.ones(nr)])
res=linprog(cost,A_ub=A2,b_ub=b,options={'presolve':True,'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9},bounds=[(-1e4,1e4)]*nb+[(0,float(__import__('os').environ.get('LAMMAX','1e3')))]+[(-1e4,1e4)]*nb+[(0,None)]*nr,method='highs')
sl=res.x[2*nb+1:][inv] if res.status==0 else None
print('s=%.4g theta=%.4g window [%d,%d) states %d basis %d: status %d'%(s,th,d0,d1,nw,nb,res.status))
if sl is not None:
    print('  lambda %.4g'%res.x[nb])
    for i,nm in enumerate(['C2','C3','C4']):
        part=sl[i*nw:(i+1)*nw]; print('  %s slack %.3g on %d states'%(nm,part.sum(),(part>1e-9).sum()))

if sl is not None:
    import collections
    mw=m[pos[win]]; Xw=X[pos[win]]
    for i,nm in enumerate(['C2','C3','C4']):
        part=sl[i*nw:(i+1)*nw]; idx=np.argsort(-part)[:8]
        print('  top %s slack states (scores 01,02,03,12,13,23 | sorted adj | Y):'%nm)
        for j in idx:
            if part[j]>1e-9: print('    %.3g dep %d %s | %s | Y=%d'%(part[j],dep[win[j]],sc[win[j]].tolist(),mw[j].astype(int).tolist(),int(Y[pos[win[j]]])))
        cl=collections.Counter()
        for j in np.nonzero(part>1e-9)[0]:
            cl[('zero' if mw[j,0]==0 else 'triple' if mw[j,0]==mw[j,2] else 'tie' if mw[j,0]==mw[j,1] else 'bulk')]+=1
        print('   classes',dict(cl))
