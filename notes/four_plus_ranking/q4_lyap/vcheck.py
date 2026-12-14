import json, sys, numpy as np, itertools, collections
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack as sh, vstack as sv, identity
from lyap_lp import load
vfile, wsol, chain, p, d0, d1 = sys.argv[1], sys.argv[2], sys.argv[3], float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
s=(p/(1-p))**0.25
dep, sc, ch, w = load(chain)
prs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; S=[]
for perm in itertools.permutations(range(4)):
    pos=[0]*4
    for k,x in enumerate(perm): pos[x]=k
    S.append(sc@np.array([1 if pos[i]<pos[j] else -1 for i,j in prs]))
S=np.sort(np.stack(S,1),1)[:,::-1]; gg=(S[:,:1]-S)/2.0; S1=S[:,0].astype(float)
def ph(t, wtype):
    ex, ind = t; e = -S1.copy() if wtype else np.zeros(len(S1))
    for k,a in ex.items(): e = e + a*gg[:,int(k)]
    v=np.power(s,np.clip(e,-300,300))
    for (i,j) in ind: v=v*(gg[:,i]==gg[:,j])
    return v
ws=json.load(open(wsol)); W=sum(c*ph(t,True) for t,c in zip(ws['fam'],ws['c']) if c>0)
fam=json.load(open(vfile))['fam']
Pm=np.stack([ph(t,False) for t in fam],1)
win=np.nonzero((dep>=d0)&(dep<d1))[0]; nw=len(win)
KP=w[win,0:1]*Pm[ch[win,0]]+w[win,1:2]*Pm[ch[win,1]]
A1=np.hstack([KP-Pm[win], -W[win][:,None]]); A2=np.hstack([-Pm[win], np.zeros((nw,1))])
r1=np.maximum(np.abs(A1).max(1),1e-300); r2=np.maximum(np.abs(A2).max(1),1e-300); A1/=r1[:,None]; A2/=r2[:,None]
nt=len(fam)+1
A=sv([sh([csr_matrix(A1),-identity(nw)]), sh([csr_matrix(A2),csr_matrix((nw,nw))])]).tocsr()
b=np.concatenate([np.zeros(nw), -np.ones(nw)/r2])
res=linprog(np.concatenate([np.zeros(nt),np.ones(nw)]),A_ub=A,b_ub=b,bounds=[(-1e6,1e6)]*(nt-1)+[(0,1e9)]+[(0,None)]*nw,method='highs')
sl=res.x[nt:]; lam=res.x[nt-1]
print('slack %.4g on %d states; lambda(W coeff) %.4g'%(sl.sum(),(sl>1e-12).sum(),lam))
T=collections.Counter()
for j in np.nonzero(sl>1e-12)[0]:
    i=win[j]; T[tuple(int(gg[i,k]) for k in range(1,6))]+=1
print('slack states by (g2..g6):', T.most_common(10))
for j in np.argsort(-sl)[:8]:
    i=win[j]; print('  %.3g dep %d scores %s g %s'%(sl[j],dep[i],sc[i],[int(gg[i,k]) for k in range(1,8)]))
