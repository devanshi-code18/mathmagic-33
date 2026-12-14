import numpy as np, sys, collections, json, os, itertools
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack as sh, vstack as sv, identity
from lyap_lp import load
fn=sys.argv[1]; p=float(sys.argv[2]); d0=int(sys.argv[3]); d1=int(sys.argv[4]); wsol=sys.argv[5]
s=(p/(1-p))**0.25
dep, sc, ch, w = load(fn); scf=sc.astype(float)
win=np.nonzero((dep>=d0)&(dep<d1))[0]; nw=len(win)
need=np.unique(np.concatenate([win, ch[win,0], ch[win,1]])); pos=-np.ones(len(dep),np.int64); pos[need]=np.arange(len(need))
X=scf[need]; m=np.sort(X[:,[0,3,5]],1); y=np.sort(X[:,[1,4]],1); b03=X[:,2]; S1=X.sum(1)
# W from sorted-g solution
prs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; Sv=[]
for perm in itertools.permutations(range(4)):
    pp=[0]*4
    for k,x in enumerate(perm): pp[x]=k
    Sv.append(sc[need]@np.array([1 if pp[i]<pp[j] else -1 for i,j in prs]))
Sv=np.sort(np.stack(Sv,1),1)[:,::-1]; gg=(Sv[:,:1]-Sv)/2.0
ws=json.load(open(wsol)); from fractions import Fraction
Wv=np.zeros(len(need))
for t,c in zip(ws['fam'],ws['c']):
    c=float(Fraction(c)) if isinstance(c,str) else c
    if c<=0: continue
    ex,ind=t; e=-S1.copy()
    for k,a in ex.items(): e=e+a*gg[:,int(k)]
    v=np.power(s,np.clip(e,-300,300))
    for (i,j) in ind: v=v*(gg[:,i]==gg[:,j])
    Wv+=c*v
ind={'1':np.ones(len(need)),'t12':(m[:,0]==m[:,1])*1.,'t23':(m[:,1]==m[:,2])*1.,'z1':(m[:,0]==0)*1.}
IND=os.environ.get('IND','1,t12,t23,z1').split(',')
T=[]
for al in [1,3]:
  for bb in [-3,-2,-1,0]:
    for c in [-2,-1,0]:
      for d in [-1,0]:
        for e in [-1,0]:
          for f in [-1,0]:
            for k in IND: T.append((al,bb,c,d,e,f,k))
cols=[]
for (al,bb,c,d,e,f,k) in T:
    ex=al*m[:,0]+bb*(m[:,1]-m[:,0])+c*(m[:,2]-m[:,1])+d*y[:,0]+e*y[:,1]+f*b03
    cols.append(np.power(s,np.clip(ex,-300,300))*ind[k])
P=np.stack(cols,1)
Pw=P[pos[win]]; KP=w[win,0:1]*P[pos[ch[win,0]]]+w[win,1:2]*P[pos[ch[win,1]]]; Ww=Wv[pos[win]]
nt=len(T)+1
A1=np.hstack([KP-Pw, -Ww[:,None]]); A2=np.hstack([-Pw, np.zeros((nw,1))])
r1=np.maximum(np.abs(A1).max(1),1e-300); r2=np.maximum(np.abs(A2).max(1),1e-300); A1/=r1[:,None]; A2/=r2[:,None]
A=sv([sh([csr_matrix(A1),-identity(nw)]), sh([csr_matrix(A2),csr_matrix((nw,nw))])]).tocsr()
b=np.concatenate([np.zeros(nw), -np.ones(nw)/r2])
res=linprog(np.concatenate([np.zeros(nt),np.ones(nw)]),A_ub=A,b_ub=b,bounds=[(-1e6,1e6)]*(nt-1)+[(0,1e6)]+[(0,None)]*nw,method='highs')
sl=res.x[nt:]; c=res.x[:nt-1]; lam=res.x[nt-1]
print('V natural (bulk-harmonic) %d terms, window [%d,%d) %d states: slack %.4g on %d states, lambda %.4g'%(len(T),d0,d1,nw,sl.sum(),(sl>1e-12).sum(),lam))
mw=m[pos[win]]; Tc=collections.Counter()
for j in np.nonzero(sl>1e-12)[0]: Tc[(int(mw[j,0]==0),int(mw[j,0]==mw[j,1]),int(mw[j,1]==mw[j,2]))]+=1
print(' slack by (z1,t12,t23):',Tc.most_common(6))
for j in np.argsort(-sl)[:6]: print('   %.3g dep %d scores %s'%(sl[j],dep[win[j]],sc[win[j]]))
json.dump({'T':T,'c':list(c),'lam':lam},open('natV_sol.json','w'))
