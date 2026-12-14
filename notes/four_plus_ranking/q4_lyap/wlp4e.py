import numpy as np, sys, itertools, json
from scipy.optimize import linprog
from lyap_lp import load, features
fn=sys.argv[1]; p=float(sys.argv[2]); d0=int(sys.argv[3]); d1=int(sys.argv[4])
dep, sc, ch, w = load(fn); s=(p/(1-p))**0.25
FF,_=features(sc); S1=FF['S1'].astype(float)
g=[None,None]+[FF['g%d'%k] for k in range(2,9)]
ind={'1':np.ones(len(dep)),'zz':(g[2]==0)*1.,'e23':(g[2]==g[3])*1.,'e34':(g[3]==g[4])*1.,'e23e34':((g[2]==g[3])&(g[3]==g[4]))*1.,
     'zz_e34':((g[2]==0)&(g[3]==g[4]))*1., 'z3':(g[3]==0)*1., 'e45':(g[4]==g[5])*1.,
     'z4':(g[4]==0)*1., 'z5':(g[5]==0)*1., 'z6':(g[6]==0)*1., 'z8':(g[8]==0)*1., 'e56':(g[5]==g[6])*1.,
     'e2_4':(g[2]==g[4])*1., 'e2_6':(g[2]==g[6])*1., 'e2_8':(g[2]==g[8])*1.}
import os
IND=os.environ.get('IND','1,zz,e23,e34,e23e34,z3,z4,z6,e2_4,e2_6,e2_8').split(',')
terms=[]
for a in [2,3,4]:
  for b in [0,-1,-2]:
    for c in [0,-1]:
      for d in [0,-1]:
        for e8 in [0,-1]:
          for k in IND:
            terms.append((a,b,c,d,e8,k))
cols=[]
for a,b,c,d,e8,k in terms:
    e=a*g[2]+b*(g[3]-g[2])+c*(g[4]-g[3])+d*(g[6]-g[4])+e8*(g[8]-g[6])-S1
    cols.append(np.power(s,np.clip(e,-300,300))*ind[k])
P=np.stack(cols,1); cs=np.maximum(P.max(0),1e-300)
inn=dep<dep.max(); win=np.nonzero((dep>=d0)&(dep<d1))[0]
KP=w[win,0:1]*P[ch[win,0]]+w[win,1:2]*P[ch[win,1]]
base=np.power(s,np.clip(4*g[2]-S1,-300,300))
from scipy.sparse import csr_matrix, hstack as sh, vstack as sv, identity
A1=KP-P[win]; A2=-P[win]
r1=np.maximum(np.abs(A1).max(1),1e-300); r2=np.maximum(np.abs(A2).max(1),1e-300)
A1/=r1[:,None]; A2/=r2[:,None]; b2=-base[win]/r2
nw=len(win); nt=len(terms)
A=sv([sh([csr_matrix(A1), -identity(nw)]), sh([csr_matrix(A2), csr_matrix((nw,nw))])]).tocsr()
b=np.concatenate([np.zeros(nw), b2])
cost=np.concatenate([np.zeros(nt), np.ones(nw)])
res=linprog(cost,A_ub=A,b_ub=b,bounds=[(0,1e4)]*nt+[(0,None)]*nw,method='highs')
sl=res.x[nt:] if res.status==0 else None
if sl is not None:
    print('elastic total slack %.4g, states with slack>1e-9: %d'%(sl.sum(), (sl>1e-9).sum()))
    import collections
    T=collections.Counter()
    for j in np.nonzero(sl>1e-9)[0]:
        i=win[j]; T[(int(g[2][i]==0),int(g[2][i]==g[3][i]),int(g[3][i]==g[4][i]),int(g[4][i]==g[5][i]))]+=1
    print(' slack states by (g2=0,g2=g3,g3=g4,g4=g5):', T.most_common(10))
    for j in np.argsort(-sl)[:6]:
        i=win[j]; print('  slack %.4g dep %d scores %s g2..g6 %s'%(sl[j],dep[i],sc[i],[int(g[k][i]) for k in range(2,7)]))
    res.x=res.x[:nt]
    print(' used terms:', [(t,round(x,4)) for t,x in zip(terms,res.x) if x>1e-9])
print('window [%d,%d) states %d terms %d status %d %s'%(d0,d1,len(win),len(terms),res.status,res.message[:50]))
if res.status==0 and False:
    c=res.x; W=P@c; KW=np.zeros_like(W); KW[inn]=w[inn,0]*W[ch[inn,0]]+w[inn,1]*W[ch[inn,1]]
    bad=inn&(dep>=d0)&((KW>W*(1+1e-7))|(W<base*(1-1e-7)))
    print(' violations on all exported states with depth>=%d: %d (first %s)'%(d0,bad.sum(), dep[bad].min() if bad.any() else '-'))
    sel=[(t,round(x,5)) for t,x in zip(terms,c) if x>1e-9]; print(' terms', sel)
    json.dump({'terms':terms,'c':list(c),'p':p,'d0':d0,'d1':d1},open('wlp3_sol.json','w'))
