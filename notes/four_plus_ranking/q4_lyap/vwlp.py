import numpy as np, sys, os, json, collections
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack as sh, vstack as sv, identity
from lyap_lp import load, features
fn=sys.argv[1]; p=float(sys.argv[2]); d0=int(sys.argv[3]); d1=int(sys.argv[4]); elastic=len(sys.argv)>5 and sys.argv[5]=='e'
dep, sc, ch, w = load(fn); s=(p/(1-p))**0.25
FF,_=features(sc); S1=FF['S1'].astype(float)
g=[None,None]+[FF['g%d'%k] for k in range(2,9)]
ind={'1':np.ones(len(dep)),'zz':(g[2]==0)*1.,'e23':(g[2]==g[3])*1.,'e34':(g[3]==g[4])*1.,'e2_4':(g[2]==g[4])*1.,'e2_6':(g[2]==g[6])*1.,'e2_8':(g[2]==g[8])*1.,'z4':(g[4]==0)*1.}
VIND=os.environ.get('VIND','1,zz,e23,e2_4,e2_6').split(','); WIND=os.environ.get('WIND','1,e23,e34,z4,e2_6,e2_8').split(',')
Vt=[]; 
for a in [1,3]:
  for b in [0,-1,-2]:
    for c in [0,-1,-2]:
      for d in [0,-1]:
        for k in VIND: Vt.append(('V',a,b,c,d,k))
Wt=[]
for a in [2,3,4]:
  for b in [0,-1,-2]:
    for c in [0,-1]:
      for d in [0,-1]:
        for e8 in [0,-1]:
          for k in WIND: Wt.append(('W',a,b,c,d,e8,k))
def colV(t):
    _,a,b,c,d,k=t; e=a*g[2]+b*g[3]+c*g[4]+d*g[6]; return np.power(s,np.clip(e,-300,300))*ind[k]
def colW(t):
    _,a,b,c,d,e8,k=t; e=a*g[2]+b*(g[3]-g[2])+c*(g[4]-g[3])+d*(g[6]-g[4])+e8*(g[8]-g[6])-S1; return np.power(s,np.clip(e,-300,300))*ind[k]
PV=np.stack([colV(t) for t in Vt],1); PW=np.stack([colW(t) for t in Wt],1)
inn=dep<dep.max(); win=np.nonzero((dep>=d0)&(dep<d1))[0]; nw=len(win)
def K(P): return w[win,0:1]*P[ch[win,0]]+w[win,1:2]*P[ch[win,1]]
KV,KW=K(PV),K(PW)
nV,nW=PV.shape[1],PW.shape[1]
def norm(A,b):
    r=np.maximum(np.abs(A).max(1),1e-300); return A/r[:,None], b/r
A1,b1=norm(np.hstack([np.zeros((nw,nV)), KW-PW[win]]), np.zeros(nw))
A2,b2=norm(np.hstack([KV-PV[win], -PW[win]]), np.zeros(nw))
A3,b3=norm(np.hstack([-PV[win], np.zeros((nw,nW))]), -np.ones(nw))
A4,b4=norm(np.hstack([np.zeros((nw,nV)), -PW[win]]), np.zeros(nw))
if elastic:
    Z=csr_matrix((nw,nw)); I=identity(nw)
    A=sv([sh([csr_matrix(A1),-I,Z]), sh([csr_matrix(A2),Z,-I]), sh([csr_matrix(A3),Z,Z]), sh([csr_matrix(A4),Z,Z])]).tocsr()
    b=np.concatenate([b1,b2,b3,b4]); cost=np.concatenate([np.zeros(nV+nW),np.ones(2*nw)])
    res=linprog(cost,A_ub=A,b_ub=b,bounds=[(0,1e6)]*(nV+nW)+[(0,None)]*(2*nw),method='highs')
    sl=res.x[nV+nW:]; sW,sV=sl[:nw],sl[nw:]
    print('elastic: slack W %.4g (%d states)  slack V %.4g (%d states)'%(sW.sum(),(sW>1e-9).sum(),sV.sum(),(sV>1e-9).sum()))
    for nm,ss in (('V',sV),('W',sW)):
        T=collections.Counter()
        for j in np.nonzero(ss>1e-9)[0]:
            i=win[j]; T[(int(g[2][i]==0),int(g[2][i]==g[3][i]),int(g[3][i]==g[4][i]),int(g[2][i]==g[6][i]))]+=1
        print(' ',nm,'slack types (g2=0,g2=g3,g3=g4,g2=g6):',T.most_common(6))
        for j in np.argsort(-ss)[:4]:
            i=win[j]; print('    %.3g dep %d scores %s g2..g6 %s'%(ss[j],dep[i],sc[i],[int(g[k][i]) for k in range(2,7)]))
else:
    A=np.vstack([A1,A2,A3,A4]); b=np.concatenate([b1,b2,b3,b4])
    res=linprog(np.concatenate([PV[0],PW[0]]),A_ub=A,b_ub=b,bounds=[(0,1e6)]*(nV+nW),method='highs')
    print('window [%d,%d) states %d  V terms %d W terms %d  status %d'%(d0,d1,nw,nV,nW,res.status))
    if res.status==0:
        x=res.x; json.dump({'Vt':Vt,'Wt':Wt,'x':list(x),'p':p},open('vw_sol_%g_%d_%d.json'%(p,d0,d1),'w'))
        V=PV@x[:nV]; W=PW@x[nV:]
        KVa=np.zeros_like(V); KWa=np.zeros_like(W); KVa[inn]=w[inn,0]*V[ch[inn,0]]+w[inn,1]*V[ch[inn,1]]; KWa[inn]=w[inn,0]*W[ch[inn,0]]+w[inn,1]*W[ch[inn,1]]
        bad=inn&(dep>=d0)&((KWa>W*(1+1e-7)+1e-300)|(KVa>(V+W)*(1+1e-7))|(V<1-1e-7))
        print(' violations among exported states with depth >= %d: %d, first %s'%(d0,bad.sum(),dep[bad].min() if bad.any() else '-'))
