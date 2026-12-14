import numpy as np, sys, collections, json, os
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack as sh, vstack as sv, identity
from lyap_lp import load
fn=sys.argv[1]; p=float(sys.argv[2]); d0=int(sys.argv[3]); d1=int(sys.argv[4]); mode=sys.argv[5]
s=(p/(1-p))**0.25
dep, sc, ch, w = load(fn); sc=sc.astype(float)
win=np.nonzero((dep>=d0)&(dep<d1))[0]; nw=len(win)
need=np.unique(np.concatenate([win, ch[win,0], ch[win,1]])); pos=-np.ones(len(dep),np.int64); pos[need]=np.arange(len(need))
X=sc[need]; adj=X[:,[0,3,5]]; m=np.sort(adj,1); y=np.sort(X[:,[1,4]],1); b03=X[:,2]; S1=X.sum(1)
ind={'1':np.ones(len(need)),'t12':(m[:,0]==m[:,1])*1.,'t23':(m[:,1]==m[:,2])*1.,'z1':(m[:,0]==0)*1.}
IND=os.environ.get('IND','1,t12,t23,z1').split(',')
def terms(target):
    T=[]
    A=[2,3,4] if target=='W' else [0,1,2,3]
    B=[-2,-1,0] if target=='W' else [-2,-1,0,1]
    CC=[int(x) for x in os.environ.get('CC','-1,0').split(',')]
    DD=[int(x) for x in os.environ.get('DD','0').split(',')]
    EE=[int(x) for x in os.environ.get('EE','0').split(',')]
    FF=[int(x) for x in os.environ.get('FF','0').split(',')]
    for a in A:
      for bb in B:
        for c in CC:
          for d in DD:
            for e in EE:
              for f in FF:
                for k in IND: T.append((a,bb,c,d,e,f,k))
    return T
def col(t,target):
    a,bb,c,d,e,f,k=t
    ex=a*m[:,0]+bb*m[:,1]+c*m[:,2]+d*y[:,0]+e*y[:,1]+f*b03-(S1 if target=='W' else 0)
    return np.power(s,np.clip(ex,-300,300))*ind[k]
def mats(T,target):
    P=np.stack([col(t,target) for t in T],1).astype(np.float64)
    Pw=P[pos[win]]; KP=w[win,0:1]*P[pos[ch[win,0]]]+w[win,1:2]*P[pos[ch[win,1]]]
    return Pw, KP
def nrm(A): r=np.maximum(np.abs(A).max(1),1e-300); return A/r[:,None], r
TW=terms('W'); PWw,KW=mats(TW,'W'); base=np.power(s,4*m[pos[win],0]-S1[pos[win]])
print('window [%d,%d) states %d, W terms %d'%(d0,d1,nw,len(TW)),flush=True)
if mode=='W':
    A1,_=nrm(KW-PWw); A2,r2=nrm(-PWw); nt=len(TW)
    A=sv([sh([csr_matrix(A1),-identity(nw)]), sh([csr_matrix(A2),csr_matrix((nw,nw))])]).tocsr(); del A1,A2
    b=np.concatenate([np.zeros(nw), -base/r2])
    res=linprog(np.concatenate([np.zeros(nt),np.ones(nw)]),A_ub=A,b_ub=b,bounds=[(0,1e6)]*nt+[(0,None)]*nw,method='highs')
    sl=res.x[nt:]; c=res.x[:nt]
    print('W slack %.4g on %d states'%(sl.sum(),(sl>1e-12).sum()))
    mw=m[pos[win]]; T=collections.Counter()
    for j in np.nonzero(sl>1e-12)[0]: T[(int(mw[j,0]==0),int(mw[j,0]==mw[j,1]),int(mw[j,1]==mw[j,2]))]+=1
    print(' slack by (z1,t12,t23):',T.most_common(6))
    for j in np.argsort(-sl)[:5]: print('   %.3g dep %d scores %s'%(sl[j],dep[win[j]],sc[win[j]].astype(int)))
    used=[(t,round(x,5)) for t,x in zip(TW,c) if x>1e-9]; print(' used',len(used)); [print('   ',u) for u in used[:40]]
    json.dump({'T':TW,'c':list(c)},open('natW_%g_%d_%d.json'%(round(s,3),d0,d1),'w'))
