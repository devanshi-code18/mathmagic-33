import numpy as np, sys, collections
from lyap_lp import load
fn=sys.argv[1]; p=float(sys.argv[2]); expr=sys.argv[3]
dep, sc, ch, w = load(fn); s=(p/(1-p))**0.25
sc=sc.astype(float); a01,b02,b03,a12,b13,a23=[sc[:,i] for i in range(6)]
adj=sc[:,[0,3,5]]; ms=np.sort(adj,1); m1,m2,m3=ms[:,0],ms[:,1],ms[:,2]; S1=sc.sum(1); non=sc[:,[1,4,2]]; ymin=non.min(1)
t12=(m1==m2)*1.0; t23=(m2==m3)*1.0; z1=(m1==0)*1.0; A=adj.sum(1); Y=non.sum(1)
from lyap_lp import features
FF,_=features(sc.astype(np.int64))
g2,g3,g4,g5,g6,g7,g8=[FF['g%d'%k] for k in range(2,9)]
e23=(g2==g3)*1.0; e34=(g3==g4)*1.0; e45=(g4==g5)*1.0; zz=(g2==0)*1.0
W=eval(expr)
inn=dep<dep.max(); KW=np.zeros_like(W); KW[inn]=w[inn,0]*W[ch[inn,0]]+w[inn,1]*W[ch[inn,1]]
r=np.where(inn, KW/np.maximum(W,1e-300), 0)
sel=inn&(dep>=8)
print("ratio pct", np.round(np.percentile(r[sel],[50,90,99,100]),4), "bad frac", (r[sel]>1+1e-9).mean())
bad=np.nonzero(sel&(r>1+1e-9))[0]
T=collections.Counter()
for i in bad: T[(int(m1[i]==0), int(m1[i]==m2[i]), int(m2[i]==m3[i]), int(ymin[i]==0), int(adj[i].argmin()))]+=1
print("violations by (z1,t12,t23,ymin0,argmin):", T.most_common(8))
for i in bad[np.argsort(-r[bad])][:5]: print("  r=%.4f dep %d scores %s"%(r[i],dep[i],sc[i].astype(int)))
