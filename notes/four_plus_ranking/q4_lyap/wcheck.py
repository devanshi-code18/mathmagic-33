import json, sys, numpy as np, itertools
from scipy.optimize import linprog
from lyap_lp import load
famfile, fitchain, p, d0, d1 = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
checks = sys.argv[6:]
fam = json.load(open(famfile))['fam']
s = (p/(1-p))**0.25
def prep(fn):
    dep, sc, ch, w = load(fn)
    prs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; S=[]
    for perm in itertools.permutations(range(4)):
        pos=[0]*4
        for k,x in enumerate(perm): pos[x]=k
        S.append(sc@np.array([1 if pos[i]<pos[j] else -1 for i,j in prs]))
    S=np.sort(np.stack(S,1),1)[:,::-1]; gg=(S[:,:1]-S)/2.0
    return dep, ch, w, gg, S[:,0].astype(float)
def phi(t, gg, S1):
    ex, ind = t; e = -S1.copy()
    for k,a in ex.items(): e = e + a*gg[:,int(k)]
    v = np.power(s, np.clip(e,-600,600))
    for (i,j) in ind: v = v*(gg[:,i]==gg[:,j])
    return v
dep, ch, w, gg, S1 = prep(fitchain)
Pm = np.stack([phi(t,gg,S1) for t in fam],1)
win = np.nonzero((dep>=d0)&(dep<d1))[0]
KP = w[win,0:1]*Pm[ch[win,0]] + w[win,1:2]*Pm[ch[win,1]]
base = np.power(s, np.clip(4*gg[:,1]-S1,-600,600))
A = np.vstack([KP-Pm[win], -Pm[win]]); b = np.concatenate([np.zeros(len(win)), -base[win]])
r = np.maximum(np.abs(A).max(1),1e-300); A/=r[:,None]; b/=r
res = linprog(np.ones(len(fam)), A_ub=A, b_ub=b, bounds=[(0,1e6)]*len(fam), method='highs')
print('fit window [%d,%d) p=%g: status %d'%(d0,d1,p,res.status))
if res.status!=0: sys.exit()
c = res.x; used = [(t,round(x,6)) for t,x in zip(fam,c) if x>1e-10]
print('used terms (%d):'%len(used)); [print('  ',u) for u in used]
json.dump({'fam':fam,'c':list(c),'p':p}, open(famfile.replace('.json','_sol.json'),'w'))
for fn in checks:
    dep, ch, w, gg, S1 = prep(fn)
    W = sum(ci*phi(t,gg,S1) for t,ci in zip(fam,c) if ci>0)
    inn = dep<dep.max(); KW = np.zeros_like(W); KW[inn] = w[inn,0]*W[ch[inn,0]]+w[inn,1]*W[ch[inn,1]]
    base = np.power(s, np.clip(4*gg[:,1]-S1,-600,600))
    ratio = np.where(inn, KW/np.maximum(W,1e-300), 0)
    for lo in [0, 8, 16, d0]:
        sel = inn&(dep>=lo)
        bad = sel&(ratio>1+1e-9)
        print('  %s: depth>=%d: states %d, KW>W at %d (max ratio %.6f), first bad depth %s, W>=base fails %d'%(fn, lo, sel.sum(), bad.sum(), ratio[sel].max(), dep[bad].min() if bad.any() else '-', (sel&(W<base*(1-1e-9))).sum()))
