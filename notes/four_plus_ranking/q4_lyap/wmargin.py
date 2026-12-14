import json, sys, numpy as np, itertools
from fractions import Fraction
from scipy.optimize import linprog
from lyap_lp import load
famfile, fitchain, p, d0, d1, checkchain = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
sR = Fraction(sys.argv[7]) if len(sys.argv) > 7 else None
fam = json.load(open(famfile))['fam']; s = (p/(1-p))**0.25
def prep(fn):
    dep, sc, ch, w = load(fn)
    prs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; S=[]
    for perm in itertools.permutations(range(4)):
        pos=[0]*4
        for k,x in enumerate(perm): pos[x]=k
        S.append(sc@np.array([1 if pos[i]<pos[j] else -1 for i,j in prs]))
    S=np.sort(np.stack(S,1),1)[:,::-1]; gg=((S[:,:1]-S)//2)
    return dep, ch, w, gg, S[:,0]
def expo(t, gg, S1):
    ex, ind = t; e = -S1.copy()
    for k,a in ex.items(): e = e + a*gg[:,int(k)]
    m = np.ones(len(S1), bool)
    for (i,j) in ind: m &= (gg[:,i]==gg[:,j])
    return e, m
dep, ch, w, gg, S1 = prep(fitchain)
cols=[]
for t in fam:
    e,m = expo(t,gg,S1); cols.append(np.power(s, np.clip(e,-600,600).astype(float))*m)
Pm=np.stack(cols,1); nt=len(fam)
win=np.nonzero((dep>=d0)&(dep<d1))[0]
KP=w[win,0:1]*Pm[ch[win,0]]+w[win,1:2]*Pm[ch[win,1]]
wit=np.power(s,(3*gg[:,1]-S1).astype(float))
base=np.power(s,(4*gg[:,1]-S1).astype(float))
# vars: c (nt), t ; KP c - P c + t wit <= 0 ; -P c <= -base ; maximize t
A1=np.hstack([KP-Pm[win], wit[win][:,None]]); A2=np.hstack([-Pm[win], np.zeros((len(win),1))])
r1=np.maximum(np.abs(A1).max(1),1e-300); r2=np.maximum(np.abs(A2).max(1),1e-300)
A=np.vstack([A1/r1[:,None],A2/r2[:,None]]); b=np.concatenate([np.zeros(len(win)), -base[win]/r2])
cost=np.zeros(nt+1); cost[-1]=-1
res=linprog(cost,A_ub=A,b_ub=b,bounds=[(0,1e4)]*nt+[(0,1)],method='highs')
print('margin LP status',res.status,'t=',res.x[-1] if res.status==0 else None)
if res.status!=0: sys.exit()
c=res.x[:nt]
if sR is None: sys.exit()
# exact check with rational s and rationalized coefficients
cq=[Fraction(x).limit_denominator(10**6) for x in c]
dep, ch, w, gg, S1 = prep(checkchain)
pF = sR**3/(sR**2+1); qF = 1/(sR*(sR**2+1))
# weights: w[:,k] is p/F or q/F; identify by value
isp = np.abs(w - float(pF)) < np.abs(w - float(qF))
E=[]; M=[]
for t in fam:
    e,m=expo(t,gg,S1); E.append(e); M.append(m)
E=np.stack(E,1); M=np.stack(M,1)
emin=int(E.min()); 
pw={}
def spow(k):
    if k not in pw: pw[k]=sR**k
    return pw[k]
n=len(dep); Wq=[None]*n
for i in range(n):
    v=Fraction(0)
    for j in range(nt):
        if M[i,j] and cq[j]!=0: v+=cq[j]*spow(int(E[i,j]))
    Wq[i]=v
inn=dep<dep.max(); bad=0; firstbad=None; worst=Fraction(0)
for i in np.nonzero(inn&(dep>=d0))[0]:
    k=Fraction(0)
    for jj in (0,1):
        k+= (pF if isp[i,jj] else qF)*Wq[ch[i,jj]]
    if k>Wq[i]:
        bad+=1; r=k/Wq[i]
        if firstbad is None or dep[i]<firstbad: firstbad=int(dep[i])
        if r>worst: worst=r
print('EXACT check s=%s on %s, depth >= %d: violations %d, first %s, worst ratio %s'%(sR,checkchain,d0,bad,firstbad,float(worst) if bad else '-'))
json.dump({'fam':fam,'c':[str(x) for x in cq],'s':str(sR),'d0':d0}, open(famfile.replace('.json','_exact.json'),'w'))
