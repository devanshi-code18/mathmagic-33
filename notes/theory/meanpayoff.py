# Free model, Psi = Sigma - g. Value iteration: phi_{k+1}(g,h) = min_P max_s [dPsi - 1 + phi_k(child)] on 0<=g,h<=L (children clipped to L).
from advfree import child, PARTS
L=40
def trans(g,h,e,s):
    m=(g+h,h,0)
    v=[mi+s*ei for mi,ei in zip(m,e)]
    vs=sorted(v,reverse=True)
    dSig=sum(v)-sum(m)
    g2,h2=vs[0]-vs[1],vs[1]-vs[2]
    return (min(g2,L),min(h2,L)), dSig-(g2-g)
phi={(g,h):0 for g in range(0,L+1,2) for h in range(0,L+1,2)}
for k in range(400):
    new={}
    for (g,h) in phi:
        best=None
        for e in PARTS:
            w=max(dpsi-1+phi[c] for c,dpsi in (trans(g,h,e,1),trans(g,h,e,-1)))
            if best is None or w<best: best=w
        new[(g,h)]=best
    if k%50==0 or k>390:
        vals=list(new.values()); print(k,'min',min(vals),'max',max(vals),'phi(0,2)',new[(0,2)],'phi(0,0)',new[(0,0)])
    phi=new
