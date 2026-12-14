import itertools, math, sys, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix

def make_chain(K):
    P=list(itertools.permutations(range(K)))
    pairs=[(i,j) for i in range(K) for j in range(i+1,K)]
    pidx={e:k for k,e in enumerate(pairs)}
    sgn=np.array([[1 if {v:k for k,v in enumerate(sg)}[i]<{v:k for k,v in enumerate(sg)}[j] else -1 for (i,j) in pairs] for sg in P])
    def Svals(sc): return np.sort(sgn@np.array(sc))[::-1]
    def step(sc):
        adj=[pidx[(k,k+1)] for k in range(K-1)]
        m=min(sc[a] for a in adj); k=[i for i,a in enumerate(adj) if sc[a]==m][0]; e=adj[k]
        out=[]; c=list(sc); c[e]+=1; out.append(tuple(c))
        if sc[e]>=1: c=list(sc); c[e]-=1; out.append(tuple(c))
        else:
            perm=list(range(K)); perm[k],perm[k+1]=perm[k+1],perm[k]
            c=[0]*len(pairs)
            for (i,j),idx in pidx.items():
                if (i,j)==(k,k+1): continue
                ni,nj=perm[i],perm[j]; c[pidx[(min(ni,nj),max(ni,nj))]]=sc[idx]
            c[e]=1; out.append(tuple(c))
        return out
    return pairs,Svals,step

def reach(K,D,step,npairs):
    root=tuple([0]*npairs); dep={root:0}; fr=[root]
    for d in range(D):
        nf=[]
        for x in fr:
            for c in step(x):
                if c not in dep: dep[c]=d+1; nf.append(c)
        fr=nf
    return dep

def run(K,p,D,exps,nS,kappa=1.0,base=None,verbose=True,Dcheck=None,sub=None,seed=0,Dfull=30):
    q=1-p; a=1/K; F=p**(1-a)*q**a+q**(1-a)*p**a
    r=(p/q)**(1/K) if base is None else base
    pairs,Svals,step=make_chain(K)
    dep=reach(K,D,step,len(pairs))
    states=[x for x,d in dep.items() if d<D]
    if sub is not None:
        import random
        random.seed(seed)
        lo=[x for x in states if dep[x]<=Dfull]; hi=[x for x in states if dep[x]>Dfull]
        states=lo+random.sample(hi,min(sub,len(hi)))
    S={}
    def getS(x):
        if x not in S: S[x]=Svals(x)
        return S[x]
    def tie(Sv): return 1.0 if Sv[1]==Sv[2] else 0.0
    # basis: exponents over (S1..S_nS), plus tie-modified copies
    def phi(Sv):
        v=np.array([r**(float(np.dot(e,Sv[:nS]))) for e in exps])
        t=tie(Sv)
        return np.concatenate([v, v*t])
    nb=2*len(exps)
    rows_V=[]; rows_W=[]; rows_L=[]
    for x in states:
        Sx=getS(x); px=phi(Sx)
        ch=step(x); acc=np.zeros(nb)
        for c in ch:
            Sc=getS(c); wt=p if Sc[1]==Sx[1]+1 else q
            acc+=wt*phi(Sc)
        rows_V.append((acc-F*px, -F*kappa*px))   # V-part coeff, W-part coeff  <= 0
        rows_W.append(acc-F*px)                    # W superharmonic <= 0
        rows_L.append(px)                          # V >= 1
    n=len(states)
    A=np.zeros((3*n,2*nb)); b=np.zeros(3*n)
    for i,(cv,cw) in enumerate(rows_V): A[i,:nb]=cv; A[i,nb:]=cw
    for i,cw in enumerate(rows_W): A[n+i,nb:]=cw
    for i,pl in enumerate(rows_L): A[2*n+i,:nb]=-pl; b[2*n+i]=-1
    # scale rows
    sc=np.maximum(np.abs(A).max(axis=1),1e-300); A=A/sc[:,None]; b=b/sc
    root=tuple([0]*len(pairs)); pr=phi(getS(root))
    c=np.concatenate([pr, pr])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*(2*nb),method='highs')
    if verbose: print('states',n,'basis',nb,'status',res.status,res.message[:60], 'obj', res.fun if res.status==0 else None)
    return res, F
if __name__=="__main__":
    K=int(sys.argv[1]); p=float(sys.argv[2]); D=int(sys.argv[3])
    nS=3 if K==3 else int(sys.argv[4])
    grid=[x/2 for x in range(-6,3)]
    exps=[np.array(e) for e in itertools.product(grid,repeat=nS)]
    res,F=run(K,p,D,exps,nS)
    if res.status==0:
        xs=res.x; nb=len(xs)//2
        names=[('V',k) for k in range(nb)]+[('W',k) for k in range(nb)]
        ne=len(exps)
        for i,v in enumerate(xs):
            if v>1e-9:
                part='V' if i<nb else 'W'; j=i%nb; tieflag=j>=ne; e=exps[j%ne]
                print(part, 'tie' if tieflag else '   ', tuple(e), v)

def verify(K,p,D,terms,nS,kappa=1.0,base=None,depth_min=0):
    # terms: list of (part, tieflag, exp, coef)
    q=1-p; a=1/K; F=p**(1-a)*q**a+q**(1-a)*p**a
    r=(p/q)**(1/K) if base is None else base
    pairs,Svals,step=make_chain(K)
    dep=reach(K,D,step,len(pairs))
    def fn(part,Sv):
        t=1.0 if Sv[1]==Sv[2] else 0.0
        v=0.0
        for (pt,tf,e,cf) in terms:
            if pt!=part: continue
            if tf and not t: continue
            v+=cf*r**(float(np.dot(e,Sv[:nS])))
        return v
    worstV=0; worstW=0; worstL=1e9; wx=None
    for x,d in dep.items():
        if d>=D or d<depth_min: continue
        Sx=Svals(x); Vx=fn('V',Sx); Wx=fn('W',Sx)
        aV=0; aW=0
        for c in step(x):
            Sc=Svals(c); wt=p if Sc[1]==Sx[1]+1 else q
            aV+=wt*fn('V',Sc); aW+=wt*fn('W',Sc)
        rv=aV/(F*(Vx+kappa*Wx)); rw=aW/(F*Wx) if Wx>0 else (0 if aW==0 else 9e9)
        if rv>worstV: worstV=rv; wx=(x,'V')
        if rw>worstW: worstW=rw; wxw=(x,'W')
        worstL=min(worstL,Vx)
    return worstV,worstW,worstL,wx
