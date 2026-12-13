import sys; sys.path.insert(0,'.')
from fractions import Fraction
from math import comb
def nullspace(rows, ncols):
    # Gaussian elimination over Fractions; return basis of nullspace
    rows=[r[:] for r in rows]; piv=[]; R=0
    for c in range(ncols):
        p=None
        for i in range(R,len(rows)):
            if rows[i][c]!=0: p=i; break
        if p is None: continue
        rows[R],rows[p]=rows[p],rows[R]
        inv=1/rows[R][c]; rows[R]=[v*inv for v in rows[R]]
        for i in range(len(rows)):
            if i!=R and rows[i][c]!=0:
                f=rows[i][c]; rows[i]=[a-f*b for a,b in zip(rows[i],rows[R])]
        piv.append(c); R+=1
        if R==len(rows): break
    free=[c for c in range(ncols) if c not in piv]
    basis=[]
    for f in free:
        v=[Fraction(0)]*ncols; v[f]=Fraction(1)
        for i,c in enumerate(piv): v[c]=-rows[i][f]
        basis.append(v)
    return basis
def guess(seq, rmax=6, dmax=8, start=10):
    for tot in range(1, rmax+dmax+1):
        for r in range(1,rmax+1):
            d=tot-r
            if d<0 or d>dmax: continue
            nun=(r+1)*(d+1)
            rows=[]
            for N in range(max(r,start), len(seq)):
                row=[]
                for i in range(r+1):
                    for k in range(d+1):
                        row.append(Fraction(N**k)*seq[N-i])
                rows.append(row)
            if len(rows) < nun+8: continue
            ns=nullspace(rows,nun)
            if ns: return r,d,ns[0]
    return None
if __name__=='__main__':
    from hexpol import run
    Nmax=int(sys.argv[1]); xn,xd=int(sys.argv[2]),int(sys.argv[3])
    res,_=run(Nmax)
    seq=[Fraction(sum((6*comb(N,j)-t.get(j,0))*xn**j*xd**(N-j) for j in range(N+1))) for N,t in enumerate(res)]
    g=guess(seq)
    print(g if g is None else (g[0],g[1],[str(v) for v in g[2]]))
