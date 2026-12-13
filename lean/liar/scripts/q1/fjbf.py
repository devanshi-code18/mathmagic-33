def jacob_order(m):
    t=[1,3]
    while t[-1]<m: t.append(t[-1]+2*t[-2])
    order=[]; prev=1
    for tk in t[1:]:
        hi=min(tk,m)
        order.extend(range(hi,prev,-1))
        prev=hi
        if hi==m: break
    return order
def fj_bf(xs,better):
    """Ford-Johnson, best-first chain; better(x,y) asks whether x beats y. Mirrors e1check.cpp."""
    n=len(xs)
    if n<=1: return list(xs)
    prs=[]
    for i in range(0,n-1,2):
        a,b=xs[i],xs[i+1]
        prs.append((a,b) if better(a,b) else (b,a))
    strag=xs[-1] if n%2 else None
    partner={b:s for b,s in prs}
    sb=fj_bf([b for b,_ in prs],better)
    asc=sb[::-1]
    pend=[partner[b] for b in asc]; bound=list(asc)
    if strag is not None: pend.append(strag); bound.append(None)
    chain=list(sb); chain.append(pend[0])
    for i in jacob_order(len(pend)):
        x=pend[i-1]; bd=bound[i-1]
        lo=chain.index(bd)+1 if bd is not None else 0
        hi=len(chain)
        while lo<hi:
            mid=(lo+hi)//2
            if better(x,chain[mid]): hi=mid
            else: lo=mid+1
        chain.insert(lo,x)
    return chain
