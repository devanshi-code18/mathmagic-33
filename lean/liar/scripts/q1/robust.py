import sys
from functools import lru_cache
from itertools import combinations, permutations
sys.setrecursionlimit(10000)
class Cuts:
    def __init__(self,k):
        self.k=k
        self.cut={}
        for c in range(1,k):
            perms=[]
            for places in combinations(range(k),c):
                head,tail=iter(range(c)),iter(range(c,k))
                perms.append(tuple(next(head) if j in places else next(tail) for j in range(k)))
            pos=[{x:i for i,x in enumerate(p)} for p in perms]
            split={}
            for p in range(c):
                for q in range(c,k):
                    split[(p,q)]=sum(1<<i for i,ps in enumerate(pos) if ps[p]<ps[q])
            self.cut[c]=(len(perms),split)
        self.memo={}
    def height(self,c,a):
        key=(c,a)
        if key in self.memo: return self.memo[key]
        n=a.bit_count()
        if n<=1: return 0
        lower=(n-1).bit_length()
        best=99
        for h in self.cut[c][1].values():
            b=a&h; cc=a^b
            if not b or not cc: continue
            if 1+(max(b.bit_count(),cc.bit_count())-1).bit_length()>=best: continue
            v=1+max(self.height(c,b),self.height(c,cc))
            if v<best: best=v
            if best==lower: break
        self.memo[key]=best
        return best
    def hvals(self,comp):
        # comp: set of position pairs (p,q) p<q directly compared; must contain all (i,i+1)
        k=self.k; out=[]
        for c in range(1,k):
            n,split=self.cut[c]
            a=(1<<n)-1
            for (p,q) in comp:
                if p<c<=q and (p,q)!=(c-1,c):
                    a&=split[(p,q)]
            out.append(self.height(c,a))
        return out
def F(h):
    d=len(h); hs=sorted(h,reverse=True)
    return max(hs[r]+r-d for r in range(d))

def fj_sort(xs,less):
    n=len(xs)
    if n<=1: return list(xs)
    pairs=[]
    for i in range(n//2):
        a,b=xs[2*i],xs[2*i+1]
        pairs.append((b,a) if less(a,b) else (a,b))  # (big, small)
    strag=xs[-1] if n%2 else None
    partner={b:s for b,s in pairs}
    sb=fj_sort([b for b,_ in pairs],less)   # ascending
    chain=list(sb)
    pend=[partner[b] for b in sb]
    bounds=list(sb)
    if strag is not None:
        pend.append(strag); bounds.append(None)
    chain.insert(0,pend[0])
    # jacobsthal order over 1-indexed pend indices 2..len
    m=len(pend); order=[]; prev=1; k=1
    t=[1,3]
    while t[-1]<m: t.append(t[-1]+2*t[-2])
    for tk in t[1:]:
        hi=min(tk,m)
        order.extend(range(hi,prev,-1))
        prev=hi
        if hi==m: break
    for i in order:
        x=pend[i-1]; bnd=bounds[i-1]
        hi=chain.index(bnd) if bnd is not None else len(chain)
        lo=0
        while lo<hi:
            mid=(lo+hi)//2
            if less(x,chain[mid]): hi=mid
            else: lo=mid+1
        chain.insert(lo,x)
    return chain

def bin_sort(xs,less):
    chain=[]
    for x in xs:
        lo,hi=0,len(chain)
        while lo<hi:
            mid=(lo+hi)//2
            if less(x,chain[mid]): hi=mid
            else: lo=mid+1
        chain.insert(lo,x)
    return chain

def run(k,alg,limit=None):
    C=Cuts(k)
    worst=0; viol=0; seen={}; leaves=0
    Fmax={}
    for perm in permutations(range(k)):
        # perm[i] = rank of element i (0 = best). less(x,y): x worse than y
        comps=[]
        def less(x,y):
            comps.append((x,y)); return perm[x]>perm[y]
        out=alg(list(range(k)),less)
        assert [perm[x] for x in out]==list(range(k-1,-1,-1)), (out,perm)
        ell=len(comps)
        worst=max(worst,ell)
        pos={x:perm[x] for x in range(k)}  # position 0 = best
        comp=frozenset(tuple(sorted((pos[x],pos[y]))) for x,y in comps)
        assert all((i,i+1) in comp for i in range(k-1))
        if comp not in seen:
            seen[comp]=F(C.hvals(comp))
        leaves+=1
        Fmax.setdefault(ell,[]).append(seen[comp])
    return worst,Fmax
if __name__=='__main__':
    k=int(sys.argv[1]); alg={'fj':fj_sort,'bin':bin_sort}[sys.argv[2]]
    worst,Fmax=run(k,alg)
    print(f'K={k} {sys.argv[2]} worst={worst}')
    for ell in sorted(Fmax):
        v=Fmax[ell]; slack=worst-ell
        bad=sum(1 for f in v if f>slack)
        hist={}
        for f in v: hist[f]=hist.get(f,0)+1
        print(f'  depth {ell} slack {slack}: leaves {len(v)} F-hist {sorted(hist.items())} violations {bad}')
