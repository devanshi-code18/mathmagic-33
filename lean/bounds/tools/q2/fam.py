import sys
def Y(k, extra=0):
    # chain 0<1<...<k-1 (leaders), pendant k+i < i; extra free elements after
    r=[f"{i}<{i+1}" for i in range(k-1)]+[f"{k+i}<{i}" for i in range(k)]
    return 2*k+extra, ",".join(r)
fam=sys.argv[1]; k=int(sys.argv[2])
if fam=="Y": n,r=Y(k)
elif fam=="Yz": n,r=Y(k,1)
print(n, r)

def heap(n):
    # binomial heap forest from the tournament on n elements: elements 0..n-1
    # build by simulating: pair equal-rank trees, root of first below root of second
    trees=[[i] for i in range(n)]  # list of (root, rank)
    rel=[]
    forest=[(i,0) for i in range(n)]
    import collections
    changed=True
    while True:
        byrank=collections.defaultdict(list)
        for r,k in forest: byrank[k].append(r)
        new=[]; merged=False
        for k,rs in sorted(byrank.items()):
            while len(rs)>=2:
                a=rs.pop(); b=rs.pop(); rel.append(f"{a}<{b}"); new.append((b,k+1)); merged=True
            for r in rs: new.append((r,k))
        forest=new
        if not merged: break
    return n, ",".join(rel)
