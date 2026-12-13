import sys, collections
def tour(n, rounds):
    forest=[(i,0) for i in range(n)]; rel=[]
    for _ in range(rounds):
        byrank=collections.defaultdict(list)
        for r,k in forest: byrank[k].append(r)
        new=[]; merged=False
        for k,rs in sorted(byrank.items()):
            while len(rs)>=2:
                a=rs.pop(); b=rs.pop(); rel.append(f"{a}<{b}"); new.append((b,k+1)); merged=True
            for r in rs: new.append((r,k))
        forest=new
        if not merged: break
    return ",".join(rel), len(rel)
if __name__=="__main__":
    r,c=tour(int(sys.argv[1]), int(sys.argv[2])); print(c, r)
