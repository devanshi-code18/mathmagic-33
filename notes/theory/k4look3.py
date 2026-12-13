import itertools, pickle
exec(open('k4look2.py').read().split("out=pickle.load")[0])
out=pickle.load(open('k4U_2.pkl','rb'))
def key(d,e):
    cs=childstats(d,e,4)
    # children stats are (n0..n4) for each child after renormalisation; also need margin: use parent margins
    return cs
shown=0; fails=0
for d,U in out:
    D=Dvals(d); mg=margins(D); mm=min(mg); MM=[e for e in range(P) if mg[e]==mm]
    # rule: among MM maximize min child n0, then max child n0 ... (balance of co-leaders); 
    k={e:(min(c[0] for c in childstats(d,e)), ) for e in MM}
    best=max(k.values()); ch=[e for e in MM if k[e]==best]
    if set(ch)<=U: continue
    fails+=1
    if shown<8:
        res=', '.join(f"{NM[i]}{NM[j]}:{d[e]:+d}" for e,(i,j) in enumerate(pairs) if d[e])
        print('results',res,'margin',mm)
        for e in MM: print('    ',NM[pairs[e][0]]+NM[pairs[e][1]],'U' if e in U else '-','rule' if e in ch else '    ',childstats(d,e,4))
        shown+=1
print('fails',fails,'of',len(out))
