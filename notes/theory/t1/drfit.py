import sys, itertools, collections, pickle; sys.path.insert(0,'.')
from deltaR import *
B=int(sys.argv[1]); R=int(sys.argv[2])
rows={}
for w in itertools.product(range(B+1),repeat=6):
    if not is_canonical(w): continue
    rows[w]=[DR(w,r) for r in range(R+1)]
print('states',len(rows))
# for each w: find (c,d) with DR(w,r) = floor((r+c)/4)+d for r >= r0 (r0 = R-8)
fit={}; bad=0
for w,v in rows.items():
    ok=None
    for c in range(4):
        for d in range(-5,10):
            if all(v[r]==(r+c)//4+d for r in range(R-8,R+1)): ok=(c,d); break
        if ok: break
    if ok is None: bad+=1
    fit[w]=ok
print('states not fitting floor((r+c)/4)+d for large r:',bad)
pickle.dump((rows,fit),open('drfit_%d_%d.pkl'%(B,R),'wb'))
cnt=collections.Counter(fit.values()); print(cnt.most_common(20))
