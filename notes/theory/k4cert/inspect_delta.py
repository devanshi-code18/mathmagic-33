import sys, pickle, collections, random; sys.path.insert(0,'.')
from k4pot import *
edges,Phi,s0,C=pickle.load(open('abstract_C3.pkl','rb'))
exec(open('abstract.py').read().split("s0=compress")[0].split("C=int(sys.argv[1]) if len(sys.argv)>1 else 4")[1])
shown=0
for s,lst in edges.items():
    dct=collections.defaultdict(set)
    for cs,dl in lst: dct[cs].add(dl)
    for cs,v in dct.items():
        if len(v)>1 and shown<4:
            print('abstract',s,'child',cs,'deltas',v)
            for w in concretizations(s):
                if not is_canonical(w): continue
                for o in (1,-1):
                    c=step(w,o)
                    if compress(c)==cs: print('   w',w,'o',o,'child',c,'delta',tau2(c)-tau2(w),'S',gaps(w)[:3],'->',gaps(c)[:3])
            shown+=1
# random soundness test with large values
random.seed(1); tested=0; fails=0
while tested<3000:
    w=tuple(random.randint(0,40) for _ in range(6))
    if random.random()<0.5:
        w=tuple(min(v,random.choice([0,1,2,40])) for v in w)
    if not is_canonical(w): continue
    s=compress(w)
    if s not in edges: continue
    tested+=1
    for o in (1,-1):
        c=step(w,o)
        if (compress(c),tau2(c)-tau2(w)) not in edges[s]: fails+=1
print('random soundness tests',tested,'fails',fails)
