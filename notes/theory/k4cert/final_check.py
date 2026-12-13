import sys, pickle; sys.path.insert(0,'.')
from k4pot import *
edges,Phi,s0,C=pickle.load(open('abstract_C3.pkl','rb'))
exec(open('abstract.py').read().split("def concretizations")[0].split("C=int(sys.argv[1]) if len(sys.argv)>1 else 4")[1])
# (a) all abstract states nonnegative
print('min entry over abstract states', min(min(s) for s in edges))
# (b) potential inequality on concrete reachable states up to depth T
T=int(sys.argv[1])
layer={(0,0,0,0,0,0)}; viol=0; worst=-99
for t in range(1,T+1):
    nl=set()
    for w in layer:
        f=tau2(w)+Phi[compress(w)]
        for o in (1,-1):
            c=step(w,o); fc=tau2(c)+Phi[compress(c)]
            if fc>f+2: viol+=1
            nl.add(c)
    layer=nl
    for w in layer:
        Ss=gaps(w); u2=(t-Ss[1])//2; us=(t-Ss[0])//2; worst=max(worst,t-3*u2-us)
print('depth',T,'potential violations',viol,'max t-3u2-u*',worst)
