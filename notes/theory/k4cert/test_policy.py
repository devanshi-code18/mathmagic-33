import sys; sys.path.insert(0,'.')
from k4pot import *
T=int(sys.argv[1])
layer={(0,0,0,0,0,0)}; worst=-99; out=[]; worstpsi=-99
for t in range(1,T+1):
    nl=set()
    for w in layer:
        for o in (1,-1): nl.add(step(w,o))
    layer=nl
    g=-99; ps=-99
    for w in layer:
        Ss=gaps(w); u2=(t-Ss[1])//2; us=(t-Ss[0])//2
        g=max(g,t-4*u2); ps=max(ps,t-3*u2-us)
    worst=max(worst,g); worstpsi=max(worstpsi,ps); out.append('%d:%d/%d'%(t,g,ps))
print('states',len(layer),'max G',worst,'max Psi',worstpsi); print(' '.join(out))
print('max coords', [max(w[i] for w in layer) for i in range(6)])
