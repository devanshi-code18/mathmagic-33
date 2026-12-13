import sys, itertools
K=int(sys.argv[1]); T=int(sys.argv[2])
exec(open('gbound.py').read().split("layer={tuple([0]*P)}")[0].split("K=int(sys.argv[1]); T=int(sys.argv[2]); tb=sys.argv[3] if len(sys.argv)>3 else 'first'")[1])
def gapinfo(d):
    Ss=sorted(Svals(d),reverse=True); return Ss[0], (Ss[0]-Ss[1])//2
layer={(tuple([0]*P),0)}
for t in range(1,T+1):
    nl=set()
    for d,Ms in layer:
        e=moves(d)[0]
        for s in (1,-1):
            d1=list(d); d1[e]+=s; d1=tuple(d1)
            Sst,m=gapinfo(d1); nl.add((d1,max(Ms,m)))
    layer=nl
    w=max(gapinfo(d)[0]-gapinfo(d)[1]-(K-2)*(Ms+1) for d,Ms in layer)
    print('t',t,'states',len(layer),'max S*-m-(K-2)(M*+1)',w,flush=True)
