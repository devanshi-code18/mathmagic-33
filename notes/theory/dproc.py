import json
from collections import defaultdict
def srt(v): return tuple(sorted((abs(t) for t in v),reverse=True))
def ch(m):
    x,y,z=m
    if x>y: return [(srt((x+1,y-1,z-1)),0),(srt((x-1,y+1,z+1)),1)]
    return [(srt((x+1,x-1,z-1)),0),(srt((x+1,x-1,z+1)),0)]
def run(Nmax):
    dist={(0,0,0):{0:1}}; out=[{0:1}]
    for N in range(1,Nmax+1):
        nd=defaultdict(lambda: defaultdict(int))
        for st,cs in dist.items():
            for c,inc in ch(st):
                for u,k in cs.items(): nd[c][u+inc]+=k
        dist=nd
        tot=defaultdict(int)
        for st,cs in dist.items():
            for u,k in cs.items(): tot[u]+=k
        out.append(dict(tot))
    return out,dist
if __name__=='__main__':
    res=json.load(open('k3R_coef_240.json'))
    out,dist=run(120)
    bad=[N for N in range(121) if out[N]!={int(k):v for k,v in res[N].items()}]
    print('D-process mismatches',bad[:10],'states',len(dist))
