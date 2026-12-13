# compare the per-budget maxima (mode 3 tail vectors) with the tail sums of the p->1 lexicographic optimum
import sys
def rd(f):
    d={}
    for l in open(f):
        t=l.split(); d[int(t[3])]=list(map(int,t[t.index('F')+1:]))
    return d
T=rd(sys.argv[1]); F=rd(sys.argv[2]); out=[]
for N in sorted(T):
    if N not in F: continue
    f=F[N]; tail=[sum(f[i:]) for i in range(len(f))]
    out.append('%d:%s'%(N,'SD' if tail==T[N] else 'no'))
print(' '.join(out))
