import sys
def rd(f):
    d={}
    for l in open(f):
        t=l.split(); d[int(t[3])]=list(map(int,t[t.index('F')+1:]))
    return d
a=rd(sys.argv[1]); b=rd(sys.argv[2])
out=[]
for N in sorted(a):
    out.append('%d:%s'%(N,'=' if a[N]==b[N] else 'DIFF'))
print(' '.join(out))
