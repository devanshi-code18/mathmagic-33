# evaluate the N=20 root candidate set of kenv at several ratios a:b (U = sum F[i] a^i b^(N-i))
import sys
N=int(sys.argv[2]); f=sys.argv[1]
for line in open(f):
    t=line.split('|'); h=t[0].split()
    if int(h[3])!=N: continue
    polys=[list(map(int,x.split())) for x in t[1:]]
U=lambda F,a,b: sum(c*a**i*b**(N-i) for i,c in enumerate(F))
for a,b in [(2,1),(9,2),(9,1)]:
    vals=[U(F,a,b) for F in polys]; m=max(vals)
    print('%d:%d max %d argmax %s' % (a,b,m,[i for i,v in enumerate(vals) if v==m]), 'c0', vals[0], 'c16', vals[16], 'c24', vals[24])
