import sys
from pwio import load, toPW
R = int(sys.argv[1]); D = load(R)
for N in range(R+1):
    h = toPW(D['F'][((0,0,0), N)])
    b = [float(x) for x in h.bps]
    degs = [x.f.degree() for x in h.bps]
    print(N, 'pieces', len(h.polys), 'min bp %.5f' % min(b) if b else '', 'max bp %.4f' % max(b) if b else '', 'max deg', max(degs) if degs else 0, 'below2:', sum(1 for x in b if x < 2), 'in[2,5]:', sum(1 for x in b if 2 <= x <= 5), '>5:', sum(1 for x in b if x > 5))
