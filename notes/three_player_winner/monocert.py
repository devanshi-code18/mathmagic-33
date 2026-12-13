# Certificate for: P_W(3,N+1) > P_W(3,N) for all N >= 0 and all p in (1/2,1).
# T = states d (|d_e| <= D) with  x * R_2 > R_1  for ALL x = p/q > 1 (R_1 >= R_2 the top two P(best)).
# Greatest subset S of T such that from every d in S and every game, some outcome stays in S.
# If (0,0,0) in S: any N-game strategy has a leaf in S (choose that outcome at every game), where one more game is worth
# p(R_a+R_b) > R_a (Theorem 2), so the (N+1)-game value is strictly larger.
import sys, itertools
import flint
from pw import PW, pw_max_argmax, roots_in, rational_between, peval, X
from w3 import ORDERS, S
D = int(sys.argv[1])
def Zp(d):
    M = sum(map(abs, d)); Z = [flint.fmpz_poly([0]) for _ in range(3)]
    for s in ORDERS: Z[s[0]] += X**((M + S(d, s))//2)
    return Z
def positive_on_1_inf(h):
    ends = [None] + h.bps + [None]
    for i, p in enumerate(h.polys):
        a, b = ends[i], ends[i+1]
        if p.is_zero() or roots_in(p, a, b) or peval(p, rational_between(a, b)) <= 0: return False
    return True
def good(d):
    Z = Zp(d)
    for x in range(3):
        ys = [y for y in range(3) if y != x]
        h, _ = pw_max_argmax([PW.const(X*Z[y] - Z[x]) for y in ys])
        if not positive_on_1_inf(h): return False
    return True
box = [d for d in itertools.product(range(-D, D+1), repeat=3)]
T = {d for d in box if good(d)}
print('|box| =', len(box), '|T| =', len(T), flush=True)
Sset = set(T)
while True:
    rem = set()
    for d in Sset:
        for e in range(3):
            ok = False
            for sg in (1, -1):
                d1 = list(d); d1[e] += sg
                if tuple(d1) in Sset: ok = True
            if not ok: rem.add(d); break
    if not rem: break
    Sset -= rem
print('|S| =', len(Sset), '(0,0,0) in S:', (0,0,0) in Sset)
print('S sample:', sorted(Sset, key=lambda d: sum(map(abs,d)))[:40])
from w3 import canon
classes = sorted({canon(d) for d in Sset}, key=lambda d: (sum(map(abs, d)), d))
print('canonical classes of S:', len(classes), classes)
# closure witness per class and game
names = ['AB','AC','BC']
for d in classes:
    w = []
    for e in range(3):
        for sg in (1, -1):
            d1 = list(d); d1[e] += sg
            if tuple(d1) in Sset: w.append(f"{names[e]}{'+' if sg==1 else '-'}->{canon(tuple(d1))}"); break
    print(d, ' ; '.join(w))
