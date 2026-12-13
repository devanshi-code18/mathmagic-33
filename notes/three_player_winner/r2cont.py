# continuous test of the two-games-left claim: leader vs runner-up optimal for arbitrary duel posteriors in (0,1)^3
import random
def W1(v):
    v = sorted(v, reverse=True); return max(v[0], P*(v[0]+v[1]))
def val(pi, game):
    # pi: dict pair->P(first beats second); players 0,1,2
    def pp(i,j): return pi[(i,j)] if (i,j) in pi else 1-pi[(j,i)]
    R = [pp(0,1)*pp(0,2), pp(1,0)*pp(1,2), pp(2,0)*pp(2,1)]
    i, j = game; z = 3 - i - j; u = pp(i,j)
    m1 = P*u + (1-P)*(1-u); m2 = 1 - m1
    c1 = [0]*3; c2 = [0]*3
    c1[i] = P*R[i]; c1[j] = (1-P)*R[j]; c1[z] = m1*R[z]
    c2[i] = (1-P)*R[i]; c2[j] = P*R[j]; c2[z] = m2*R[z]
    return W1(c1) + W1(c2), R
random.seed(3); bad = 0
for t in range(200000):
    P = random.uniform(0.5, 1)
    pi = {(0,1): random.random(), (0,2): random.random(), (1,2): random.random()}
    vals = {}
    for g in [(0,1),(0,2),(1,2)]:
        vals[g], R = val(pi, g)
    o = sorted(range(3), key=lambda x: -R[x])
    l2 = tuple(sorted(o[:2]))
    if vals[l2] < max(vals.values()) - 1e-12:
        bad += 1
        if bad < 5: print('counterexample', P, pi, R, vals)
print('bad', bad)
