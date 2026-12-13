"""Adversarial-ish sampler: phases with a random set of 'attacked' pairs (truth prob lo) and others (truth prob hi).
Produces error paths with large margins, late flips, multiple blocks. Checks the R and W lemmas on each path."""
import sys, random, itertools
from math import comb
from policies import make_idx, r_choose, w_options, w_apply, pairs
from verify_paths import r_check, w_check

def gen_phases(rng, K, N):
    L = comb(K, 2); ph = []; t = 0
    cuts = sorted(rng.sample(range(1, N), rng.randint(0, 4))) + [N]
    for c in cuts:
        att = set(rng.sample(range(L), rng.randint(0, min(3, L))))
        lo = rng.choice((0.0, 0.1, 0.25, 0.4)); hi = rng.choice((0.6, 0.75, 0.9, 1.0))
        ph.append((c, att, lo, hi))
    return ph

def prob_at(ph, t, e):
    for c, att, lo, hi in ph:
        if t < c:
            return lo if e in att else hi
    return 0.5

K = int(sys.argv[1]); N = int(sys.argv[2]); S = int(sys.argv[3]); seed = int(sys.argv[4])
rng = random.Random(seed); idx = make_idx(K); L = comb(K, 2); P = pairs(K); pid = {pr: i for i, pr in enumerate(P)}
perms = list(itertools.permutations(range(K)))
sR = {'paths': 0, 'err': 0, 'maxmarks': 0, 'maxscore': -10**9, 'nint': 0}
sW = {'paths': 0, 'err': 0, 'maxmarks': 0, 'maxscore': -10**9, 'nint': 0}
for s in range(S):
    ph = gen_phases(rng, K, N); tie = rng.choice(('left', 'right'))
    # R path
    pi = perms[rng.randrange(len(perms))]; x = (0,) * L; hist = [(pi, x)]; games = []
    for t in range(N):
        mg, k = r_choose(pi, x, idx, tie); A, B = pi[k], pi[k + 1]; e = idx[A][B]
        Z = 1 if rng.random() < prob_at(ph, t, e) else -1
        xl = list(x); xl[e] += Z; x = tuple(xl)
        winner = min(A, B) if Z == 1 else max(A, B)
        if mg == 0 and winner == B:
            l = list(pi); l[k], l[k + 1] = l[k + 1], l[k]; pi = tuple(l)
        hist.append((pi, x)); games.append((e, mg, k, Z))
    sR['paths'] += 1; r_check(K, hist, games, idx, sR)
    # W path
    edges = (); wh = [edges]; wg = []
    for t in range(N):
        opts = w_options(K, edges); opt = opts[rng.randrange(len(opts))]; (u, v) = opt[0]
        e = pid[(min(u, v), max(u, v))]
        Z = 1 if rng.random() < prob_at(ph, t, e) else -1
        winner = min(u, v) if Z == 1 else max(u, v)
        edges = w_apply(edges, opt, winner); wh.append(edges); wg.append(((min(u, v), max(u, v)), Z))
    sW['paths'] += 1; w_check(K, wh, wg, sW)
print('mix', K, N, S, seed, 'R', sR, 'W', sW, flush=True)
