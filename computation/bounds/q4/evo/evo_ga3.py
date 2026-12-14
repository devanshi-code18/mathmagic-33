#!/usr/bin/env python3
"""evo_ga.py K N GENS POP WORKERS OUTDIR [EVO_BIN] [TIMEOUT]
Evolution loop over move-ordering programs for VB-attaining ranking trees. Genome = (R0, BEAMTOP, BEAMW, weights[12],
seed). Score = failed leaf mass / 2^N from the exact evaluator (`evo`); 0 = VB-attaining tree (written to OUTDIR)."""
import json, os, random, subprocess, sys, time, glob
import numpy as np
from concurrent.futures import ThreadPoolExecutor
K, N, GENS, POP, WORKERS, OUT = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
EVO = sys.argv[7] if len(sys.argv) > 7 else '/tmp/q4/bin/evo'
TMO = int(sys.argv[8]) if len(sys.argv) > 8 else 900
NF = 12
os.makedirs(OUT, exist_ok=True)
LOG = open(os.path.join(OUT, 'log.jsonl'), 'a')
rng = random.Random(int(time.time()))

def rand_genome():
    w = [0.0] * NF
    w[0] = 1.0
    for k in range(1, NF):
        if rng.random() < 0.35: w[k] = rng.gauss(0, 0.5)
    return {'R0': rng.choice([3, 4, 5, 5, 6]), 'BT': rng.choice([0, 0, 1, 2, 3]), 'BW': rng.choice([1, 2, 2, 3]),
            'w': w, 'seed': rng.randrange(1, 10**9) if rng.random() < 0.5 else 0,
            'REP': rng.choice([1, 2, 2, 3, 4]), 'REPB': rng.choice([10000, 100000, 100000, 1000000])}

def mutate(g):
    h = json.loads(json.dumps(g))
    for k in range(NF):
        if rng.random() < 0.3: h['w'][k] += rng.gauss(0, 0.3)
        if rng.random() < 0.05: h['w'][k] = 0.0
    if rng.random() < 0.2: h['R0'] = max(3, min(9, h['R0'] + rng.choice([-1, 1])))
    if rng.random() < 0.2: h['REP'] = max(0, min(6, h.get('REP', 2) + rng.choice([-1, 1])))
    if rng.random() < 0.15: h['REPB'] = rng.choice([10000, 100000, 300000, 1000000])
    if rng.random() < 0.2: h['BT'] = max(0, min(5, h['BT'] + rng.choice([-1, 1])))
    if rng.random() < 0.2: h['BW'] = max(1, min(4, h['BW'] + rng.choice([-1, 1])))
    if rng.random() < 0.5: h['seed'] = rng.randrange(1, 10**9)
    return h

def cross(a, b):
    h = json.loads(json.dumps(a))
    for k in range(NF):
        if rng.random() < 0.5: h['w'][k] = b['w'][k]
    for f in ('R0', 'BT', 'BW', 'REP', 'REPB'):
        if rng.random() < 0.5: h[f] = b[f]
    return h

def evaluate(g, dump=None):
    args = [EVO, str(K), str(N), str(g['R0']), str(g['BT']), str(g['BW'])] + ['%.6g' % x for x in g['w']] + [str(g['seed'])]
    if dump: args.append(dump)
    t0 = time.time()
    try:
        tag = '%d_%d' % (os.getpid(), random.randrange(1 << 30))
        env = dict(os.environ, EVO_REP=str(g.get('REP', 0)), EVO_REPB=str(g.get('REPB', 100000)),
                   EVO_MEMO_IN=MEMO, EVO_MEMO_OUT=os.path.join(OUT, 'mo_%s.bin' % tag))
        out = subprocess.run(args, capture_output=True, text=True, timeout=TMO, env=env).stdout
    except subprocess.TimeoutExpired:
        return 2.0, 'timeout', time.time() - t0
    sc = 2.0; line = ''
    for l in out.splitlines():
        if l.startswith('SCORE'): sc = float(l.split()[1]); line = l
        if l.startswith('TREE'): line += ' | ' + l
    return sc, line, time.time() - t0

KL = K * (K - 1) // 2 + 1
MEMO = os.path.join(OUT, 'memo.bin')
SEEDMEMO = os.environ.get('SEEDMEMO')
def merge():
    files = glob.glob(os.path.join(OUT, 'mo_*.bin')) + ([MEMO] if os.path.exists(MEMO) else []) + ([SEEDMEMO] if SEEDMEMO and not os.path.exists(MEMO) else [])
    arrs = []
    for f in files:
        b = np.fromfile(f, dtype=np.uint8)
        if b.size: arrs.append(b.reshape(-1, KL + 2))
    if not arrs: return 0
    A = np.concatenate(arrs)
    keys = np.ascontiguousarray(A[:, :KL]).view(np.dtype((np.void, KL))).ravel()
    _, idx = np.unique(keys, return_index=True)
    A[idx].tofile(MEMO + '.tmp'); os.replace(MEMO + '.tmp', MEMO)
    for f in files:
        if os.path.basename(f).startswith('mo_'): os.remove(f)
    return len(idx)
print('memo entries', merge(), flush=True)
pop = [rand_genome() for _ in range(POP)]
SEEDLOG = os.environ.get('SEEDLOG')
if SEEDLOG:
    LL = sorted((json.loads(l) for l in open(SEEDLOG)), key=lambda x: x['score'])
    for i, x in enumerate(LL[:POP // 4]): pop[i + 1] = x['g']
pop[0] = {'R0': 5, 'BT': 0, 'BW': 2, 'w': [1.0, 0.18, 0, 0, 0, 0, 0.24, 0, 0.28, 0, 0.49, 0], 'seed': 12345, 'REP': 2, 'REPB': 100000}
best = (9.0, None)
for gen in range(GENS):
    with ThreadPoolExecutor(WORKERS) as ex:
        res = list(ex.map(evaluate, pop))
    scored = []
    for g, (sc, line, dt) in zip(pop, res):
        LOG.write(json.dumps({'gen': gen, 'score': sc, 'g': g, 'line': line, 'sec': round(dt, 1)}) + '\n'); LOG.flush()
        scored.append((sc, g))
        if sc < best[0]:
            best = (sc, g)
            open(os.path.join(OUT, 'best.txt'), 'w').write(json.dumps({'gen': gen, 'score': sc, 'g': g, 'line': line}) + '\n')
        if sc == 0.0:
            fn = os.path.join(OUT, 'TREE_R_%d_%d.dat' % (K, N))
            sc2, line2, _ = evaluate(g, fn)
            open(os.path.join(OUT, 'FOUND'), 'w').write(json.dumps({'g': g, 'line': line2}) + '\n')
            print('FOUND', line2, flush=True); sys.exit(0)
    print('memo entries', merge(), flush=True)
    scored.sort(key=lambda x: x[0])
    print('gen %d best %.6f median %.6f' % (gen, scored[0][0], scored[len(scored) // 2][0]), flush=True)
    elite = [g for _, g in scored[:max(2, POP // 4)]]
    nxt = elite[:]
    while len(nxt) < POP:
        r = rng.random()
        if r < 0.15: nxt.append(rand_genome())
        elif r < 0.45: nxt.append(mutate(cross(rng.choice(elite), rng.choice(elite))))
        else: nxt.append(mutate(rng.choice(elite)))
    pop = nxt
