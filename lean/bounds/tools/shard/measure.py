#!/usr/bin/env python3
"""Adaptive sharding of the refutation of f(A_K) >= T (untrusted planning tool).
Top levels: every node expands each non-count-refuted pair into its smaller child (by linear-extension count).
Frontier nodes at depth D become shards; a shard whose search exceeds NODECAP is expanded one more level.
Writes state to OUT.json: internal nodes (with chosen children) and shards (entries, times)."""
import subprocess, sys, json, time
from concurrent.futures import ThreadPoolExecutor, as_completed
K, T, D, NODECAP, TBITS, W, OUT = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
def children(P, t):
    o = subprocess.run(['./gshard', 'children', str(K), str(t), P], capture_output=True, text=True).stdout.split('\n')
    e = int(o[1].split()[1]); res = []
    for l in o[2:]:
        w = l.split()
        if not w: continue
        if w[3] == 'C': res.append((int(w[1]), int(w[2]), 'C')); continue
        x, y = int(w[3]), int(w[4])
        small = (0, w[5], w[6]) if x <= y else (1, w[7], w[8])
        other = (1, w[7], w[8]) if x <= y else (0, w[5], w[6])
        res.append((int(w[1]), int(w[2]), small, other))
    return o[0].split()[1], e, res
def shard(P, t):
    o = subprocess.run(['./gshard', 'shard', str(K), str(t), P, str(TBITS), str(NODECAP), '-'], capture_output=True, text=True)
    txt = o.stdout + o.stderr
    r = {}
    for l in txt.split('\n'):
        w = l.split()
        if not w: continue
        if w[0] == 'RESULT': r['res'] = w[1]; r.update({kv.split('=')[0]: float(kv.split('=')[1]) for kv in w[2:]})
        if w[0] == 'dump_neg:': r['entries'] = int(w[1])
        if w[0] == 'DUMP': r['dumptime'] = float(w[1].split('=')[1])
        if w[0] == 'DUMPABORT': r['res'] = 'DUMPABORT'
    return r
internal, shards, ecount = {}, {}, {}
pool = ThreadPoolExecutor(W)
t0 = time.time()
root = ('0,' * (K - 1) + '0', T)
level = {root}
for d in range(D):
    items = sorted(level); rs = list(pool.map(lambda it: children(*it), items)); nxt = set()
    for (P, t), (cP, e, ch) in zip(items, rs):
        if e < 2 ** t: ecount[f"{P}|{t}"] = e; continue
        internal[f"{P}|{t}"] = ch
        for it in ch:
            if it[2] != 'C': nxt.add((it[2][1], t - 1))
    level = nxt
todo = sorted(level); rounds = 0
while todo:
    rounds += 1
    futs = {pool.submit(shard, P, t): (P, t) for (P, t) in todo}
    big = []
    for f in as_completed(futs):
        P, t = futs[f]; r = f.result(); shards[f"{P}|{t}"] = r
        if r.get('res') in ('BIG', 'DUMPABORT'): big.append((P, t))
        elif r.get('res') == 'TRUE': print('TRUE (unrefuted) shard', P, t, flush=True)
    nxt = set()
    if big:
        rs = list(pool.map(lambda it: children(*it), big))
        for (P, t), (cP, e, ch) in zip(big, rs):
            del shards[f"{P}|{t}"]
            internal[f"{P}|{t}"] = ch
            for it in ch:
                if it[2] != 'C':
                    k = (it[2][1], t - 1)
                    if f"{k[0]}|{k[1]}" not in shards and f"{k[0]}|{k[1]}" not in internal: nxt.add(k)
    ent = sum(r.get('entries', 0) for r in shards.values())
    print(f"round {rounds}: ran {len(todo)}, big {len(big)}, shards {len(shards)}, internal {len(internal)}, entries {ent}, elapsed {time.time()-t0:.0f}s", flush=True)
    json.dump({'internal': internal, 'shards': shards, 'E': ecount}, open(OUT, 'w'))
    todo = sorted(nxt)
