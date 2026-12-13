#!/usr/bin/env python3
"""Convert a policy file (results/strat/R_K*_N*.txt) to the tree JSON format:
{"K","N","objective":"R","value":"p/q","tree":NODE},
NODE = {"play":[i,j],"win":NODE,"loss":NODE} (win = i beat j) | {"guess":[order best-first]}.
usage: export_json.py policy.txt out.json
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from replay import load

K, N, weight, value, pairs, moves, guesses = load(sys.argv[1])
pidx = {p: n for n, p in enumerate(pairs)}


def node(r, d):
    if r == 0:
        return {"guess": list(guesses[d])}
    i, j = moves[(r, d)]
    p = pidx[(i, j)]
    dw = list(d); dw[p] += 1
    dl = list(d); dl[p] -= 1
    return {"play": [i, j], "win": node(r - 1, tuple(dw)), "loss": node(r - 1, tuple(dl))}


out = {"K": K, "N": N, "objective": "R", "value": str(value), "tree": node(N, tuple([0] * len(pairs)))}
with open(sys.argv[2], 'w') as f:
    json.dump(out, f, separators=(',', ':'))
print(sys.argv[2], K, N, value)
