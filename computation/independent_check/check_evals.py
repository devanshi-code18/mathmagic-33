"""Compare evaluator results of exported trees (out/evaluations.jsonl) with DP optima."""
import glob
import json

dp = {}
for f in glob.glob("out/*.jsonl"):
    if "evaluations" in f:
        continue
    for line in open(f):
        try:
            r = json.loads(line)
        except Exception:
            continue
        if "value" in r and "obj" in r:
            dp[(r["obj"], r["K"], r["N"])] = r["value"]
ok = bad = 0
for line in open("out/evaluations.jsonl"):
    e = json.loads(line)
    k = (e["objective"], e["K"], e["N"])
    if dp.get(k) == e["value"]:
        ok += 1
    else:
        bad += 1
        print("MISMATCH", k, "tree", e["value"], "dp", dp.get(k))
print(f"evaluated trees equal to DP optimum: {ok}, mismatches: {bad}")
