"""Hand-written strategies from Friedman's descriptions -> evaluator."""
import json, sys
sys.path.insert(0, '.')
from evaluate import evaluate
# R K=3 N=2: A vs B, A vs C
s1 = {"K":3,"N":2,"objective":"R","policy":{"":["A","B"],"A>B":["A","C"],"B>A":["A","C"]}}
# W K=4 N=3: knockout
pol = {"":[0,1]}
for a in ("0>1","1>0"):
    pol[a] = [2,3]
    for b in ("2>3","3>2"):
        pol[a+" "+b] = [int(a[0]), int(b[0])]
s2 = {"K":4,"N":3,"objective":"W","policy":pol}
# W K=2 N=3 best of 3 (third game always played)
s3 = {"K":2,"N":3,"objective":"W","policy":{"":[0,1],"0>1":[0,1],"1>0":[0,1],"0>1 0>1":[0,1],"0>1 1>0":[0,1],"1>0 0>1":[0,1],"1>0 1>0":[0,1]}}
# W K=3 N=2: A vs B, winner vs C, explicit guesses = winner of 2nd game
s4 = {"K":3,"N":2,"objective":"W","tree":{"play":[0,1],
  "win":{"play":[0,2],"win":{"guess":0},"loss":{"guess":2}},
  "loss":{"play":[1,2],"win":{"guess":1},"loss":{"guess":2}}}}
for s, exp in ((s1,"8/27"),(s2,"4/9"),(s3,"20/27"),(s4,"14/27")):
    v, st = evaluate(s)
    print(s["objective"], s["K"], s["N"], v, "expected", exp, "OK" if str(v)==exp else "MISMATCH")
