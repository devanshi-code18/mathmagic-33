#!/usr/bin/env python3
"""Cost-balanced part boundaries from a 1/step sample of per-line costs (visits items per sample line).
Usage: balance.py costfile step N nparts -> prints parts list [(off,len),...]"""
import sys
costf, step, N, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
c = [int(a) + 200 * int(b) for a, b in (l.split() for l in open(costf))]
# sample line k corresponds to entry index k*step (entries 0-based)
tot = sum(c)
bounds = [0]
acc = 0; j = 1
for k, v in enumerate(c):
    acc += v
    while j < n and acc >= tot * j / n:
        bounds.append(min(N, (k + 1) * step)); j += 1
while len(bounds) < n: bounds.append(N)
bounds.append(N)
parts = [(bounds[i], bounds[i+1] - bounds[i]) for i in range(n)]
assert all(l > 0 for _, l in parts) and sum(l for _, l in parts) == N
print(parts)
