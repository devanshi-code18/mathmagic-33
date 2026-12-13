# MM33 M1 notes (ranking objective R)

## Status
- Exact optima (CHECKED): K=2 N<=79; K=3 N<=160 (big ints; C++ to 79); K=4 N<=77; K=5 N<=33; K=6 N<=22; K=7 N<=18.
- Friedman R table (K=2..6, N=0..7): all 40 entries equal the optimum.
- M2 (independent code) agrees on all 118 Friedman entries and 21 extension values (K3 N8-12, K4 N8-14, K5 N8-11, K6 N8-12).
- Full table: `results/summary.md`; raw: `results/R_K*.tsv`.

## Structure
1. Upper bound (PROVED): P*(K,N) <= (4/3)^N / K!.
   V(d,r) <= 4^r 2^{A*(d)} by induction: for pair (i,j), let a, b = max agreement over orders with i above j, j above i (A* = max(a,b)).
   Outcome increasing |d_ij|: new A* <= A*+1, factor 1. Outcome decreasing |d_ij|: new A* <= A*, factor 2. Both cases sum to <= 4 * 2^{A*}.
2. Equality iff N <= T(K), T = 1,2,4,6,9,11 for K = 2..7 (CHECKED).
   Equality needs a = b = A* at every node of every path, i.e. from d = 0 every game is between players incomparable in the transitive closure of the results so far. Leaves are then 2^N disjoint nonempty sets of orders, so T(K) <= floor(log2 K!) = 1,2,4,6,9,12. Strict only at K = 7.
3. P*(K,N) is strictly increasing in N for K >= 3 over the whole computed range. K = 2 plateaus at every even N (best-of-(N-1)).
4. Optimal 2nd game after A beats B (types: rematch AB, winner-new AC, loser-new BC, fresh CD; AC and BC are equivalent under reversal):
   - K=3: winner/loser-new for all N <= 79, rematch also at N=4.
   - K=4: star or fresh for N <= 10 (rematch also at N=6); only fresh for 11 <= N <= 77.
   - K=5: only fresh for N = 7 and 10 <= N <= 33.
   - K=6: only fresh for N = 9, 10, 13..22.
   - K=7: only fresh for N = 12, 15..18.
   - Rematch optimal only at (K,N) = (3,4), (4,6), (5,8), (6,11).

## Largest runs (64 threads, shared host)
| K | Nmax | canonical states (D <= Nmax-2) | wall | peak RSS |
|---|---|---|---|---|
| 7 | 18 | 1,206,329,274 | 97 min | 23.4 GB |
| 6 | 22 | 1,437,788,942 | 38 min | 28.5 GB |
| 5 | 33 | 1,214,499,902 | 22 min | 26.2 GB |
| 4 | 77 | 344,198,105 | 9 min | 13.1 GB |

Limits at 32 GiB: K=7 N=19 needs about 4B states, K=6 N=23 about 3B, K=5 N=34 about 1.7B (about 37 GB). K=4 stops at N=77 because 24*3^N exceeds 128 bits.

## Reproduce
`./build.sh` (any g++ >= 9 with OpenMP), then `./rsolve K Nmax threads outdir strategy_maxN`.
Peak memory about 8 B key + 8 B value per canonical state with D <= Nmax-2, plus the r=3 value table.
`python3 src/replay.py results/strat/R_K7_N16.txt` replays a strategy. `python3 src/brute.py K N` is the reduction-free reference.
