# M2: independent exact verifier, Math Magic #33

Python 3.12 + numpy. Exact integers only (float64 used only inside BLAS for
integer marginals < 2^52, checked at runtime).

## Model (direct Bayes, no net-result reduction)
State = full game-count matrix c (c[i][j] = games i beat j). For true order s,
P(history | s) = 2^{a_s(c)} / 3^n with a_s(c) = sum of c[i][j] over i above j in s.
F(c, r) = max over schedules of r more games of sum over 2^r outcome sequences of
leaf(c + h); leaf_R = max_s 2^{a_s}; leaf_W = max_x sum_{s: top x} 2^{a_s}.
Optimum = F(0, N) / (K! 3^N). Memo key = canonical c under S_K (refined player
colouring, then lexicographic minimum over colour-respecting relabellings); R also
quotients by transpose (order reversal), not used for W.

## Files
- `rtrunc.py`: R engine over truncated posteriors (orders within r of the max, r = games
  left; closed forms for the last 1 and 2 games), canonical under relabelling + reversal.
- `wpost.py`: W engine over normalised posterior exponent vectors (exact integer marginals).
- `dagreplay.py`: exact replay of (n, d)-keyed DAG policies (M3 format).
- `poset_check.py`: g(K) by poset DP (finding F2/F3).  `report.py`: agreement tables.
- `snaprun.sh`: runs from a frozen copy of the committed code.
- `core.py`: memoised recursive DP (reference engine), `brute.py`: naive full tree
  search with Fractions (tiny cases), `fast.py`: parallel level-synchronous engine
  (canonical forward levels + exact vectorised bottom 3 levels: W via block
  marginals S_x, T_xp, U_xpq; R via masked maxima).
- `evaluate.py`: exact evaluator for strategy files (per true order probability
  propagation, independent of the DP). `export.py`: optimal tree from the DP.
- `friedman.py`: Friedman's values. `tables.py`: collation + comparison.
- `out/*.jsonl`: raw results.  `strategies/`: exported optimal trees.

## Reproduce
    python3 fast.py W 7 0 12 --vl 2 --procs 32      # W, K=7, N=0..12
    python3 fast.py R 6 0 12 --procs 16
    python3 run.py W 5 0 12                          # reference engine
    python3 brute.py R 3,4 4,3                       # naive check
    python3 export.py R 4 7 s.json --letters && python3 evaluate.py s.json

## Cross-checks done
- core.py vs brute.py: R and W, K<=5 small N (all equal).
- fast.py vs core.py: K=3..5, vl=1,2,3 (all equal); fast.py --nosym (no symmetry) equal.
- export -> evaluate round trip equals DP value; hand-coded Friedman strategies evaluate
  to Friedman's values.

## Strategy file format (for replaying other agents' strategies)
    {"K": 4, "N": 6, "objective": "R" | "W", "tree": NODE}   or  "policy": {HISTORY: ACTION}
    NODE   := {"play": [i, j], "win": NODE, "loss": NODE}     win = i beat j
            | {"guess": [o_0..o_{K-1}]} (R, best first) | {"guess": x} (W) | {} (Bayes-optimal guess)
    HISTORY:= "" (root) or games in order "w>l" separated by spaces, e.g. "0>1 2>0"
    ACTION := [i, j] | {"guess": ...} | {}
Players 0..K-1 or letters A.. . Every leaf must be at depth N unless --allow-short.
