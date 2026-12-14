# g(17): why the exact value is not proved

What is proved in Lean: 47 ≤ g(17) ≤ 48 (`g17_bounds`, `lean/bounds`).

To prove g(17) = 47 one must refute g(17) ≥ 48 with a checked certificate. The exhaustive search that refutes it (T4's `gpar3 17 340 48`, run twice with different seeds and once more as an independent check) returns "g(17) ≥ 48 is false". It stores about 1.36 × 10^9 distinct poset classes:

| run | distinct classes stored |
|---|---|
| seed 1 | 1,359,290,890 |
| seed 2 | 1,359,293,376 |
| re-run (128 threads, 490 s, 22.6 GB) | 1,356,902,560 (plus 7,790,332 evictions) |

The memo key is an exact isomorphism-class canonical form: on every naturally labelled poset with n ≤ 8 points the number of distinct keys equals the number of unlabelled posets (1, 2, 5, 16, 63, 318, 2045, 16999), and 200,000 random relabellings at n = 17 gave no mismatch. The certificate format already stores only canonical representatives, each child witnessed by (pair, side, entry, relabelling), so counting symmetric cases once gives no further reduction.

Projected cost of a Lean certificate for g(17) < 48:

- about 1.2–1.4 × 10^9 entries, about 0.7–0.8 TB;
- at the measured 8 ms per entry of the verified checker (K = 16), at least 3,000 CPU-hours;
- about 48 GB of memory per checking process for the information table alone.

So the search result "g(17) = 47" is computed (by one exhaustive search, reproduced) but not proved in Lean.
