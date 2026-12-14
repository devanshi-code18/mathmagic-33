# K = 4 p-dependence from the two limits (Q4, phase 3)

Lean ingredients (`lean/liar`, library `MM33Q4`): Theorem A (`successR_lt_of_not_liarSorts`: for p > K! 2^N (1-p),
an optimal strategy corrects e lies whenever some strategy does) and Theorem B (`success_lt_of_c1_lt`: near p = 1/2 an
optimal strategy maximizes c1 = (1/K!) E_fair[N - 2 u_min] = (1/K!) E_fair[max_s S_s]). If no strategy satisfies both
limits' conditions, no strategy is optimal for all p, i.e. the optimum depends on p.

## First-order criterion: obstruction (CHECKED, one program)
For K = 4 and every N <= 32, the maximum of c1 over strategies correcting e_max(N) = floor((N-5)/4) lies EQUALS the
maximum of c1 over all strategies. So some c1-maximizer corrects e_max lies, and Theorems A + B alone cannot force
p-dependence at any N <= 32 (although it holds at N = 20, 22..50 by T5). HYPOTHESIS: this holds for every N.

## Refined criterion (CHECKED, second method next to T5's envelope)
At p -> 1 the optimal strategies maximize the leaf counts by distance lexicographically (Theorem 9, Lean
`MM33P2.thm9_optFirst`): after the e-balls, L1 = #leaves at distance e+1, then L2 = #leaves at distance e+2.
`src/q4_c1lex.cpp N e` computes, exactly (integers, sums over the 2^N leaves of max_s S_s), the largest W = 2^N E[max S]
over e-correcting strategies that lexicographically maximize (L1, L2), and the unconstrained maximum W*. If W < W*, every
strategy optimal near p = 1 is suboptimal near p = 1/2: the optimum depends on p.

| N | e | L1 | L2 | W (lex near 1) | W* - W |
|---|---|---|---|---|---|
| 5..19 | | | | = W* | 0 |
| 20 | 3 | 116256 | 356488 | 9630928 | 176 |
| 21 | 4 | 483552 | 984896 | 19737440 | 0 |
| 22 | 4 | 630864 | 1627240 | 40440128 | 2112 |
| 23 | 4 | 807384 | 2355576 | 82733328 | 480 |
| 24 | 4 | 1020072 | 3207928 | 169103552 | 13168 |
| 25 | 5 | 4244448 | 10865416 | 345376112 | 5072 |
| 26 | 5 | 5524240 | 15505632 | 704626016 | 105632 |
| 27 | 5 | 7104048 | 21214880 | 1436873200 | 34368 |
| 28 | 5 | 9041736 | 28388424 | 2927606016 | 190896 |
| 29 | 6 | 37451888 | 101865152 | 5960501200 | 340336 |
| 30 | 6 | 48857800 | 140053928 | 12129495040 | 1502992 |
| 31 | 6 | 63109608 | 189200928 | 24666042160 | 839280 |
| 32 | 6 | 80780520 | 252404216 | 50143029184 | 2559200 |

The gap is positive exactly at N = 20 and 22..32, zero at N <= 19 and N = 21: the same pattern as T5's envelope
computation (uniform at 1..19, 21; p-dependent at 20, 22..50). So p-dependence for K = 4, N = 20, 22..32 is now CHECKED
by two independent methods.

## All N: what is missing
A proof for every N >= 22 along this route needs an asymptotic separation: an upper bound on c1 over strategies that
maximize L1 (or (L1, L2)) among e_max-correcting strategies, below a lower bound on max c1. Both grow slowly
(E[max_s S_s] = 9.18 at N = 20, 10.91 at N = 28); the relative gaps are small (2e-5 to 1.5e-4) and oscillate with
N mod 4, so a crude constant-factor argument cannot close it. Not proved.

Build: `g++ -O2 -std=c++17 -o q4_c1lex src/q4_c1lex.cpp`; run `q4_c1lex N floor((N-5)/4)` (N = 32: about 2 GB, minutes).
