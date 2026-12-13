# Referee verdict: T3 all-K error exponent + liar results 2026-12-13)

W forest strategy: SOUND. 1 - P <= (N+1)·4^L·rho^((K-2)/K)·e^(-N·C_{1/K}), L = C(K,2), rho = p/q.
R adjacent min-margin strategy: SOUND (covers W too).
- (i) exact exponential moment e^(-N·C_a) for any fixed schedule (tilt depends only on game number and pair; pair predictable; C_a = C_{1-a}).
- (ii) union bound: <= L-1 marks => <= L intervals => <= [1 + L·N(N+1)/2]^L schedules; score inequality is a fixed property of (path, schedule).
- (iv) <= K-2 marks per block; witness intervals on the same pair never overlap.
- Cosmetic: converse constant 1/[K!(K-1)] off by a factor of 2 under one reading; exponent unaffected.
Own checks (no T3 code): path lemmas exhaustive R K=3/4/5 N<=18/14/12, W K=3/4/5 N<=18/16/15; ~300k sampled paths K=3..6, N<=800; zero violations, bounds attained. Exact errors match T3's RESULTS.tsv. R = optimum at K=3 (N<=160), within 3.0% at K=4 N=77, 2.2% at K=5 N=33.
Large N: error·e^(N·C_{1/K}) levels off for W (K=4 N=1300; K=5); R prefactor degree ~1.4 (K=4), ~1.9 (K=5): polynomial, not a smaller exponent. The 0.041 fit at K=4 is slow convergence (local rate C - d/N with d ~ 1).
Liar: corollary K·e + C(K,2) for the simple policy SOUND and exactly sharp; lower bound K·e + S(K) SOUND; sign-mask abstraction SOUND (over-approximates); certificates K=3..8 reproduced with own Python (K<=7) and C++ (K<=8) verifiers (2/7/46/890/29,062/1,937,327 masks), max label S(K); direct path check to N = 100/57/36 at K=4/5/6. => N_K(e) = K·e + S(K) for every e and K <= 8. Analytic bound K·e + C(K,2) - ceil((K-3)/2) SOUND.
Novelty: no prior all-K exponent statement found (search not exhaustive).
Scripts/logs: artifact 1644156630222666.
