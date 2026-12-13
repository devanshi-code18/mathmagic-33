# Referee summary (T3, Math Magic #33)
- W forest theorem and R adjacent-min-margin theorem: proofs checked line by line; pathwise lemmas verified on all paths
  (exhaustive R: K=3 N=18, K=4 N=14, K=5 N=12, both tie rules, all starts; W: K=3 N=18, K=4 N=16, K=5 N=15) and on
  ~250k random/adversarial paths K=3..6, N<=800. No violation; scores attain the bounds a(L-1) (R, K=3) and a(K-2) (W).
- Exact policy errors match T3 RESULTS.tsv (R: K=3 N=60, K=4 N=38, K=5 N=20/30/40). R policy = optimal at K=3 (N<=160),
  within 3.0% of optimal at K=4 N=77, 2.2% at K=5 N=33 (M1 tables). W forest within 11-22% of optimal (M3).
- Large N (long double, rigorous pruning bracket): log(err)+N*C_{1/K} -> constant for W (K=4,5); for R its local
  slope*N (effective degree) peaks (~1.4 at K=4, ~1.9 at K=5 p=0.9) then declines: polynomial prefactor, no exponent deficit.
- Liar: R policy min upsets on error = ceil((N-L+1)/K) exactly (K=3 e<=6, K=4 e<=4 both ties, K=5 e<=3).
  Hard-first certificates K=3..8 re-verified with own Python (K<=7) and C++ (K<=8) verifiers: identical reachable sets
  2/7/46/890/29062/1937327, all inequalities hold, max label S(K). Concrete all-path check t-K*u2<=S(K)-1 to T=100/57/36 (K=4/5/6).
