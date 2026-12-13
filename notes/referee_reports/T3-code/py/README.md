# Referee checks of T3 (Math Magic #33): error-exponent upper bounds and liar sorting
Own implementations (no T3 code used).
- policies.py: R (adjacent min-margin) and W (forest) policies; exact big-int DP; float DP.
- verify_paths.py / verify_mix.py: pathwise checks of the R excursion lemma and W forest lemma
  (exhaustive small N, random and adversarial phase sampling up to N=800, K=3..6).
- liar_rpolicy.py: exhaustive liar adversary for the R policy (min upsets on an error path vs ceil((N-L+1)/K)).
- liar_verify.py: own verifier of hard-first sign-mask certificates (K=3..7); liar_concrete.py: end-to-end
  concrete check max t-K*u2 <= S(K)-1 over all outcome paths.
- (fbsource node) dp.cpp: long-double DP with rigorous pruning bracket; liarcert.cpp: C++ certificate verifier (K<=8).
