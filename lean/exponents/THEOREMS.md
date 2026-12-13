# Math Magic 33: verified ranking and winner error exponents

Lean v4.36.0; Mathlib v4.36.0, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Lake manifest pins transitive dependencies. Run `./reproduce.sh` from this Lean project (or `bash lean/exponents/reproduce.sh` from the repository root). `AXIOMS.txt` records Lean's axiom dependencies for every exported theorem and lemma; no new axioms or compiled evaluation are used.

- `LE.error_eq_one_sub_success` (`LE/Finite.lean`): finite path error is one minus uniform-prior success.
- `LE.Tree.exp_score_moment` (`LE/Finite.lean`), `LE.tournament_tilt_moment` (`LE/Tilt.lean`): exact finite exponential moment for a fixed schedule under an adaptive comparison tree. The schedule may depend on the query and time, but is fixed before taking the expectation.
- `LE.conditionalError_le_of_tilt_cover` (`LE/Tilt.lean`): if every error path has a witness among a finite family, with weighted score at most B, the error bound is the family's cardinality times `exp(log(p/(1-p))*B - N*C_a(p))`.  The concrete covering lemmas are discharged in `LE/ForestProof.lean` and `LE/RankingProof.lean`.
- `LE.Tree.centered_score_secondMoment`, `LE.Tree.abs_expect_le_sqrt` (`LE/Concentration.lean`): unit conditional variances give second moment at most N and first absolute moment at most sqrt(N+1), by finite sums.
- `LE.Tree.exp_expect_le` (`LE/Concentration.lean`): finite Jensen inequality for the exponential under an adaptive comparison tree.

## explower: the universal finite converse

`LE.shared_ranking_error_lower` and `LE.shared_winner_error_lower` (`LE/Shared.lean`, kernel proofs): for every `K ≥ 2`, exact horizon `N ≥ 0`, `1/2 ≤ p < 1`, and deterministic adaptive ranking/winner strategy in `NoisyTournament.Strategy`, respectively,

    1 - success ≥ exp(-N*C_(1/K)(p) - log(p/(1-p))*(1 + K*sqrt(N+1))) / K!.

Both `#print axioms` lines list `[propext, Classical.choice, Quot.sound]`. The proof uses a two-phase change of measure in `LE/ConverseCore.lean`; Jensen and the elementary second moment yield an explicit square-root remainder without a tail inequality. The shared definitions are from artifact 1193356093368443; the vendored file only adds Lean module directives to remove the build warning. The bridge accounts for query orientation and proves equality of success in both formulations.

## expupperW: the directed-forest winner policy

`LE.Forest.winner_error_upper` (`LE/ForestProof.lean`, kernel proof): for each `K ≥ 2`, exact horizon `N ≥ 0`, and real `1/2 ≤ p < 1`, the shared-model strategy `LE.Forest.winner hK N` has

    1 - successW ≤ (N+1) 4^L exp(log(p/(1-p))*(K-2)/K) exp(-N*C_(1/K)(p)),

where `L = Fintype.card (LE.Pair K)` is the number of unordered pairs. `LE.Forest.winner_conditional_upper` proves the same bound conditioned on each true order. Both print `[propext, Classical.choice, Quot.sound]`. The policy compares two roots when disconnected or a minimum-margin active edge when connected, drops an edge at zero, and guesses a root. Choices are fixed functions of the forest state, never of `N`, `p`, or the true order. The algebraic bridge from two-block tilt witnesses to the bound is `LE.conditionalError_le_of_forest_records` (`LE/ForestTilt.lean`).

## explimitW: optimal winner error exponent

`LE.optimalWinnerSuccess_exponent` and `LE.forest_winner_exponent` (`LE/Limit.lean`, kernel proofs): for every `K ≥ 2` and real `1/2 ≤ p < 1`, `-(1/N) log(1 - success)` tends to `C_(1/K)(p)` as `N → ∞`, both for the attained exactly-`N` optimum in the shared winner model and for the horizon-free forest rule. `LE.exists_optimal_winner` proves the optimum is attained; `LE.optimal_winner_exponent` also states the limit for any sequence satisfying `IsOptimalW`. All print `[propext, Classical.choice, Quot.sound]`. `LE.exponent_of_finite_bounds` supplies the general polynomial-prefactor/square-root squeeze lemma.

## expupperR: the minimum adjacent margin ranking policy

`LE.Ranking.ranking_error_upper` (`LE/RankingProof.lean`, kernel proof): for every `K ≥ 2`, exact horizon `N ≥ 0`, and real `1/2 ≤ p < 1`, the shared-model strategy `LE.Ranking.ranking hK N` has

    1 - successR ≤ [1 + L*(N+1)^2]^L exp(log(p/(1-p))*(L-1)/K) exp(-N*C_(1/K)(p)),

where `L = Fintype.card (LE.Pair K)` is the number of unordered pairs. `LE.Ranking.ranking_conditional_upper` proves the same upper bound given each true order. The explicit polynomial is of degree `2L`; it counts all endpoint pairs, including invalid pairs, rather than counting only ordered nonempty intervals. The policy compares a smallest oriented margin among the adjacent pairs of its current order and swaps only on a contrary result at margin zero. Equal minima use a fixed state-only choice. `LE.Ranking.next_consistent` verifies that the current order always agrees with nonzero net records; `LE.Ranking.disjoint_excursions` (`LE/Excursion.lean`) proves the deterministic marking, witness and disjointness inequalities. The schedule is selected after observing the path for the covering argument, but each schedule's moment is proved for a fixed schedule. The two upper theorems and the excursion theorem print `[propext, Classical.choice, Quot.sound]`.

## explimitR: optimal ranking error exponent

`LE.optimalRankingSuccess_exponent` and `LE.minmargin_ranking_exponent` (`LE/RankingLimit.lean`, kernel proofs): for every `K ≥ 2` and real `1/2 ≤ p < 1`, `-(1/N) log(1-success)` tends to `C_(1/K)(p)` as `N → ∞`, for both the attained exactly-`N` optimum in the shared ranking model and the horizon-free minimum adjacent margin rule. `LE.exists_optimal_ranking` proves attainment; `LE.optimal_ranking_exponent` states the limit for any sequence satisfying `IsOptimalR`. All print `[propext, Classical.choice, Quot.sound]`.
