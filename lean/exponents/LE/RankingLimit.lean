module

public import LE.RankingProof

@[expose] public section

open Filter Topology
noncomputable section

namespace LE

private def rankingConstant (K : ℕ) (p : ℝ) : ℝ :=
  ((1:ℝ)+Fintype.card (Pair K))^(Fintype.card (Pair K)) *
    Real.exp (logOdds p * (1/(K:ℝ)*(Fintype.card (Pair K)-1:ℕ)))

private lemma rankingConstant_pos (K : ℕ) (p : ℝ) : 0 < rankingConstant K p := by
  unfold rankingConstant
  positivity

private lemma rankingError_power {K N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) :
    1 - NoisyTournament.successR p (Ranking.ranking hK N) ≤
      rankingConstant K p*((N:ℝ)+1)^(2*Fintype.card (Pair K))*Real.exp (-(N:ℝ)*cher p (1/(K:ℝ))) := by
  let L := Fintype.card (Pair K)
  let x : ℝ := (N:ℝ)+1
  let c := Real.exp (logOdds p*(1/(K:ℝ)*(L-1:ℕ)))
  let D := Real.exp (-(N:ℝ)*cher p (1/(K:ℝ)))
  have h := Ranking.ranking_error_upper (N := N) hK hp hp'
  have hx : 1 ≤ x := by
    dsimp [x]
    exact le_add_of_nonneg_left (by positivity)
  have h₀ : 0 ≤ 1+(L:ℝ)*x^2 := by positivity
  have h₁ : 1+(L:ℝ)*x^2 ≤ (1+(L:ℝ))*x^2 := by
    have hx2 : 1 ≤ x^2 := one_le_pow₀ hx
    linarith only [hx2]
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ L)
    (show 0 ≤ c by positivity [c])) (show 0 ≤ D by positivity [D])
  rw [mul_pow, ← pow_mul] at h₂
  have hb : 1 - NoisyTournament.successR p (Ranking.ranking hK N) ≤ (1+(L:ℝ)*x^2)^L*c*D := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using h
  exact hb.trans (by simpa [rankingConstant,L,x,c,D,mul_left_comm,mul_assoc] using h₂)

/-- T3's explicit horizon-free minimum adjacent margin rule attains the sharp
ranking error exponent. -/
theorem minmargin_ranking_exponent {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) :
    Tendsto (fun n : ℕ => -Real.log (1 - NoisyTournament.successR p (Ranking.ranking hK n))/(n:ℝ))
      atTop (𝓝 (cher p (1/(K:ℝ)))) := by
  apply exponent_of_finite_bounds _ _ (rankingConstant K p) (K.factorial:ℝ) (logOdds p) K
    (2*Fintype.card (Pair K)) (rankingConstant_pos K p) (by positivity)
  · intro n
    exact shared_ranking_error_lower hK hp hp' (Ranking.ranking hK n)
  · intro n
    exact rankingError_power hK hp hp'

/-- Every sequence of exact-horizon optimal ranking success probabilities has
the sharp exponent in the shared model. -/
theorem optimal_ranking_exponent {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (v : ℕ → ℝ) (hv : ∀ n, NoisyTournament.IsOptimalR p K n (v n)) :
    Tendsto (fun n : ℕ => -Real.log (1 - v n)/(n:ℝ)) atTop (𝓝 (cher p (1/(K:ℝ)))) := by
  apply exponent_of_finite_bounds _ _ (rankingConstant K p) (K.factorial:ℝ) (logOdds p) K
    (2*Fintype.card (Pair K)) (rankingConstant_pos K p) (by positivity)
  · intro n
    obtain ⟨t,ht⟩ := (hv n).2
    rw [← ht]
    exact shared_ranking_error_lower hK hp hp' t
  · intro n
    exact (sub_le_sub_left ((hv n).1 (Ranking.ranking hK n)) 1).trans (rankingError_power hK hp hp')

/-- The shared-model optimum is attained over the finite set of ranking trees. -/
theorem exists_optimal_ranking {K : ℕ} (hK : 2 ≤ K) (p : ℝ) (n : ℕ) :
    ∃ v, NoisyTournament.IsOptimalR p K n v := by
  classical
  let _ := strategy_finite K (Order K) n
  let _ := Fintype.ofFinite (NoisyTournament.Strategy K (Order K) n)
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image (Finset.univ : Finset (NoisyTournament.Strategy K (Order K) n))
    (NoisyTournament.successR p) ⟨Ranking.ranking hK n,Finset.mem_univ _⟩
  exact ⟨_, (fun t' => ht t' (Finset.mem_univ _)), ⟨t,rfl⟩⟩

def optimalRankingSuccess {K : ℕ} (hK : 2 ≤ K) (p : ℝ) (n : ℕ) : ℝ :=
  Classical.choose (exists_optimal_ranking hK p n)

/-- The limit for the attained optimal ranking success probability, with no
optimality premise. -/
theorem optimalRankingSuccess_exponent {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) :
    Tendsto (fun n : ℕ => -Real.log (1 - optimalRankingSuccess hK p n)/(n:ℝ))
      atTop (𝓝 (cher p (1/(K:ℝ)))) :=
  optimal_ranking_exponent hK hp hp' _ (fun n => Classical.choose_spec (exists_optimal_ranking hK p n))

end LE
