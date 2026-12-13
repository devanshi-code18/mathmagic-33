module

public import LE.ForestProof

@[expose] public section

open Filter Topology
noncomputable section

namespace LE

private lemma natReal_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

private lemma natReal_succ_atTop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
  simpa [Function.comp_def, Nat.cast_add] using natReal_atTop.comp (tendsto_add_atTop_nat 1)

private lemma log_ratio_zero : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)).comp natReal_succ_atTop
  convert h using 1
  funext n
  change _ = Real.log ((n:ℝ)+1)^1/(1*((n:ℝ)+1)+ -1)
  rw [pow_one, one_mul, show (n:ℝ)+1 + -1 = n by ring]

private lemma sqrt_ratio_zero : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
  have h₀ := (tendsto_rpow_neg_atTop (show 0 < (1/2:ℝ) by norm_num)).comp natReal_succ_atTop
  have h₁ : Tendsto (fun n : ℕ => 2*((n:ℝ)+1) ^ (-(1/2:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul h₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
  · exact Eventually.of_forall (fun n => by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let x := (n:ℝ)+1
    have hx : 0 < x := by positivity [x]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n:ℝ) := by linarith
    have hf : Real.sqrt x/x = x ^ (-(1/2:ℝ)) := by
      calc
        _ = x ^ (1/2:ℝ) / x ^ (1:ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hx]; congr 1; ring
    change Real.sqrt x/(n:ℝ) ≤ 2*x ^ (-(1/2:ℝ))
    rw [← hf]
    have hh : (n:ℝ)⁻¹ ≤ 2/x := by
      rw [← one_div]
      exact (div_le_div_iff₀ hn0 hx).mpr (by dsimp [x]; linarith)
    calc
      _ = Real.sqrt x * (n:ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.sqrt x * (2/x) := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
      _ = _ := by ring

/-- A finite square-root converse and polynomial-prefactor upper bound imply the
exact logarithmic error exponent. The bounds are hypotheses, not asymptotic axioms. -/
theorem exponent_of_finite_bounds (err : ℕ → ℝ) (c A D B H : ℝ) (d : ℕ)
    (hA : 0 < A) (hD : 0 < D)
    (hLo : ∀ n : ℕ, Real.exp (-(n:ℝ)*c - B*(1+H*Real.sqrt ((n:ℝ)+1)))/D ≤ err n)
    (hHi : ∀ n : ℕ, err n ≤ A*((n:ℝ)+1)^d*Real.exp (-(n:ℝ)*c)) :
    Tendsto (fun n : ℕ => -Real.log (err n)/(n:ℝ)) atTop (𝓝 c) := by
  have hc (k : ℝ) : Tendsto (fun n : ℕ => k/(n:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := k)).div_atTop natReal_atTop
  let lo (n : ℕ) := c - (Real.log A/(n:ℝ) + (d:ℝ)*(Real.log ((n:ℝ)+1)/(n:ℝ)))
  let hi (n : ℕ) := c + ((B+Real.log D)/(n:ℝ) + (B*H)*(Real.sqrt ((n:ℝ)+1)/(n:ℝ)))
  have htLo : Tendsto lo atTop (𝓝 c) := by
    simpa [lo] using (tendsto_const_nhds (x := c)).sub ((hc (Real.log A)).add (log_ratio_zero.const_mul (d:ℝ)))
  have htHi : Tendsto hi atTop (𝓝 c) := by
    simpa [hi] using (tendsto_const_nhds (x := c)).add ((hc (B+Real.log D)).add (sqrt_ratio_zero.const_mul (B*H)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htLo htHi ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpos := lt_of_lt_of_le (by positivity : 0 < Real.exp (-(n:ℝ)*c - B*(1+H*Real.sqrt ((n:ℝ)+1)))/D) (hLo n)
    have h := Real.log_le_log hpos (hHi n)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hA.ne' (by positivity),
      Real.log_pow, Real.log_exp] at h
    refine (le_div_iff₀ hn0).mpr ?_
    dsimp [lo]
    field_simp
    nlinarith only [h]
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := Real.log_le_log (by positivity) (hLo n)
    rw [Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_exp] at h
    refine (div_le_iff₀ hn0).mpr ?_
    dsimp [hi]
    field_simp
    nlinarith only [h]

/-- The explicit horizon-free forest rule attains the winner error exponent. -/
theorem forest_winner_exponent {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) :
    Tendsto (fun n : ℕ => -Real.log (1 - NoisyTournament.successW p (Forest.winner hK n))/(n:ℝ))
      atTop (𝓝 (cher p (1/(K:ℝ)))) := by
  let A : ℝ := 4^(Fintype.card (Pair K)) * Real.exp (logOdds p * (1/(K:ℝ)*(K-2 : ℕ)))
  apply exponent_of_finite_bounds _ _ A (K.factorial:ℝ) (logOdds p) K 1 (by positivity [A]) (by positivity)
  · intro n
    exact shared_winner_error_lower hK hp hp' (Forest.winner hK n)
  · intro n
    simpa [A, mul_left_comm, mul_assoc] using Forest.winner_error_upper (N := n) hK hp hp'

/-- Every sequence of optimal exactly-`N` winner success probabilities has the
sharp exponent. This uses the shared definition of optimality. -/
theorem optimal_winner_exponent {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (v : ℕ → ℝ) (hv : ∀ n, NoisyTournament.IsOptimalW p K n (v n)) :
    Tendsto (fun n : ℕ => -Real.log (1 - v n)/(n:ℝ)) atTop (𝓝 (cher p (1/(K:ℝ)))) := by
  let A : ℝ := 4^(Fintype.card (Pair K)) * Real.exp (logOdds p * (1/(K:ℝ)*(K-2 : ℕ)))
  apply exponent_of_finite_bounds _ _ A (K.factorial:ℝ) (logOdds p) K 1 (by positivity [A]) (by positivity)
  · intro n
    obtain ⟨t,ht⟩ := (hv n).2
    rw [← ht]
    exact shared_winner_error_lower hK hp hp' t
  · intro n
    calc
      _ ≤ 1 - NoisyTournament.successW p (Forest.winner hK n) := sub_le_sub_left ((hv n).1 _) _
      _ ≤ _ := by
        simpa [A, mul_left_comm, mul_assoc] using Forest.winner_error_upper (N := n) hK hp hp'

lemma strategy_finite (K : ℕ) (A : Type) [Finite A] (n : ℕ) :
    Finite (NoisyTournament.Strategy K A n) := by
  induction n with
  | zero =>
      exact Finite.of_injective (fun (t : NoisyTournament.Strategy K A 0) =>
        match t with | .leaf a => a) (by intro t t' h; cases t; cases t'; exact congrArg _ h)
  | succ n ih =>
      let _ := ih
      let enc (t : NoisyTournament.Strategy K A (n+1)) :
          (Fin K × Fin K) × NoisyTournament.Strategy K A n × NoisyTournament.Strategy K A n :=
        match t with | .game i j _ l r => ((i,j),l,r)
      apply Finite.of_injective enc
      intro t t' h
      cases t with
      | game i j hij l r =>
          cases t' with
          | game i' j' hij' l' r' =>
              simp only [enc, Prod.mk.injEq] at h
              rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
              rfl

/-- The shared-model optimum is attained over the finite set of winner trees. -/
theorem exists_optimal_winner {K : ℕ} (hK : 2 ≤ K) (p : ℝ) (n : ℕ) :
    ∃ v, NoisyTournament.IsOptimalW p K n v := by
  classical
  let _ := strategy_finite K (Fin K) n
  let _ := Fintype.ofFinite (NoisyTournament.Strategy K (Fin K) n)
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image (Finset.univ : Finset (NoisyTournament.Strategy K (Fin K) n))
    (NoisyTournament.successW p) ⟨Forest.winner hK n,Finset.mem_univ _⟩
  exact ⟨_, (fun t' => ht t' (Finset.mem_univ _)), ⟨t,rfl⟩⟩

def optimalWinnerSuccess {K : ℕ} (hK : 2 ≤ K) (p : ℝ) (n : ℕ) : ℝ :=
  Classical.choose (exists_optimal_winner hK p n)

/-- The limit for the attained optimal winner success probability, with no
optimality premise. -/
theorem optimalWinnerSuccess_exponent {K : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) :
    Tendsto (fun n : ℕ => -Real.log (1 - optimalWinnerSuccess hK p n)/(n:ℝ))
      atTop (𝓝 (cher p (1/(K:ℝ)))) :=
  optimal_winner_exponent hK hp hp' _ (fun n => Classical.choose_spec (exists_optimal_winner hK p n))

end LE
