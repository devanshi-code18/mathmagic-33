import MM33Q3.Lower4

/-!
# Q3 Part 9: Theorem L and the two-sided bound `1 - P*_R(3,N) = Θ(N F^N)`
-/

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MM33Q3

open MM33K3 NoisyTournament Finset

/-- the explicit auxiliary parameters -/
noncomputable def thOf (t : ℝ) : ℝ := (t + max 1 (t - 1)) / 2
noncomputable def gaOf (t : ℝ) : ℝ := (t / thOf t + thOf t) / (1 + t)
noncomputable def zeOf (t : ℝ) : ℝ := thOf t ^ 2 * (1 + t) / (t - 1 + 2 * thOf t ^ 2)

lemma par3_of {t : ℝ} (ht : 1 < t) :
    Par3 t (thOf t) (zeOf t) (gaOf t) (thOf t + zeOf t) ∧ gaOf t < 1 := by
  have hm1 : 1 ≤ max 1 (t - 1) := le_max_left _ _
  have hm2 : t - 1 ≤ max 1 (t - 1) := le_max_right _ _
  have hm3 : max 1 (t - 1) < t := max_lt ht (by linarith)
  have hθ1 : 1 < thOf t := by unfold thOf; linarith
  have hθt : thOf t < t := by unfold thOf; linarith
  have hθb : t - 1 ≤ thOf t := by unfold thOf; linarith
  have hθ0 : 0 < thOf t := by linarith
  have hden : 0 < t - 1 + 2 * thOf t ^ 2 := by nlinarith
  have hζ : 0 < zeOf t := by unfold zeOf; apply div_pos _ hden; nlinarith
  refine ⟨⟨ht, hθ1, hθt, hθb, rfl, hζ, ?_, rfl⟩, ?_⟩
  · -- θ² + ζ ≤ 2γθζ (with equality)
    have e : 2 * gaOf t * thOf t * zeOf t = thOf t ^ 2 + zeOf t := by
      unfold gaOf zeOf
      field_simp
      ring
    linarith
  · unfold gaOf
    rw [div_lt_one (by linarith)]
    have : t / thOf t < 1 + t - thOf t := by
      rw [div_lt_iff₀ hθ0]; nlinarith
    linarith

/-- **Theorem L (Lean).** For `1/2 < p < 1` there are `c > 0` and `N₀` with
`c·N·F^N ≤ 1 - P*_R(3,N)` for all `N ≥ N₀`, `F = p^{2/3}(1-p)^{1/3} + p^{1/3}(1-p)^{2/3}`. -/
theorem k3_error_lower (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * N * Fexp p ^ N ≤ 1 - optR3 p N := by
  have ht := tOf_gt hp hp1
  set t := tOf p with htdef
  obtain ⟨P, hγ1⟩ := par3_of ht
  set θ := thOf t
  set γ := gaOf t
  set ζ := zeOf t
  set b0 := θ + ζ
  have hθ1 : 1 < θ := P.hθ1
  have hθ0 : 0 < θ := by linarith
  have hγ0 : 0 < γ := P.γ_pos
  have hζ : 0 < ζ := P.hζ
  have h0 := t_pos ht
  -- M with b0/(1-γ) ≤ θ^M/4
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (4 * (b0 / (1 - γ))) hθ1
  have hM' : b0 / (1 - γ) ≤ θ ^ M / 4 := by linarith
  -- m with γ^m θ < 1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hθ0) hγ1
  set r := γ ^ m * θ
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have := mul_lt_mul_of_pos_right hm hθ0
    rwa [inv_mul_cancel₀ hθ0.ne'] at this
  -- T0 with r^T ζ ≤ θ^M/4 for T ≥ T0
  have hθM : 0 < θ ^ M := pow_pos hθ0 M
  obtain ⟨T0, hT0⟩ := exists_pow_lt_of_lt_one (show 0 < θ ^ M / 4 / ζ by positivity) hr1
  -- T1 with the linear part dominating
  obtain ⟨T1, hT1⟩ := exists_nat_gt (12 * t / (t - 1))
  set K := 1 / (2 * t ^ M)
  have hK : 0 < K := by positivity
  have htm1 : 0 < t - 1 := by linarith
  have hc1 : 0 < (t - 1) ^ 2 / (4 * t) := by positivity
  refine ⟨K * ((t - 1) ^ 2 / (4 * t)) / (2 * (m + 1)) / 6, by positivity, (m + 1) * (max T0 T1 + 2), ?_⟩
  intro N hN
  set T := N / (m + 1)
  have hTN : T ≤ N := Nat.div_le_self N (m + 1)
  have hmT : (m + 1) * T ≤ N := Nat.mul_div_le N (m + 1)
  have hTlow : max T0 T1 + 2 ≤ T := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr; linarith [hN, mul_comm (m + 1) (max T0 T1 + 2)]
  have hTT0 : T0 ≤ T := by omega
  have hTT1 : T1 ≤ T := by omega
  -- condition h1 of `lower_core`
  have h1 : γ ^ (N - T) * (ζ * θ ^ T) ≤ θ ^ M / 4 := by
    have hNT : m * T ≤ N - T := by
      have : m * T + T ≤ N := by nlinarith [hmT]
      omega
    have e1 : γ ^ (N - T) ≤ γ ^ (m * T) := pow_le_pow_of_le_one hγ0.le hγ1.le hNT
    have e2 : γ ^ (m * T) * θ ^ T = r ^ T := by rw [mul_pow, pow_mul]
    have e3 : r ^ T ≤ r ^ T0 := pow_le_pow_of_le_one hr0 hr1.le hTT0
    have e4 : r ^ T0 * ζ < θ ^ M / 4 := by
      have := hT0; rw [lt_div_iff₀ hζ] at this; exact this
    calc γ ^ (N - T) * (ζ * θ ^ T) ≤ γ ^ (m * T) * (ζ * θ ^ T) := by gcongr
      _ = r ^ T * ζ := by rw [← e2]; ring
      _ ≤ r ^ T0 * ζ := by gcongr
      _ ≤ θ ^ M / 4 := e4.le
  have hcore := lower_core P hγ1 M N T hTN h1 hM'
  -- the linear lower bound
  have hT1r : (12 * t / (t - 1) : ℝ) < T := lt_of_lt_of_le hT1 (by exact_mod_cast hTT1)
  have hlin : (t - 1) ^ 2 / (4 * t) * T ≤ 1 + (t - 1) * ((t - 1) / (2 * t) * T - 3) := by
    have htm : 0 < t - 1 := by linarith
    rw [div_lt_iff₀ htm] at hT1r
    have e : 1 + (t - 1) * ((t - 1) / (2 * t) * T - 3) - (t - 1) ^ 2 / (4 * t) * T =
        1 + (t - 1) * ((t - 1) * T - 12 * t) / (4 * t) := by field_simp; ring
    have : 0 ≤ (t - 1) * ((t - 1) * T - 12 * t) / (4 * t) := by
      apply div_nonneg (mul_nonneg htm.le (by nlinarith)) (by positivity)
    linarith
  have hTr : (N : ℝ) / (2 * (m + 1)) ≤ T := by
    have h2 : (N : ℝ) < (m + 1) * (T + 1) := by
      have := Nat.lt_mul_div_succ N (show 0 < m + 1 by omega)
      exact_mod_cast this
    have h3 : (2 : ℝ) * (m + 1) ≤ N := by
      have : 2 * (m + 1) ≤ N := by
        have := Nat.mul_le_mul_left (m + 1) (show 2 ≤ max T0 T1 + 2 by omega)
        linarith
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  -- E_y / F^N ≥ K (t-1)²/(4t) N/(2(m+1))
  have hE : K * ((t - 1) ^ 2 / (4 * t)) * (N / (2 * (m + 1))) ≤ Ey (pt t) N / Fv t ^ N := by
    calc K * ((t - 1) ^ 2 / (4 * t)) * (N / (2 * (m + 1))) ≤ K * ((t - 1) ^ 2 / (4 * t) * T) := by
          rw [mul_assoc]; gcongr
      _ ≤ K * (1 + (t - 1) * ((t - 1) / (2 * t) * T - 3)) := by gcongr
      _ ≤ Ey (pt t) N / Fv t ^ N := hcore
  -- back to `p`
  have hpt : pt t = p := pt_tOf hp hp1
  have hFv : Fv t = Fexp p := Fv_tOf hp hp1
  rw [hpt, hFv] at hE
  have hF : 0 < Fexp p := by rw [← hFv]; exact Fv_pos ht
  obtain ⟨hL, -⟩ := error_sandwich p hp hp1 N
  have hFN : 0 < Fexp p ^ N := pow_pos hF N
  rw [le_div_iff₀ hFN] at hE
  have e : K * ((t - 1) ^ 2 / (4 * t)) / (2 * (m + 1)) / 6 * N * Fexp p ^ N =
      (6 : ℝ)⁻¹ * (K * ((t - 1) ^ 2 / (4 * t)) * (N / (2 * (m + 1))) * Fexp p ^ N) := by
    field_simp
  rw [e]
  have : (6 : ℝ)⁻¹ * (K * ((t - 1) ^ 2 / (4 * t)) * (N / (2 * (m + 1))) * Fexp p ^ N) ≤
      (6 : ℝ)⁻¹ * Ey p N := by gcongr
  linarith

/-- **Two-sided bound (Lean).** For `1/2 < p < 1`: `1 - P*_R(3,N) = Θ(N·F^N)`, i.e. there are
`0 < c ≤ C` and `N₀` such that every optimal 3-player ranking value `v` at horizon `N ≥ N₀`
satisfies `c·N·F^N ≤ 1 - v ≤ C·N·F^N`; `F = e^{-C_{1/3}(p)}`. -/
theorem k3_error_Theta (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∃ c C : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ v : ℝ, IsOptimalR p 3 N v →
      c * N * Fexp p ^ N ≤ 1 - v ∧ 1 - v ≤ C * N * Fexp p ^ N := by
  obtain ⟨c, hc, N₀, hL⟩ := k3_error_lower p hp hp1
  obtain ⟨C, hU⟩ := k3_error_O p hp hp1
  refine ⟨c, C, hc, max N₀ 1, ?_⟩
  intro N hN v hv
  have hv' := isOptimalR_unique hv (k3_isOptimalR p hp hp1 N)
  refine ⟨?_, hU N (by omega) v hv⟩
  rw [hv']; exact hL N (by omega)

end MM33Q3
