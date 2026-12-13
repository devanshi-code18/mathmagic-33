import MM33P3.Poset.Sum

/-!
# P3: bounds on `g(K)` and the "no constant `c`" statement

* `sum_log_le_gNR`: iterated binary insertion, `g(K) ≥ Σ_{i=1}^{K} ⌊log₂ i⌋`;
* `loss_nonneg`, `loss_le_sum_fract`: `0 ≤ log₂ K! − g(K) ≤ Σ_{i=1}^{K} frac(log₂ i)`;
* `no_constant_c_of`: from `g(9) = 18` and `g(13) = 31`, no real `c` gives
  `g(K) = ⌊log₂ (K!/c)⌋` for all `K ≥ 3` (`K = 9` forces `|c| ≤ 9!/2^18 ≈ 1.384`,
  `K = 13` forces `|c| > 13!/2^32 ≈ 1.450`).
-/

namespace NoisyTournament.P3

open Finset NoisyTournament.LB

/-- Iterated binary insertion (L4): `g(K) ≥ Σ_{i=1}^{K} ⌊log₂ i⌋`. -/
theorem sum_log_le_gNR : ∀ K : ℕ, ∑ i ∈ range K, Nat.log 2 (i + 1) ≤ gNR K
  | 0 => by simp
  | K + 1 => by
      rw [Finset.sum_range_succ]
      have := sum_log_le_gNR K
      have := gNR_succ_ge K
      omega

/-- Counting (L1): `g(K) ≤ log₂ K!`. -/
theorem gNR_le_logb (K : ℕ) : (gNR K : ℝ) ≤ Real.logb 2 (K.factorial : ℝ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast Nat.factorial_pos K),
    Real.rpow_natCast]
  exact_mod_cast two_pow_gNR_le

theorem logb_factorial (K : ℕ) :
    Real.logb 2 (K.factorial : ℝ) = ∑ i ∈ range K, Real.logb 2 ((i : ℝ) + 1) := by
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rw [Real.logb_prod]
  intro i _
  positivity

theorem floor_logb_two (m : ℕ) : ⌊Real.logb 2 (m : ℝ)⌋ = (Nat.log 2 m : ℤ) := by
  have := Real.floor_logb_natCast (b := 2) (r := (m : ℝ)) (by positivity)
  rw [Int.log_natCast] at this
  simpa using this

/-- `log₂ K! − g(K) ≥ 0`. -/
theorem loss_nonneg (K : ℕ) : 0 ≤ Real.logb 2 (K.factorial : ℝ) - gNR K := by
  have := gNR_le_logb K
  linarith

/-- `log₂ K! − g(K) ≤ Σ_{i=1}^{K} frac(log₂ i)` (here `i + 1` for `i ∈ range K`). -/
theorem loss_le_sum_fract (K : ℕ) :
    Real.logb 2 (K.factorial : ℝ) - gNR K ≤
      ∑ i ∈ range K, Int.fract (Real.logb 2 ((i : ℝ) + 1)) := by
  have h1 : ∑ i ∈ range K, Int.fract (Real.logb 2 ((i : ℝ) + 1)) =
      Real.logb 2 (K.factorial : ℝ) - ∑ i ∈ range K, ((Nat.log 2 (i + 1) : ℕ) : ℝ) := by
    rw [logb_factorial, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.self_sub_floor]
    have := floor_logb_two (i + 1)
    push_cast at this
    rw [this]
    push_cast
    ring
  have h2 : (∑ i ∈ range K, ((Nat.log 2 (i + 1) : ℕ) : ℝ)) ≤ gNR K := by
    exact_mod_cast sum_log_le_gNR K
  linarith

/-- Both bounds together. -/
theorem loss_bounds (K : ℕ) :
    0 ≤ Real.logb 2 (K.factorial : ℝ) - gNR K ∧
      Real.logb 2 (K.factorial : ℝ) - gNR K ≤
        ∑ i ∈ range K, Int.fract (Real.logb 2 ((i : ℝ) + 1)) :=
  ⟨loss_nonneg K, loss_le_sum_fract K⟩

theorem logb_div_abs (x c : ℝ) (hx : 0 < x) :
    Real.logb 2 (x / c) = Real.logb 2 (x / |c|) := by
  rw [← Real.logb_abs 2 (x / c), abs_div, abs_of_pos hx]

/-- If `g(K) = ⌊log₂ (K!/d)⌋` with `d > 0` then `K!/2^{g+1} < d ≤ K!/2^g`
(as `d · 2^g ≤ K! < d · 2^{g+1}`). -/
theorem c_bounds {K g : ℕ} {d : ℝ} (hd : 0 < d)
    (h : (g : ℤ) = ⌊Real.logb 2 ((K.factorial : ℝ) / d)⌋) :
    d * 2 ^ g ≤ (K.factorial : ℝ) ∧ (K.factorial : ℝ) < d * 2 ^ (g + 1) := by
  have hK : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have hpos : 0 < (K.factorial : ℝ) / d := div_pos hK hd
  obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 h.symm
  push_cast at h1 h2
  rw [Real.le_logb_iff_rpow_le (by norm_num) hpos] at h1
  have h2' : Real.logb 2 ((K.factorial : ℝ) / d) < ((g + 1 : ℕ) : ℝ) := by push_cast; exact h2
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos] at h2'
  rw [show ((g : ℝ)) = ((g : ℕ) : ℝ) from rfl, Real.rpow_natCast] at h1
  rw [Real.rpow_natCast] at h2'
  constructor
  · rw [le_div_iff₀ hd] at h1; linarith
  · rw [div_lt_iff₀ hd] at h2'; linarith

/-- **No constant `c`** (from `g(9) = 18` and `g(13) = 31`): there is no real `c` with
`g(K) = ⌊log₂ (K!/c)⌋` for every `K ≥ 3`. -/
theorem no_constant_c_of (h9 : gNR 9 = 18) (h13 : gNR 13 = 31) :
    ¬ ∃ c : ℝ, ∀ K : ℕ, 3 ≤ K → (gNR K : ℤ) = ⌊Real.logb 2 ((K.factorial : ℝ) / c)⌋ := by
  rintro ⟨c, hc⟩
  have e9 := hc 9 (by norm_num)
  have e13 := hc 13 (by norm_num)
  rw [h9] at e9
  rw [h13] at e13
  rcases eq_or_ne c 0 with rfl | hc0
  · simp at e9
  have hd : 0 < |c| := abs_pos.2 hc0
  rw [logb_div_abs _ _ (by exact_mod_cast Nat.factorial_pos 9)] at e9
  rw [logb_div_abs _ _ (by exact_mod_cast Nat.factorial_pos 13)] at e13
  obtain ⟨a9, -⟩ := c_bounds hd e9
  obtain ⟨-, b13⟩ := c_bounds hd e13
  norm_num [Nat.factorial] at a9 b13
  linarith

end NoisyTournament.P3
