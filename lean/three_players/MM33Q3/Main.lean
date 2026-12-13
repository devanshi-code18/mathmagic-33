import MM33Q3.Upper

/-!
# Q3 Part 4: Theorem U in Lean

`1 - P*_R(3,N) ≤ C(p)·N·F^N` with `F = p^{2/3}q^{1/3} + p^{1/3}q^{2/3} = e^{-C_{1/3}(p)}`.
-/

set_option linter.deprecated false

namespace MM33Q3

open MM33K3 NoisyTournament

lemma wgt_nonneg {t : ℝ} (ht : 1 < t) (s c : V3) : 0 ≤ wgt (pt t) s c := by
  have hd := den_pos ht
  unfold wgt; split_ifs
  · unfold pt; have := t_pos ht; positivity
  · rw [one_sub_pt ht]; positivity

lemma VQ_ge {t : ℝ} (ht : 1 < t) (s : V3) (hs : Reach s) : 1 ≤ t * VQ t s := by
  obtain ⟨⟨h1, h2, h3, -⟩, hd, -⟩ := hs
  have : t ^ (-1 : ℤ) ≤ VQ t s := zle ht (by omega)
  have e : t * t ^ (-1 : ℤ) = 1 := by rw [zpow_neg_one]; exact mul_inv_cancel₀ (t_ne ht)
  have h0 := t_pos ht
  nlinarith

/-- **Backward induction with the two Lyapunov functions.** -/
theorem A_bound {t : ℝ} (ht : 1 < t) :
    ∀ (n : ℕ) (s : V3), Reach s →
      A (pt t) n s ≤ Fv t ^ n * (t * VQ t s + t * (t - 1) * n * WQ t s) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    simp only [A, pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, one_mul]
    exact VQ_ge ht s hs
  | succ n ih =>
    intro s hs
    obtain ⟨r1, r2⟩ := reach_c s hs
    obtain ⟨k1, k2⟩ := stepOK ht s hs
    have i1 := ih (c1 s) r1
    have i2 := ih (c2 s) r2
    have w1 := wgt_nonneg ht s (c1 s)
    have w2 := wgt_nonneg ht s (c2 s)
    have hF := Fv_pos ht
    have hF' : 0 ≤ Fv t ^ n := pow_nonneg hF.le n
    have ht0 := t_pos ht
    have htn : 0 ≤ t * (t - 1) * (n : ℝ) := by
      apply mul_nonneg (mul_nonneg ht0.le (by linarith)) (Nat.cast_nonneg n)
    simp only [A]
    calc wgt (pt t) s (c1 s) * A (pt t) n (c1 s) + wgt (pt t) s (c2 s) * A (pt t) n (c2 s)
        ≤ wgt (pt t) s (c1 s) * (Fv t ^ n * (t * VQ t (c1 s) + t * (t - 1) * n * WQ t (c1 s))) +
          wgt (pt t) s (c2 s) * (Fv t ^ n * (t * VQ t (c2 s) + t * (t - 1) * n * WQ t (c2 s))) := by
          gcongr
      _ = Fv t ^ n * (t * (wgt (pt t) s (c1 s) * VQ t (c1 s) + wgt (pt t) s (c2 s) * VQ t (c2 s)) +
          t * (t - 1) * n * (wgt (pt t) s (c1 s) * WQ t (c1 s) +
            wgt (pt t) s (c2 s) * WQ t (c2 s))) := by ring
      _ ≤ Fv t ^ n * (t * (Fv t * (VQ t s + (t - 1) * WQ t s)) +
          t * (t - 1) * n * (Fv t * WQ t s)) := by
          gcongr
      _ = Fv t ^ (n + 1) * (t * VQ t s + t * (t - 1) * ((n + 1 : ℕ) : ℝ) * WQ t s) := by
          push_cast; ring

/-- the value of `W` at `(1,1,1)` -/
noncomputable def W111 (t : ℝ) : ℝ := F0 t / t + 1 / t + F0 t / t ^ 2

lemma WQ_111 {t : ℝ} (ht : 1 < t) : WQ t ⟨1, 1, 1⟩ = W111 t := by
  have h0 := t_ne ht
  rw [WQ, if_pos rfl, if_pos rfl]
  norm_num [W111, zpow_neg, zpow_ofNat]
  ring

lemma VQ_111 (t : ℝ) : VQ t ⟨1, 1, 1⟩ = 1 := by
  rw [VQ]; norm_num

/-- **Theorem U in the parameter `t`.** -/
theorem upper_t {t : ℝ} (ht : 1 < t) (N : ℕ) :
    1 - optR3 (pt t) (N + 1) ≤
      5 / 6 * (2 * pt t) * Fv t ^ N * (t + t * (t - 1) * N * W111 t) := by
  have hp0 : 0 < pt t := by unfold pt; have := t_pos ht; have := den_pos ht; positivity
  have hp1 : pt t < 1 := by
    have := one_sub_pt ht; have := den_pos ht
    have : 0 < 1 - pt t := by rw [one_sub_pt ht]; positivity
    linarith
  have hp2 : 1 / 2 < pt t := by
    unfold pt
    rw [lt_div_iff₀ (den_pos ht)]
    have : 1 < t ^ 3 := one_lt_pow₀ ht (by norm_num)
    linarith
  obtain ⟨-, hU⟩ := error_sandwich (pt t) hp2 hp1 (N + 1)
  rw [Ey_eq_A _ hp0.ne' (N + 1), A_root] at hU
  have hb := A_bound ht N ⟨1, 1, 1⟩ reach_111
  rw [VQ_111, WQ_111 ht] at hb
  calc 1 - optR3 (pt t) (N + 1) ≤ 5 / 6 * (2 * pt t * A (pt t) N ⟨1, 1, 1⟩) := hU
    _ ≤ 5 / 6 * (2 * pt t * (Fv t ^ N * (t * 1 + t * (t - 1) * N * W111 t))) := by
        gcongr
    _ = 5 / 6 * (2 * pt t) * Fv t ^ N * (t + t * (t - 1) * N * W111 t) := by ring

/-! ### back to `p` -/

/-- `t = (p/(1-p))^{1/3}` -/
noncomputable def tOf (p : ℝ) : ℝ := (p / (1 - p)) ^ ((1 : ℝ) / 3)

/-- `F = p^{2/3}(1-p)^{1/3} + p^{1/3}(1-p)^{2/3}` -/
noncomputable def Fexp (p : ℝ) : ℝ :=
  p ^ ((2 : ℝ) / 3) * (1 - p) ^ ((1 : ℝ) / 3) + p ^ ((1 : ℝ) / 3) * (1 - p) ^ ((2 : ℝ) / 3)

section back
variable {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
include hp hp1

lemma tOf_cube : tOf p ^ 3 = p / (1 - p) := by
  unfold tOf
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by apply div_nonneg <;> linarith)]
  norm_num

lemma tOf_gt : 1 < tOf p := by
  unfold tOf
  apply Real.one_lt_rpow _ (by norm_num)
  rw [one_lt_div (by linarith)]; linarith

lemma pt_tOf : pt (tOf p) = p := by
  unfold pt; rw [tOf_cube hp hp1]
  have : 1 - p ≠ 0 := by linarith
  field_simp; ring

lemma Fv_tOf : Fv (tOf p) = Fexp p := by
  have hq : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by linarith
  have ht3 := tOf_cube hp hp1
  -- p^{1/3} = t q^{1/3}
  have e1 : p ^ ((1 : ℝ) / 3) = tOf p * (1 - p) ^ ((1 : ℝ) / 3) := by
    unfold tOf
    rw [Real.div_rpow hp0.le hq.le]
    field_simp
  have e2 : p ^ ((2 : ℝ) / 3) = (p ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have e3 : (1 - p) ^ ((2 : ℝ) / 3) = ((1 - p) ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  have e4 : ((1 - p) ^ ((1 : ℝ) / 3)) ^ 3 = 1 - p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  unfold Fexp Fv
  rw [e2, e3, e1]
  have hden : 1 + tOf p ^ 3 = 1 / (1 - p) := by
    rw [ht3]; field_simp; ring
  rw [hden]
  set r := (1 - p) ^ ((1 : ℝ) / 3)
  have : r ^ 3 = 1 - p := e4
  field_simp
  linear_combination (-(tOf p) * (tOf p + 1)) * this

end back

/-- **Theorem U (Lean).** For `1/2 < p < 1` and every `N`, with `t = (p/(1-p))^{1/3}` and
`F = p^{2/3}(1-p)^{1/3} + p^{1/3}(1-p)^{2/3}` (`= e^{-C_{1/3}(p)}`):
`1 - P*_R(3, N+1) ≤ (5/6)·2p·F^N·(t + t(t-1)·N·W₁(t))`. -/
theorem k3_error_upper (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) :
    1 - optR3 p (N + 1) ≤
      5 / 6 * (2 * p) * Fexp p ^ N * (tOf p + tOf p * (tOf p - 1) * N * W111 (tOf p)) := by
  have h := upper_t (tOf_gt hp hp1) N
  rwa [pt_tOf hp hp1, Fv_tOf hp hp1] at h

/-- the optimum is unique -/
lemma isOptimalR_unique {p v v' : ℝ} {N : ℕ} (h : IsOptimalR p 3 N v) (h' : IsOptimalR p 3 N v') :
    v = v' := by
  obtain ⟨h1, t1, ht1⟩ := h
  obtain ⟨h2, t2, ht2⟩ := h'
  apply le_antisymm
  · rw [← ht1]; exact h2 t1
  · rw [← ht2]; exact h1 t2

/-- **Theorem U, `O(N F^N)` form.** There is `C(p)` with `1 - v ≤ C·N·F^N` for every `N ≥ 1`
and every optimal ranking value `v` for 3 players. -/
theorem k3_error_O (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ v : ℝ, IsOptimalR p 3 N v → 1 - v ≤ C * N * Fexp p ^ N := by
  have ht := tOf_gt hp hp1
  set t := tOf p
  have hF : 0 < Fexp p := by rw [← Fv_tOf hp hp1]; exact Fv_pos ht
  have hW : 0 ≤ W111 t := by rw [← WQ_111 ht]; exact (W_pos ht _).le
  refine ⟨5 / 6 * (2 * p) / Fexp p * (t + t * (t - 1) * W111 t), ?_⟩
  intro N hN v hv
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [isOptimalR_unique hv (k3_isOptimalR p hp hp1 (M + 1))]
  have hU := k3_error_upper p hp hp1 M
  have ht0 : 0 ≤ t := by linarith
  have hk : t + t * (t - 1) * M * W111 t ≤ (t + t * (t - 1) * W111 t) * ((M + 1 : ℕ) : ℝ) := by
    push_cast
    have : 0 ≤ t * (t - 1) * W111 t := mul_nonneg (mul_nonneg ht0 (by linarith)) hW
    nlinarith
  have hp0 : 0 ≤ 5 / 6 * (2 * p) := by positivity
  calc 1 - optR3 p (M + 1)
      ≤ 5 / 6 * (2 * p) * Fexp p ^ M * (t + t * (t - 1) * M * W111 t) := hU
    _ ≤ 5 / 6 * (2 * p) * Fexp p ^ M * ((t + t * (t - 1) * W111 t) * ((M + 1 : ℕ) : ℝ)) := by
        gcongr
    _ = 5 / 6 * (2 * p) / Fexp p * (t + t * (t - 1) * W111 t) * ((M + 1 : ℕ) : ℝ) *
          Fexp p ^ (M + 1) := by
        field_simp; ring

end MM33Q3
