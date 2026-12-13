import MM33Q3.Lower3

/-!
# Q3 Part 8 (Theorem L, IV): V-mass growth, the top-class backward bound, and Theorem L
-/

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace MM33Q3

open MM33K3 NoisyTournament Finset

lemma A_nonneg {t : ℝ} (ht : 1 < t) : ∀ (n : ℕ) (s : V3), 0 ≤ A (pt t) n s := by
  intro n
  induction n with
  | zero => intro s; simp [A]
  | succ n ih =>
    intro s; simp only [A]
    have := wgt_nonneg ht s (c1 s); have := wgt_nonneg ht s (c2 s)
    have := ih (c1 s); have := ih (c2 s)
    positivity

section asm
variable {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0)
include P

/-- **V-mass grows linearly.** -/
lemma Mu_V_lower (T : ℕ) : 1 + (t - 1) * ((t - 1) / (2 * t) * T - 3) ≤ Mu t T (VQ t) := by
  have ht := P.ht
  rw [Mu_tel t (VQ t) T]
  have hV0 : VQ t 0 = 1 := by simp [VQ]
  have hstep : ∀ s ∈ range T, (t - 1) * Nu t s iBot ≤ Mu t s (fun x => Kt t (VQ t) x - VQ t x) := by
    intro s _
    have h1 : Nu t s iBot ≤ Mu t s (fun x => UQ t x * iBot x) :=
      Mu_ge_Nu ht (fun x hx => (facts_all P x hx).hU) s iBot (fun x _ => iBot_nonneg P x)
    have h2 : Mu t s (fun x => (t - 1) * (UQ t x * iBot x)) ≤ Mu t s (fun x => Kt t (VQ t) x - VQ t x) := by
      apply Mu_mono ht
      intro x hx _
      have := (facts_all P x hx).hV
      linarith
    rw [Mu_smul] at h2
    have : 0 ≤ t - 1 := by linarith
    nlinarith
  have hs := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hs
  have hb := sum_bot P T
  have : 0 ≤ t - 1 := by linarith [ht]
  rw [hV0]
  nlinarith [mul_le_mul_of_nonneg_left hb this]

lemma zeta_ge_one : 1 ≤ ζ := by
  have ht := P.ht; have hθ := P.hθ1; have hζ := P.hζ; have hr := P.hζr; have hγ := P.hγ
  -- from θ² + ζ ≤ 2γθζ with γ θ ≤ ... : (θ² + ζ)(1+t) ≤ 2(t + θ²)ζ, so θ²(1+t) ≤ ζ(t - 1 + 2θ²)
  have hθ0 : 0 < θ := by linarith
  have e : 2 * γ * θ * ζ = 2 * (t + θ ^ 2) * ζ / (1 + t) := by rw [hγ]; field_simp
  rw [e, le_div_iff₀ (by linarith)] at hr
  have h1 : θ ^ 2 * (1 + t) ≤ ζ * (t - 1 + 2 * θ ^ 2) := by nlinarith [hr]
  by_contra hc
  push_neg at hc
  have hpos : 0 < t - 1 + 2 * θ ^ 2 := by nlinarith
  have h2 : ζ * (t - 1 + 2 * θ ^ 2) < 1 * (t - 1 + 2 * θ ^ 2) := mul_lt_mul_of_pos_right hc hpos
  have h3 : 1 < θ ^ 2 := by nlinarith
  nlinarith

/-- `Λ ≥ θ^k`, `Λ ≤ ζ θ^k` -/
lemma Lam_bounds (s : V3) :
    θ ^ ((s.a - s.b) / 2) ≤ Lam θ ζ s ∧ Lam θ ζ s ≤ ζ * θ ^ ((s.a - s.b) / 2) := by
  have hζ1 := zeta_ge_one P
  have hp : 0 < θ ^ ((s.a - s.b) / 2) := zpow_pos (by linarith [P.hθ1]) _
  unfold Lam; split_ifs <;> constructor <;> nlinarith

/-- the backward bound function -/
noncomputable def Bn (b0 γ : ℝ) (n : ℕ) : ℝ := b0 * ∑ j ∈ range n, γ ^ j

noncomputable def Gf (t θ ζ γ b0 : ℝ) (M n : ℕ) (s : V3) : ℝ :=
  VQ t s / t ^ M * (1 - (γ ^ n * Lam θ ζ s + Bn b0 γ n) / θ ^ M)

lemma VQ_le_tk (s : V3) (hs : RZ s) : VQ t s ≤ t ^ ((s.a - s.b) / 2) := by
  have ht := P.ht
  rcases hs with rfl | hs
  · simp [VQ]
  · obtain ⟨⟨-, h2, h3, -⟩, -, -⟩ := hs
    exact zle ht (by omega)

/-- **Top-class backward bound.** -/
theorem back_lower (M : ℕ) : ∀ (n : ℕ) (s : V3), RZ s → Fv t ^ n * Gf t θ ζ γ b0 M n s ≤ A (pt t) n s := by
  have ht := P.ht
  have h0 := t_pos ht
  have hθ0 : 0 < θ := by linarith [P.hθ1]
  have hb0 : 0 ≤ b0 := by rw [P.hb0]; linarith [P.hζ]
  have hγ0 := P.γ_pos
  intro n
  induction n with
  | zero =>
    intro s hs
    simp only [pow_zero, one_mul, A, Gf, Bn, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hV := V_pos ht s
    have hVk := VQ_le_tk P s hs
    obtain ⟨hL1, -⟩ := Lam_bounds P s
    have htM : 0 < t ^ M := pow_pos h0 M
    have hθM : 0 < θ ^ M := pow_pos hθ0 M
    set k := (s.a - s.b) / 2
    by_cases hk : k ≤ (M : ℤ)
    · have h1 : VQ t s ≤ t ^ M := by
        calc VQ t s ≤ t ^ k := hVk
          _ ≤ t ^ (M : ℤ) := zle ht hk
          _ = t ^ M := zpow_natCast t M
      have h2 : VQ t s / t ^ M ≤ 1 := by rw [div_le_one htM]; exact h1
      have h3 : 1 - Lam θ ζ s / θ ^ M ≤ 1 := by
        have : 0 ≤ Lam θ ζ s / θ ^ M := div_nonneg (le_trans (zpow_pos hθ0 _).le hL1) hθM.le
        linarith
      have h4 : 0 ≤ VQ t s / t ^ M := div_nonneg hV.le htM.le
      by_cases hneg : 0 ≤ 1 - Lam θ ζ s / θ ^ M
      · nlinarith
      · push_neg at hneg; nlinarith
    · push_neg at hk
      have h1 : θ ^ M ≤ θ ^ k := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by linarith [P.hθ1]) hk.le
      have h2 : 1 - Lam θ ζ s / θ ^ M ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hθM]; linarith
      have h4 : 0 ≤ VQ t s / t ^ M := div_nonneg hV.le htM.le
      nlinarith
  | succ n ih =>
    intro s hs
    obtain ⟨r1, r2⟩ := rz_c s hs
    have F := facts_all P s hs
    have i1 := ih (c1 s) (Or.inr r1)
    have i2 := ih (c2 s) (Or.inr r2)
    have w1 := wgt_nonneg ht s (c1 s)
    have w2 := wgt_nonneg ht s (c2 s)
    have hF := Fv_pos ht
    -- sum over the children
    have hsum : Fv t ^ (n + 1) * (Kt t (VQ t) s / t ^ M * (1 - (γ ^ n * ((γ * Lam θ ζ s + b0)) +
        Bn b0 γ n) / θ ^ M)) ≤ A (pt t) (n + 1) s := by
      have hA : A (pt t) (n + 1) s ≥ wgt (pt t) s (c1 s) * (Fv t ^ n * Gf t θ ζ γ b0 M n (c1 s)) +
          wgt (pt t) s (c2 s) * (Fv t ^ n * Gf t θ ζ γ b0 M n (c2 s)) := by
        simp only [A]; gcongr
      have hlin : wgt (pt t) s (c1 s) * (Fv t ^ n * Gf t θ ζ γ b0 M n (c1 s)) +
          wgt (pt t) s (c2 s) * (Fv t ^ n * Gf t θ ζ γ b0 M n (c2 s)) =
          Fv t ^ (n + 1) * (Kt t (VQ t) s / t ^ M * (1 - Bn b0 γ n / θ ^ M) -
            γ ^ n / (t ^ M * θ ^ M) * Kt t (fun c => VQ t c * Lam θ ζ c) s) := by
        unfold Gf Kt
        have := pow_pos (t_pos ht) M; have := pow_pos hθ0 M
        field_simp; ring
      have hL := F.hL
      have hc : 0 ≤ γ ^ n / (t ^ M * θ ^ M) := by positivity
      have hFn : 0 ≤ Fv t ^ (n + 1) := by positivity
      have key : Fv t ^ (n + 1) * (Kt t (VQ t) s / t ^ M * (1 - (γ ^ n * ((γ * Lam θ ζ s + b0)) +
          Bn b0 γ n) / θ ^ M)) ≤ Fv t ^ (n + 1) * (Kt t (VQ t) s / t ^ M * (1 - Bn b0 γ n / θ ^ M) -
            γ ^ n / (t ^ M * θ ^ M) * Kt t (fun c => VQ t c * Lam θ ζ c) s) := by
        apply mul_le_mul_of_nonneg_left _ hFn
        have e : Kt t (VQ t) s / t ^ M * (1 - (γ ^ n * ((γ * Lam θ ζ s + b0)) + Bn b0 γ n) / θ ^ M) =
            Kt t (VQ t) s / t ^ M * (1 - Bn b0 γ n / θ ^ M) -
              γ ^ n / (t ^ M * θ ^ M) * ((γ * Lam θ ζ s + b0) * Kt t (VQ t) s) := by
          have := pow_pos (t_pos ht) M; have := pow_pos hθ0 M
          field_simp; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left hL hc
        linarith
      linarith
    have hBn : Bn b0 γ (n + 1) = Bn b0 γ n + b0 * γ ^ n := by
      unfold Bn; rw [Finset.sum_range_succ]; ring
    have hpow : γ ^ (n + 1) = γ ^ n * γ := pow_succ γ n
    -- compare with `Gf (n+1) s`
    unfold Gf
    rw [hBn, hpow]
    set g := 1 - (γ ^ n * γ * Lam θ ζ s + (Bn b0 γ n + b0 * γ ^ n)) / θ ^ M
    have hg : g = 1 - (γ ^ n * ((γ * Lam θ ζ s + b0)) + Bn b0 γ n) / θ ^ M := by
      simp only [g]; ring
    have hVK : VQ t s ≤ Kt t (VQ t) s := by
      have h1 := F.hV
      have h2 : 0 ≤ (t - 1) * UQ t s * iBot s :=
        mul_nonneg (mul_nonneg (by linarith) (UQ_pos ht s).le) (iBot_nonneg P s)
      linarith
    have hFn : 0 ≤ Fv t ^ (n + 1) := by positivity
    have htM : 0 < t ^ M := pow_pos (t_pos ht) M
    by_cases hgn : 0 ≤ g
    · rw [hg] at hgn ⊢
      have : VQ t s / t ^ M * (1 - (γ ^ n * (γ * Lam θ ζ s + b0) + Bn b0 γ n) / θ ^ M) ≤
          Kt t (VQ t) s / t ^ M * (1 - (γ ^ n * (γ * Lam θ ζ s + b0) + Bn b0 γ n) / θ ^ M) := by
        apply mul_le_mul_of_nonneg_right _ hgn
        exact div_le_div_of_nonneg_right hVK htM.le
      calc Fv t ^ (n + 1) * (VQ t s / t ^ M * (1 - (γ ^ n * (γ * Lam θ ζ s + b0) + Bn b0 γ n) / θ ^ M))
          ≤ Fv t ^ (n + 1) * (Kt t (VQ t) s / t ^ M *
              (1 - (γ ^ n * (γ * Lam θ ζ s + b0) + Bn b0 γ n) / θ ^ M)) :=
            mul_le_mul_of_nonneg_left this hFn
        _ ≤ A (pt t) (n + 1) s := hsum
    · push_neg at hgn
      have hV := V_pos ht s
      have : Fv t ^ (n + 1) * (VQ t s / t ^ M * g) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos hFn
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hV.le htM.le) hgn.le
      linarith [A_nonneg ht (n + 1) s]

lemma Bn_le (n : ℕ) (hγ1 : γ < 1) : Bn b0 γ n ≤ b0 / (1 - γ) := by
  have hb0 : 0 ≤ b0 := by rw [P.hb0]; linarith [P.hζ, P.hθ1]
  have hγ0 := P.γ_pos
  unfold Bn
  rw [geom_sum_eq hγ1.ne, le_div_iff₀ (by linarith)]
  have : (γ ^ n - 1) / (γ - 1) * (1 - γ) = 1 - γ ^ n := by
    have : γ - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [mul_assoc, this]
  have : 0 ≤ γ ^ n := by positivity
  nlinarith

/-- **Theorem L in the parameter `t`** (given the auxiliary parameters). For `T ≤ N` with
`γ^{N-T} ζ θ^T ≤ θ^M/4` and `b0/(1-γ) ≤ θ^M/4`:
`E_y(N)/F^N ≥ (1/(2t^M))·(1 + (t-1)(((t-1)/2t)·T - 3))`. -/
theorem lower_core (hγ1 : γ < 1) (M N T : ℕ) (hTN : T ≤ N)
    (h1 : γ ^ (N - T) * (ζ * θ ^ T) ≤ θ ^ M / 4) (h2 : b0 / (1 - γ) ≤ θ ^ M / 4) :
    1 / (2 * t ^ M) * (1 + (t - 1) * ((t - 1) / (2 * t) * T - 3)) ≤ Ey (pt t) N / Fv t ^ N := by
  have ht := P.ht
  have h0 := t_pos ht
  have hθ0 : 0 < θ := by linarith [P.hθ1]
  have hθ1 : 1 ≤ θ := by linarith [P.hθ1]
  rw [Ey_Mu ht N]
  have hCK := Mu_A ht T (N - T)
  rw [show T + (N - T) = N by omega] at hCK
  have hA0 : A (pt t) N 0 / Fv t ^ N = Mu t N (fun _ => 1) := by
    rw [← Ey_Mu ht N, Ey_eq_A]; unfold pt; have := den_pos ht; positivity
  rw [← hA0, ← hCK]
  have hθM : 0 < θ ^ M := pow_pos hθ0 M
  have htM : 0 < t ^ M := pow_pos h0 M
  calc 1 / (2 * t ^ M) * (1 + (t - 1) * ((t - 1) / (2 * t) * T - 3))
      ≤ 1 / (2 * t ^ M) * Mu t T (VQ t) := by
        apply mul_le_mul_of_nonneg_left (Mu_V_lower P T) (by positivity)
    _ = Mu t T (fun s => 1 / (2 * t ^ M) * VQ t s) := (Mu_smul t T _ _).symm
    _ ≤ Mu t T (fun s => A (pt t) (N - T) s / Fv t ^ (N - T)) := by
        apply Mu_mono ht
        intro s hs ha
        have hb := back_lower P M (N - T) s hs
        have hF := pow_pos (Fv_pos ht) (N - T)
        rw [le_div_iff₀ hF]
        refine le_trans ?_ hb
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ hF.le
        -- `Gf ≥ VQ/(2 t^M)`
        unfold Gf
        obtain ⟨-, hL2⟩ := Lam_bounds P s
        have hk : (s.a - s.b) / 2 ≤ (T : ℤ) := by
          rcases hs with rfl | hs
          · simp
          · obtain ⟨⟨-, h2', h3', -⟩, -, -⟩ := hs; omega
        have hθk : θ ^ ((s.a - s.b) / 2) ≤ θ ^ T := by
          rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hθ1 hk
        have hζ := P.hζ
        have hLam : Lam θ ζ s ≤ ζ * θ ^ T := le_trans hL2 (mul_le_mul_of_nonneg_left hθk hζ.le)
        have hγn : 0 ≤ γ ^ (N - T) := pow_nonneg P.γ_pos.le _
        have hB := Bn_le P (N - T) hγ1
        have hsum : (γ ^ (N - T) * Lam θ ζ s + Bn b0 γ (N - T)) / θ ^ M ≤ 1 / 2 := by
          rw [div_le_iff₀ hθM]
          nlinarith [mul_le_mul_of_nonneg_left hLam hγn]
        have hV := V_pos ht s
        have : VQ t s / t ^ M * (1 / 2) ≤ VQ t s / t ^ M * (1 - (γ ^ (N - T) * Lam θ ζ s +
            Bn b0 γ (N - T)) / θ ^ M) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hV.le htM.le)
        have e : 1 / (2 * t ^ M) * VQ t s = VQ t s / t ^ M * (1 / 2) := by field_simp
        linarith

end asm

end MM33Q3
