import MM33Q3.Lower2

/-!
# Q3 Part 7 (Theorem L, III): assembly

`1 - P*_R(3,N) ≥ c·N·F^N` for all `N ≥ N₀`.
-/

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace MM33Q3

open MM33K3 NoisyTournament Finset

section asm
variable {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0)
include P

lemma Phat_le_of {f : V3 → ℝ} {x : V3} {G : ℝ} (h : Kt t (fun c => UQ t c * f c) x ≤ G * Kt t (UQ t) x) :
    Phat t f x ≤ G := by
  unfold Phat; rw [div_le_iff₀ (KtU_pos P.ht x)]; exact h

lemma Psi_nonneg (s : V3) : 0 ≤ Psi t s := (zpow_pos (t_pos P.ht) _).le
lemma Phi_nonneg (s : V3) : 0 ≤ Phi t s := (zpow_pos (t_pos P.ht) _).le
lemma iBot_nonneg (s : V3) : 0 ≤ iBot s := by unfold iBot; split_ifs <;> norm_num
lemma iTop_nonneg (s : V3) : 0 ≤ iTop s := by unfold iTop; split_ifs <;> norm_num
lemma yR_nonneg (s : V3) (hs : RZ s) : 0 ≤ yR s := by
  rcases hs with rfl | hs
  · simp [yR]
  · obtain ⟨-, h2, h3, -⟩ := hs.1; unfold yR; exact_mod_cast (show (0 : ℤ) ≤ s.b by omega)

/-- `Σ Nu(Ψ·1_bot) ≤ (t+1)/(t-1)` -/
lemma sum_psi_bot (T : ℕ) :
    (t - 1) / (t + 1) * ∑ s ∈ range T, Nu t s (fun x => Psi t x * iBot x) ≤ 1 := by
  have ht := P.ht
  have h := Nu_tel t (Psi t) T
  have hnn : 0 ≤ Nu t T (Psi t) := by
    have := Nu_mono ht T (fun _ => 0) (Psi t) (fun s _ => Psi_nonneg P s)
    rwa [Nu_const ht T 0] at this
  have hstep : ∀ s ∈ range T, Nu t s (fun x => Phat t (Psi t) x - Psi t x) ≤
      -((t - 1) / (t + 1)) * Nu t s (fun x => Psi t x * iBot x) := by
    intro s _
    rw [← Nu_smul]
    apply Nu_mono ht
    intro x hx
    have := Phat_le_of P ((facts_all P x hx).hPsi)
    have e : Phat t (Psi t) x - Psi t x ≤ -((t - 1) / (t + 1)) * (Psi t x * iBot x) := by linarith
    exact e
  have h0 : Psi t 0 = 1 := by simp [Psi]
  have := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at this
  linarith

/-- `Σ Nu(1_top) ≤ 4t/(t-1)` -/
lemma sum_top (T : ℕ) : (t - 1) / (2 * t) * ∑ s ∈ range T, Nu t s iTop ≤ 2 := by
  have ht := P.ht
  have h := Nu_tel t (Phi t) T
  have hnn : 0 ≤ Nu t T (Phi t) := by
    have := Nu_mono ht T (fun _ => 0) (Phi t) (fun s _ => Phi_nonneg P s)
    rwa [Nu_const ht T 0] at this
  have hstep : ∀ s ∈ range T, Nu t s (fun x => Phat t (Phi t) x - Phi t x) ≤
      (t - 1) / (t + 1) * Nu t s (fun x => Psi t x * iBot x) - (t - 1) / (2 * t) * Nu t s iTop := by
    intro s _
    have hg : Nu t s (fun x => (t - 1) / (t + 1) * (Psi t x * iBot x) - (t - 1) / (2 * t) * iTop x) =
        (t - 1) / (t + 1) * Nu t s (fun x => Psi t x * iBot x) - (t - 1) / (2 * t) * Nu t s iTop := by
      rw [Nu_sub, Nu_smul, Nu_smul]
    rw [← hg]
    apply Nu_mono ht
    intro x hx
    have := Phat_le_of P ((facts_all P x hx).hPhi)
    linarith
  have h0 : Phi t 0 = 1 := by simp [Phi]
  have := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  have hb := sum_psi_bot P T
  linarith

lemma Nu_root_succ (n : ℕ) : Nu t (n + 1) iRoot = 0 := by
  have ht := P.ht
  simp only [Nu]
  have : ∀ s, RZ s → Phat t iRoot s = 0 := by
    intro s hs
    obtain ⟨r1, r2⟩ := rz_c s hs
    have n1 : iRoot (c1 s) = 0 := by
      unfold iRoot; rw [if_neg]; intro h; have := r1.2.2; rw [h] at this; simp at this
    have n2 : iRoot (c2 s) = 0 := by
      unfold iRoot; rw [if_neg]; intro h; have := r2.2.2; rw [h] at this; simp at this
    unfold Phat Kt; simp only [n1, n2, mul_zero, add_zero, zero_div]
  have a := Nu_mono ht n (Phat t iRoot) (fun _ => 0) (fun s hs => (this s hs).le)
  have b := Nu_mono ht n (fun _ => 0) (Phat t iRoot) (fun s hs => (this s hs).ge)
  have c := Nu_const ht n 0
  linarith

lemma sum_root (T : ℕ) : ∑ s ∈ range T, Nu t s iRoot ≤ 1 := by
  rcases T with _ | T
  · simp
  · rw [Finset.sum_range_succ']
    have : ∀ s ∈ range T, Nu t (s + 1) iRoot = 0 := fun s _ => Nu_root_succ P s
    rw [Finset.sum_eq_zero this]
    simp [Nu, iRoot]

/-- **Lemma A**: `Σ_{s<T} Nu(1_bot) ≥ ((t-1)/2t)·T - 3`. -/
lemma sum_bot (T : ℕ) : (t - 1) / (2 * t) * T - 3 ≤ ∑ s ∈ range T, Nu t s iBot := by
  have ht := P.ht
  have h0t := t_pos ht
  have h := Nu_tel t yR T
  have hnn : 0 ≤ Nu t T yR := by
    have := Nu_mono ht T (fun _ => 0) yR (fun s hs => yR_nonneg P s hs)
    rwa [Nu_const ht T 0] at this
  have hstep : ∀ s ∈ range T, Nu t s (fun x => Phat t yR x - yR x) ≤
      -((t - 1) / (t + 1)) + 2 * t / (t + 1) * (Nu t s iBot + Nu t s iRoot) +
        (t - 1) / (t + 1) * Nu t s iTop := by
    intro s _
    have hg : Nu t s (fun x => -((t - 1) / (t + 1)) + 2 * t / (t + 1) * (iBot x + iRoot x) +
        (t - 1) / (t + 1) * iTop x) = -((t - 1) / (t + 1)) + 2 * t / (t + 1) * (Nu t s iBot + Nu t s iRoot) +
        (t - 1) / (t + 1) * Nu t s iTop := by
      rw [Nu_add, Nu_add, Nu_const ht, Nu_smul, Nu_smul, Nu_add]
    rw [← hg]
    apply Nu_mono ht
    intro x hx
    have := Phat_le_of P ((facts_all P x hx).hy)
    linarith
  have hy0 : yR 0 = 0 := by simp [yR]
  have hs := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  have hT := sum_top P T
  have hR := sum_root P T
  have hc : 0 < t - 1 := by linarith
  have k1 : ∑ s ∈ range T, Nu t s iTop ≤ 4 * t / (t - 1) := by
    rw [le_div_iff₀ hc]
    have e : (t - 1) / (2 * t) * (∑ s ∈ range T, Nu t s iTop) =
        (t - 1) * (∑ s ∈ range T, Nu t s iTop) / (2 * t) := by ring
    rw [e, div_le_iff₀ (by positivity)] at hT
    linarith
  -- 0 ≤ -(t-1)/(t+1) T + 2t/(t+1)(Σbot + Σroot) + (t-1)/(t+1) Σtop
  have key : (t - 1) * T ≤ 2 * t * (∑ s ∈ range T, Nu t s iBot + 1) +
      (t - 1) * (4 * t / (t - 1)) := by
    have e1 : 0 ≤ (T : ℝ) * -((t - 1) / (t + 1)) + 2 * t / (t + 1) * (∑ s ∈ range T, Nu t s iBot +
        ∑ s ∈ range T, Nu t s iRoot) + (t - 1) / (t + 1) * ∑ s ∈ range T, Nu t s iTop := by linarith
    have e2 : ((T : ℝ) * -((t - 1) / (t + 1)) + 2 * t / (t + 1) * (∑ s ∈ range T, Nu t s iBot +
        ∑ s ∈ range T, Nu t s iRoot) + (t - 1) / (t + 1) * ∑ s ∈ range T, Nu t s iTop) * (t + 1) =
        -(t - 1) * T + 2 * t * (∑ s ∈ range T, Nu t s iBot + ∑ s ∈ range T, Nu t s iRoot) +
          (t - 1) * ∑ s ∈ range T, Nu t s iTop := by field_simp
    have e3 := mul_nonneg e1 (by linarith : (0 : ℝ) ≤ t + 1)
    rw [e2] at e3
    nlinarith [mul_le_mul_of_nonneg_left k1 hc.le]
  have e4 : (t - 1) * (4 * t / (t - 1)) = 4 * t := by field_simp
  rw [e4] at key
  rw [div_mul_eq_mul_div, div_sub' (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

end asm

end MM33Q3
