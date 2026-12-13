import MM33P3.Poset.OsumCard
import MM33LB.GCert.Check

/-!
# P3: the loss is unbounded for general posets (T4's P7)

`Λ = {0 < 1, 2}` on `Fin 3` has `e(Λ) = 3` and `f(Λ) = 1`. Its `r`-fold ordinal sum `Λ^{⊕r}`
(on `Fin (3r)`) has `f = r` (Theorem A), `e = 3^r`, and loss `r (log₂ 3 − 1)`, which is unbounded.
-/

namespace NoisyTournament.P3

open Finset NoisyTournament.LB NoisyTournament.LB.GCert

/-- `Λ`: `0 < 1`, `2` incomparable to both. -/
def lam3 : Fin 3 → Fin 3 → Prop := fun i j => i = 0 ∧ j = 1

theorem Ext_lam3 : Ext lam3 = univ.filter fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 1 := by
  ext σ
  simp only [mem_Ext, lam3, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact h 0 1 ⟨rfl, rfl⟩
  · rintro h i j ⟨rfl, rfl⟩; exact h

theorem card_Ext_lam3 : (Ext lam3).card = 3 := by
  rw [Ext_lam3]
  have hsplit := card_split (univ : Finset (Equiv.Perm (Fin 3))) (a := 0) (b := 1) (by decide)
  have hsym : (univ.filter fun σ : Equiv.Perm (Fin 3) => σ 1 < σ 0).card =
      (univ.filter fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 1).card := by
    apply Finset.card_bij (fun σ _ => σ * Equiv.swap 0 1)
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hσ ⊢
      simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hσ
    · intro σ _ τ _ h
      exact mul_right_cancel h
    · intro τ hτ
      refine ⟨τ * Equiv.swap 0 1, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply] at hτ ⊢
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hτ
      · simp [mul_assoc]
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsplit
  norm_num [Nat.factorial] at hsplit
  omega

theorem Ext_lam3_nonempty : (Ext lam3).Nonempty := by
  rw [← Finset.card_pos, card_Ext_lam3]; norm_num

/-- `f(Λ) = 1`. -/
theorem fR_lam3 : fR lam3 = 1 := by
  apply le_antisymm
  · have := two_pow_fE_le Ext_lam3_nonempty
    rw [card_Ext_lam3] at this
    by_contra h
    have : 2 ^ 2 ≤ 2 ^ fR lam3 := Nat.pow_le_pow_right (by norm_num) (by unfold fR at h ⊢; omega)
    unfold fR at *
    omega
  · exact le_fE_of_canReach (canReach_one_of_two_le_card (by rw [card_Ext_lam3]; norm_num))

/-- `Λ^{⊕r}` on `Fin (3r)`. -/
def lamPow : (r : ℕ) → Fin (3 * r) → Fin (3 * r) → Prop
  | 0 => fun _ _ => False
  | r + 1 => osum (lamPow r) lam3

theorem Ext_lamPow_nonempty : ∀ r, (Ext (lamPow r)).Nonempty
  | 0 => by rw [lamPow, Ext_empty_rel]; exact ⟨1, mem_univ _⟩
  | r + 1 => Ext_osum_nonempty_iff.2 ⟨Ext_lamPow_nonempty r, Ext_lam3_nonempty⟩

/-- `f(Λ^{⊕r}) = r` (Theorem A). -/
theorem fR_lamPow : ∀ r, fR (lamPow r) = r
  | 0 => by
      apply fE_eq_zero_of_card_le_one
      rw [show lamPow 0 = fun _ _ => False from rfl, Ext_empty_rel, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
      simp
  | r + 1 => by
      rw [lamPow, fR_osum (Ext_lamPow_nonempty r) Ext_lam3_nonempty, fR_lamPow r, fR_lam3]

/-- `e(Λ^{⊕r}) = 3^r`. -/
theorem card_Ext_lamPow : ∀ r, (Ext (lamPow r)).card = 3 ^ r
  | 0 => by rw [lamPow, Ext_empty_rel]; simp
  | r + 1 => by rw [lamPow, card_Ext_osum, card_Ext_lamPow r, card_Ext_lam3, pow_succ]

/-- `λ(Λ^{⊕r}) = r (log₂ 3 − 1)`. -/
theorem loss_lamPow (r : ℕ) : loss (lamPow r) = r * (Real.logb 2 3 - 1) := by
  rw [loss, card_Ext_lamPow, fR_lamPow]
  push_cast
  rw [Real.logb_pow]
  ring

/-- **P7: the loss is unbounded for general posets.** For every bound `B` there is a poset
(`Λ^{⊕r}`) with loss `log₂ e(P) − f(P) > B`. -/
theorem loss_unbounded (B : ℝ) : ∃ r : ℕ, B < loss (lamPow r) := by
  have hpos : 0 < Real.logb 2 3 - 1 := by
    have : (1 : ℝ) < Real.logb 2 3 := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
    linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (B / (Real.logb 2 3 - 1))
  refine ⟨r, ?_⟩
  rw [loss_lamPow]
  rwa [div_lt_iff₀ hpos] at hr

end NoisyTournament.P3
