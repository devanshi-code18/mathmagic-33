import NoisyTournaments.Bellman

/-!
# Horizon "at most N" equals horizon "exactly N"

Padding a leaf with a dummy game (both children the same leaf) does not change the success
probability, so for `K ≥ 2` every strategy of depth `M ≤ N` has a depth-`N` strategy with the
same success. Hence the optimum over strategies of depth at most `N` equals the optimum over
depth exactly `N`.
-/

namespace NoisyTournament

open Finset

variable {K : ℕ} {α : Type}

/-- Pad every leaf with one dummy game between players `i` and `j`. -/
def Strategy.pad (i j : Fin K) (h : i ≠ j) : {n : ℕ} → Strategy K α n → Strategy K α (n + 1)
  | _, .leaf g => .game i j h (.leaf g) (.leaf g)
  | _, .game a b hab x y => .game a b hab (Strategy.pad i j h x) (Strategy.pad i j h y)

variable {F : Type*} [Field F]
variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]

lemma winProb_add_swap (p : F) (σ : Equiv.Perm (Fin K)) {i j : Fin K} (hij : i ≠ j) :
    winProb p σ i j + winProb p σ j i = 1 := by
  have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
  simp only [winProb, Better]
  rcases lt_or_gt_of_ne hσ with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

lemma stratVal_pad (p : F) (i j : Fin K) (h : i ≠ j) {n : ℕ} (t : Strategy K α n) (w : Wins K) :
    stratVal correct p (t.pad i j h) w = stratVal correct p t w := by
  induction t generalizing w with
  | leaf g =>
    simp only [Strategy.pad, stratVal, lik_addWin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs
    · rw [← mul_add, winProb_add_swap p σ h, mul_one]
    · simp
  | game a b hab x y ihx ihy =>
    simp only [Strategy.pad, stratVal, ihx, ihy]

theorem success_pad (p : F) (i j : Fin K) (h : i ≠ j) {n : ℕ} (t : Strategy K α n) :
    success correct p (t.pad i j h) = success correct p t := by
  rw [success_eq_stratVal, success_eq_stratVal, stratVal_pad]

/-- For `K ≥ 2`, every strategy of depth `M ≤ N` has a depth-`N` strategy with the same
success probability. -/
theorem exists_depth_eq (hK : 2 ≤ K) (p : F) {M N : ℕ} (hMN : M ≤ N) (t : Strategy K α M) :
    ∃ t' : Strategy K α N, success correct p t' = success correct p t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction k with
  | zero => exact ⟨t, rfl⟩
  | succ k ih =>
    obtain ⟨t', ht'⟩ := ih (Nat.le_add_right _ _)
    refine ⟨t'.pad ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]), ?_⟩
    rw [success_pad, ht']

variable [LinearOrder F]

/-- **At most N = exactly N**: if `v` is the optimum over horizon exactly `N` (and `K ≥ 2`), then
it is also the optimum over all strategies of depth at most `N`. -/
theorem isOptimal_atMost (hK : 2 ≤ K) {p : F} {N : ℕ} {v : F} (h : IsOptimal correct p N v) :
    (∀ M ≤ N, ∀ t : Strategy K α M, success correct p t ≤ v) ∧
      ∃ t : Strategy K α N, success correct p t = v := by
  refine ⟨fun M hM t => ?_, h.2⟩
  obtain ⟨t', ht'⟩ := exists_depth_eq correct hK p hM t
  rw [← ht']
  exact h.1 t'

end NoisyTournament
