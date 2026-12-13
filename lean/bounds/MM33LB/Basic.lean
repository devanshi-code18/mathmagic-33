import NoisyTournaments.Defs

/-!
# LB basics: recursive form of the success probability, weighted sums

`succ p pay t σ` is the expected leaf payoff of `t` given the true order `σ`, computed
recursively. `succ_ind_eq` proves it equals LA's explicit path sum for an indicator payoff,
and `success_eq` rewrites LA's `success` through it. `Gw p pay t w = Σ_σ w σ * succ p pay t σ`
(weighted sum, `w` an unnormalised posterior) splits at the root game (`Gw_game`).
-/

namespace NoisyTournament
namespace LB

open Finset

variable {K : ℕ} {α : Type} {F : Type*} [Field F]

/-- Expected leaf payoff of strategy `t` given the true order `σ` (recursive form). -/
def succ (p : F) (pay : α → Equiv.Perm (Fin K) → F) :
    {n : ℕ} → Strategy K α n → Equiv.Perm (Fin K) → F
  | _, .leaf g, σ => pay g σ
  | _, .game i j _ a b, σ => winProb p σ i j * succ p pay a σ + winProb p σ j i * succ p pay b σ

/-- Indicator payoff of a correctness predicate. -/
def ind (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)] :
    α → Equiv.Perm (Fin K) → F :=
  fun g σ => if correct g σ then 1 else 0

theorem succ_ind_eq (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
    (p : F) : ∀ {n : ℕ} (t : Strategy K α n) (σ : Equiv.Perm (Fin K)),
      succ p (ind correct) t σ =
        ∑ ω : Fin n → Bool, if correct (t.leafGuess ω) σ then pathProb p σ t ω else 0
  | _, .leaf g, σ => by
      simp only [succ, ind, Strategy.leafGuess, pathProb, Finset.univ_unique, Finset.sum_singleton]
      by_cases h : correct g σ <;> simp [h]
  | _, .game i j h a b, σ => by
      rw [succ, succ_ind_eq correct p a σ, succ_ind_eq correct p b σ]
      rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Fin.consEquiv, Strategy.leafGuess, pathProb, Finset.mul_sum, mul_ite]

theorem success_eq (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
    (p : F) {N : ℕ} (t : Strategy K α N) :
    success correct p t = (∑ σ, succ p (ind correct) t σ) / (K.factorial : F) := by
  simp [success, succ_ind_eq, div_eq_inv_mul]

/-- Weighted sum `Σ_σ w σ * succ p pay t σ`. -/
def Gw (p : F) (pay : α → Equiv.Perm (Fin K) → F) {n : ℕ} (t : Strategy K α n)
    (w : Equiv.Perm (Fin K) → F) : F :=
  ∑ σ, w σ * succ p pay t σ

theorem Gw_leaf (p : F) (pay : α → Equiv.Perm (Fin K) → F) (g : α) (w : Equiv.Perm (Fin K) → F) :
    Gw p pay (.leaf g : Strategy K α 0) w = ∑ σ, w σ * pay g σ := rfl

theorem Gw_game (p : F) (pay : α → Equiv.Perm (Fin K) → F) {n : ℕ} (i j : Fin K) (h : i ≠ j)
    (a b : Strategy K α n) (w : Equiv.Perm (Fin K) → F) :
    Gw p pay (.game i j h a b) w =
      Gw p pay a (fun σ => w σ * winProb p σ i j) + Gw p pay b (fun σ => w σ * winProb p σ j i) := by
  simp only [Gw, succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem success_eq_Gw (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
    (p : F) {N : ℕ} (t : Strategy K α N) :
    success correct p t = Gw p (ind correct) t (fun _ => 1) / (K.factorial : F) := by
  simp [success_eq, Gw]

/-- Ranking payoff. -/
abbrev payR : Equiv.Perm (Fin K) → Equiv.Perm (Fin K) → F := ind RankCorrect

/-- Winner payoff. -/
abbrev payW : Fin K → Equiv.Perm (Fin K) → F := ind WinnerCorrect

theorem Gw_leaf_R (p : F) (τ : Equiv.Perm (Fin K)) (w : Equiv.Perm (Fin K) → F) :
    Gw p payR (.leaf τ : Strategy K _ 0) w = w τ := by
  rw [Gw_leaf, Finset.sum_eq_single τ]
  · simp [ind, RankCorrect]
  · intro b _ hb
    simp [ind, RankCorrect, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ τ) h

theorem winProb_of_lt (p : F) {σ : Equiv.Perm (Fin K)} {i j : Fin K} (h : σ i < σ j) :
    winProb p σ i j = p := if_pos h

theorem winProb_of_not_lt (p : F) {σ : Equiv.Perm (Fin K)} {i j : Fin K} (h : ¬ σ i < σ j) :
    winProb p σ i j = 1 - p := if_neg h

section Ordered

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem winProb_nonneg {p : F} (hq : 0 ≤ 1 - p) (hp : 1 - p ≤ p) (σ : Equiv.Perm (Fin K))
    (i j : Fin K) : 0 ≤ winProb p σ i j := by
  unfold winProb; split_ifs <;> linarith

theorem winProb_le {p : F} (hp : 1 - p ≤ p) (σ : Equiv.Perm (Fin K)) (i j : Fin K) :
    winProb p σ i j ≤ p := by
  unfold winProb; split_ifs <;> linarith

end Ordered

end LB
end NoisyTournament
