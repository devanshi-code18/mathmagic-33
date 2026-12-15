module

public import Mathlib

/-!
# `canReach` and `g(K)` (`gNR`)

Moved here from `MM33LB/Bound.lean` unchanged (same names, namespace `NoisyTournament.LB`) so that Lean `module`s (the sharded g(17) certificate) can state results about `gNR`. `MM33LB/Bound.lean` imports this file.
-/

@[expose] public section

namespace NoisyTournament
namespace LB

open Finset

variable {K : ℕ}

/-- `canReach E n`: from consistent set `E`, a non-redundant strategy of `n` more games. -/
def canReach : Finset (Equiv.Perm (Fin K)) → ℕ → Prop
  | E, 0 => E.Nonempty
  | E, n + 1 => ∃ i j : Fin K, canReach (E.filter fun σ => σ i < σ j) n ∧
      canReach (E.filter fun σ => σ j < σ i) n

theorem canReach_nonempty : ∀ {n : ℕ} {E : Finset (Equiv.Perm (Fin K))},
    canReach E n → E.Nonempty
  | 0, _, h => h
  | _ + 1, _, ⟨_, _, h, _⟩ => (canReach_nonempty h).mono (filter_subset _ _)

theorem canReach_of_succ : ∀ {n : ℕ} {E : Finset (Equiv.Perm (Fin K))},
    canReach E (n + 1) → canReach E n
  | 0, _, ⟨_, _, h, _⟩ => (canReach_nonempty h).mono (filter_subset _ _)
  | _ + 1, _, ⟨i, j, h1, h2⟩ => ⟨i, j, canReach_of_succ h1, canReach_of_succ h2⟩

theorem canReach_mono {E : Finset (Equiv.Perm (Fin K))} {m n : ℕ} (hmn : m ≤ n)
    (h : canReach E n) : canReach E m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (by omega) (canReach_of_succ (by simpa [Nat.add_assoc] using h))

/-- Volume bound: a non-redundant strategy of depth `n` needs `2^n` consistent orders. -/
theorem two_pow_le_card_of_canReach : ∀ {n : ℕ} {E : Finset (Equiv.Perm (Fin K))},
    canReach E n → 2 ^ n ≤ E.card
  | 0, _, h => by simpa using h.card_pos
  | n + 1, E, ⟨i, j, h1, h2⟩ => by
      have c1 := two_pow_le_card_of_canReach h1
      have c2 := two_pow_le_card_of_canReach h2
      have hsub : (E.filter fun σ => σ j < σ i) ⊆ E.filter fun σ => ¬ σ i < σ j := by
        intro σ hσ
        simp only [mem_filter] at hσ ⊢
        exact ⟨hσ.1, not_lt.2 hσ.2.le⟩
      have := Finset.card_le_card hsub
      have := Finset.card_filter_add_card_filter_not (s := E) (fun σ => σ i < σ j)
      rw [pow_succ]
      omega

/-- Two distinct orders disagree on some pair. -/
theorem exists_inverted_pair {σ τ : Equiv.Perm (Fin K)} (h : σ ≠ τ) :
    ∃ i j : Fin K, σ i < σ j ∧ τ j < τ i := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  apply h
  set f : Equiv.Perm (Fin K) := τ * σ.symm with hf
  have fapp : ∀ x, f x = τ (σ.symm x) := fun x => rfl
  have hmono : StrictMono f := by
    intro x y hxy
    have h1 := hne (σ.symm x) (σ.symm y) (by simpa using hxy)
    rw [fapp, fapp]
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : σ.symm x = σ.symm y := τ.injective h1
      have : x = y := σ.symm.injective this
      exact absurd hxy (by rw [this]; exact lt_irrefl _)
  have hinv : StrictMono f.symm := by
    intro x y hxy
    by_contra hc
    have := hmono.monotone (not_lt.1 hc)
    simp only [Equiv.apply_symm_apply] at this
    exact absurd hxy (not_lt.2 this)
  have hid : ∀ x, f x = x := by
    intro x
    have a1 : x ≤ f x := hmono.le_apply
    have a2 : f x ≤ f (f.symm x) := hmono.monotone hinv.le_apply
    simp only [Equiv.apply_symm_apply] at a2
    exact le_antisymm a2 a1
  ext x
  have := hid (σ x)
  rw [fapp, Equiv.symm_apply_apply] at this
  rw [this]

/-- A consistent set with at least two orders admits a non-redundant game. -/
theorem canReach_one_of_two_le_card {E : Finset (Equiv.Perm (Fin K))} (h : 2 ≤ E.card) :
    canReach E 1 := by
  obtain ⟨σ, hσ, τ, hτ, hne⟩ := Finset.one_lt_card.1 h
  obtain ⟨i, j, h1, h2⟩ := exists_inverted_pair hne
  exact ⟨i, j, ⟨σ, by simp [hσ, h1]⟩, ⟨τ, by simp [hτ, h2]⟩⟩

theorem canReach_zero_iff {E : Finset (Equiv.Perm (Fin K))} : canReach E 0 ↔ E.Nonempty :=
  Iff.rfl

theorem canReach_one_iff {E : Finset (Equiv.Perm (Fin K))} : canReach E 1 ↔ 2 ≤ E.card := by
  constructor
  · intro h
    have := two_pow_le_card_of_canReach h
    simpa using this
  · exact canReach_one_of_two_le_card

/-- Invariance under relabelling the players. -/
theorem canReach_relabel (π : Equiv.Perm (Fin K)) : ∀ {n : ℕ} {E : Finset (Equiv.Perm (Fin K))},
    canReach E n → canReach (univ.filter fun τ => τ * π ∈ E) n
  | 0, E, ⟨σ, hσ⟩ => ⟨σ * π⁻¹, by simp [hσ]⟩
  | n + 1, E, ⟨i, j, h1, h2⟩ => by
      refine ⟨π i, π j, ?_, ?_⟩
      · have e : ((univ.filter fun τ => τ * π ∈ E).filter fun τ => τ (π i) < τ (π j)) =
            univ.filter fun τ => τ * π ∈ E.filter (fun σ => σ i < σ j) := by
          ext τ; simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [e]; exact canReach_relabel π h1
      · have e : ((univ.filter fun τ => τ * π ∈ E).filter fun τ => τ (π j) < τ (π i)) =
            univ.filter fun τ => τ * π ∈ E.filter (fun σ => σ j < σ i) := by
          ext τ; simp only [mem_filter, mem_univ, true_and, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [e]; exact canReach_relabel π h2

open Classical in
/-- `g(K)`: the largest depth reachable by a non-redundant comparison strategy from the
empty-information state (`2^g ≤ K!`, so `K!` bounds the search). -/
noncomputable def gNR (K : ℕ) : ℕ :=
  Nat.findGreatest (fun n => canReach (univ : Finset (Equiv.Perm (Fin K))) n) K.factorial

theorem two_pow_le_factorial_of_canReach {n : ℕ}
    (h : canReach (univ : Finset (Equiv.Perm (Fin K))) n) : 2 ^ n ≤ K.factorial := by
  have := two_pow_le_card_of_canReach h
  simpa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using this

theorem canReach_univ_iff {n : ℕ} :
    canReach (univ : Finset (Equiv.Perm (Fin K))) n ↔ n ≤ gNR K := by
  classical
  constructor
  · intro h
    have h2 := two_pow_le_factorial_of_canReach h
    have hn : n ≤ K.factorial := (Nat.lt_two_pow_self).le.trans h2
    unfold gNR
    exact Nat.le_findGreatest hn h
  · intro h
    have h0 : canReach (univ : Finset (Equiv.Perm (Fin K))) 0 := ⟨1, mem_univ _⟩
    have hg : canReach (univ : Finset (Equiv.Perm (Fin K))) (gNR K) := by
      unfold gNR
      exact Nat.findGreatest_spec (Nat.zero_le _) h0
    exact canReach_mono h hg

theorem gNR_spec : canReach (univ : Finset (Equiv.Perm (Fin K))) (gNR K) ∧
    ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) (gNR K + 1) := by
  refine ⟨canReach_univ_iff.2 le_rfl, fun h => ?_⟩
  have := canReach_univ_iff.1 h
  omega

/-- `2^g(K) ≤ K!`. -/
theorem two_pow_gNR_le : 2 ^ gNR K ≤ K.factorial :=
  two_pow_le_factorial_of_canReach gNR_spec.1

/-- `g` is determined by a reachable depth and an unreachable next depth. -/
theorem gNR_eq_of {t : ℕ} (h1 : canReach (univ : Finset (Equiv.Perm (Fin K))) t)
    (h2 : ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) (t + 1)) : gNR K = t := by
  have a := canReach_univ_iff.1 h1
  have b : ¬ t + 1 ≤ gNR K := fun h => h2 (canReach_univ_iff.2 h)
  omega

end LB
end NoisyTournament

end
