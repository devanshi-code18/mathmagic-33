import MM33LD.W3
import NoisyTournaments.Bellman
import NoisyTournaments.NetDP

/-! # Win counts along a path, upsets from win counts (any `K`) -/

namespace MM33P2

open Finset NoisyTournament

/-! ## Win counts along a path (any `K`) -/

/-- win counts at the leaf of `ω`, starting from `w` -/
def finWins {K : ℕ} {α : Type} : {n : ℕ} → Strategy K α n → Wins K → (Fin n → Bool) → Wins K
  | _, .leaf _, w, _ => w
  | _, .game i j _ a b, w, ω =>
      if ω 0 then finWins a (addWin w i j) (Fin.tail ω) else finWins b (addWin w j i) (Fin.tail ω)

/-- upsets of `σ` in a win-count state: wins of a worse player over a better one -/
def ups {K : ℕ} (σ : Equiv.Perm (Fin K)) (w : Wins K) : ℕ :=
  ∑ a, ∑ b, if Better σ b a then w a b else 0

lemma ups_addWin {K : ℕ} (σ : Equiv.Perm (Fin K)) (w : Wins K) (i j : Fin K) :
    ups σ (addWin w i j) = ups σ w + if Better σ j i then 1 else 0 := by
  have h : ∀ a b, (if Better σ b a then addWin w i j a b else 0) =
      (if Better σ b a then w a b else 0) +
        (if a = i then (if b = j then (if Better σ j i then 1 else 0) else 0) else 0) := by
    intro a b
    unfold addWin
    by_cases ha : a = i <;> by_cases hb : b = j <;> subst_vars <;> simp_all
    · split_ifs <;> omega
  simp only [ups, h, Finset.sum_add_distrib]
  congr 1
  simp

lemma better_swap {K : ℕ} (σ : Equiv.Perm (Fin K)) {i j : Fin K} (h : i ≠ j) :
    Better σ j i ↔ ¬ Better σ i j := by
  unfold Better
  have : σ i ≠ σ j := fun e => h (σ.injective e)
  constructor
  · intro h1 h2; exact absurd (h1.trans h2) (lt_irrefl _)
  · intro h1; exact lt_of_le_of_ne (not_lt.1 h1) (Ne.symm this)

theorem ups_finalW {K : ℕ} {α : Type} (σ : Equiv.Perm (Fin K)) :
    ∀ {n : ℕ} (t : Strategy K α n) (w : Wins K) (ω : Fin n → Bool),
      ups σ (finWins t w ω) = ups σ w + t.upsets σ ω := by
  intro n t
  induction t with
  | leaf g => intro w ω; simp [finWins, Strategy.upsets]
  | @game n i j h a b iha ihb =>
    intro w ω
    by_cases h0 : ω 0 = true
    · simp only [finWins, Strategy.upsets, h0, ite_true, iha, ups_addWin]
      have := better_swap σ h
      by_cases hb : Better σ i j <;> simp [hb, this] <;> omega
    · simp only [finWins, Strategy.upsets, h0, Bool.false_eq_true, ite_false, ihb, ups_addWin]
      have := better_swap σ (Ne.symm h)
      by_cases hb : Better σ j i <;> simp [hb, this] <;> omega

lemma upsets_eq_ups {K : ℕ} {α : Type} (σ : Equiv.Perm (Fin K)) {n : ℕ} (t : Strategy K α n)
    (ω : Fin n → Bool) : t.upsets σ ω = ups σ (finWins t (fun _ _ => 0) ω) := by
  rw [ups_finalW]; simp [ups]

lemma finWins_diag {K : ℕ} {α : Type} {n : ℕ} (t : Strategy K α n) :
    ∀ (w : Wins K), (∀ a, w a a = 0) → ∀ (ω : Fin n → Bool) a, finWins t w ω a a = 0 := by
  induction t with
  | leaf g => intro w hw ω a; exact hw a
  | @game n i j h a b iha ihb =>
    intro w hw ω c
    simp only [finWins]
    split_ifs
    · exact iha _ (addWin_diag hw h) _ c
    · exact ihb _ (addWin_diag hw (Ne.symm h)) _ c

end MM33P2
