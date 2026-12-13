module

public import LE.Converse
public import NoisyTournaments.Defs

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE

/-- Normalize first-named-player conventions without changing the underlying strategy.
At a node presented in reverse label order, both the pair and children are reversed. -/
def normalize {K : ℕ} {A : Type} : {n : ℕ} → NoisyTournament.Strategy K A n → Strategy K n A
  | _, .leaf a => .leaf a
  | _, .game i j h l r =>
    if hij : i < j then .node ⟨(i,j),hij⟩ (normalize r) (normalize l)
    else .node ⟨(j,i),lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm h)⟩ (normalize l) (normalize r)

/-- Present an already normalized strategy in the shared model. -/
def toShared {K : ℕ} {A : Type} : {n : ℕ} → Strategy K n A → NoisyTournament.Strategy K A n
  | _, .leaf a => .leaf a
  | _, .node e l r => .game e.val.1 e.val.2 e.prop.ne (toShared r) (toShared l)

theorem normalize_toShared {K N : ℕ} {A : Type} (t : Strategy K N A) : normalize (toShared t) = t := by
  induction t with
  | leaf => simp [normalize, toShared]
  | node e l r ihl ihr => simp [normalize, toShared, e.prop, ihl, ihr]

private lemma bias_eq_winProb {K : ℕ} (p : ℝ) (s : Order K) (e : Pair K) :
    truthBias p s e = NoisyTournament.winProb p s e.val.1 e.val.2 := by
  by_cases h : s e.val.1 < s e.val.2 <;>
    simp [truthBias, honest, NoisyTournament.winProb, NoisyTournament.Better, h]

private lemma winProb_compl {K : ℕ} (p : ℝ) (s : Order K) {i j : Fin K} (h : i ≠ j) :
    1 - NoisyTournament.winProb p s i j = NoisyTournament.winProb p s j i := by
  have hs := s.injective.ne h
  have he : s i < s j ∨ s j < s i := lt_or_gt_of_ne hs
  rcases he with he|he
  · simp [NoisyTournament.winProb, NoisyTournament.Better, he, not_lt_of_gt he]
  · simp [NoisyTournament.winProb, NoisyTournament.Better, he, not_lt_of_gt he]

private def sharedExpect {K N : ℕ} {A : Type} (p : ℝ) (s : Order K)
    (t : NoisyTournament.Strategy K A N) (f : A → ℝ) : ℝ :=
  ∑ z, NoisyTournament.pathProb p s t z * f (t.leafGuess z)

private lemma sharedExpect_game {K N : ℕ} {A : Type} (p : ℝ) (s : Order K)
    {i j : Fin K} (h : i ≠ j) (l r : NoisyTournament.Strategy K A N) (f : A → ℝ) :
    sharedExpect p s (.game i j h l r) f =
      NoisyTournament.winProb p s j i * sharedExpect p s r f +
      NoisyTournament.winProb p s i j * sharedExpect p s l f := by
  unfold sharedExpect
  rw [sum_path_succ, Finset.mul_sum, Finset.mul_sum]
  simp [NoisyTournament.Strategy.leafGuess, NoisyTournament.pathProb, mul_assoc]

private lemma expect_normalize {K N : ℕ} {A : Type} (p : ℝ) (s : Order K)
    (t : NoisyTournament.Strategy K A N) (f : A → ℝ) :
    (normalize t).expect (truthBias p s) (fun z => f ((normalize t).guess z)) = sharedExpect p s t f := by
  induction t with
  | leaf a =>
      rw [normalize, Tree.expect_leaf]
      unfold sharedExpect
      rw [sum_path_zero]
      simp [NoisyTournament.pathProb, NoisyTournament.Strategy.leafGuess, Tree.guess]
  | game i j h l r ihl ihr =>
      rw [sharedExpect_game]
      by_cases hij : i < j
      · rw [normalize, dite_eq_left hij, Tree.expect_node]
        simp only [Tree.guess, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte]
        rw [ihl, ihr, bias_eq_winProb, winProb_compl p s h]
      · rw [normalize, dite_eq_right hij, Tree.expect_node]
        simp only [Tree.guess, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte]
        rw [ihl, ihr, bias_eq_winProb, winProb_compl p s h.symm, add_comm]

theorem success_normalize {K N : ℕ} {A : Type} [DecidableEq A] (p : ℝ)
    (t : NoisyTournament.Strategy K A N) (correct : Order K → A) :
    success p (normalize t) correct = NoisyTournament.success (fun g s => g = correct s) p t := by
  unfold success NoisyTournament.success
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  have h := expect_normalize p s t (fun g => if g = correct s then 1 else 0)
  unfold Tree.expect sharedExpect at h
  have one_ite (v : ℝ) (g : A) : v*(if g = correct s then 1 else 0) =
      if g = correct s then v else 0 := by split <;> simp
  simpa only [one_ite, likelihood] using h

private lemma rankCorrect_iff {K : ℕ} (g s : Order K) :
    NoisyTournament.RankCorrect g s ↔ g = s := Iff.rfl

private lemma winnerCorrect_iff {K : ℕ} (hK : 0 < K) (g : Fin K) (s : Order K) :
    NoisyTournament.WinnerCorrect g s ↔ g = first hK s := by
  unfold NoisyTournament.WinnerCorrect first
  rw [Equiv.eq_symm_apply, Fin.ext_iff]

theorem ranking_success_normalize {K N : ℕ} (p : ℝ) (t : NoisyTournament.Strategy K (Order K) N) :
    success p (normalize t) id = NoisyTournament.successR p t := by
  rw [success_normalize]
  rfl

theorem winner_success_normalize {K N : ℕ} (hK : 0 < K) (p : ℝ)
    (t : NoisyTournament.Strategy K (Fin K) N) :
    success p (normalize t) (first hK) = NoisyTournament.successW p t := by
  rw [success_normalize]
  unfold NoisyTournament.successW NoisyTournament.success
  simp only [winnerCorrect_iff hK]

/-- Universal winner converse stated directly in the shared model. -/
theorem shared_winner_error_lower {K N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (t : NoisyTournament.Strategy K (Fin K) N) :
    Real.exp (-(N:ℝ)*cher p (1/(K:ℝ)) - logOdds p*(1+(K:ℝ)*Real.sqrt ((N:ℝ)+1))) /
      (K.factorial:ℝ) ≤ 1 - NoisyTournament.successW p t := by
  have h := winner_error_lower hK hp hp' (normalize t)
  rwa [error_eq_one_sub_success, winner_success_normalize] at h

/-- Universal ranking converse stated directly in the shared model. -/
theorem shared_ranking_error_lower {K N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (t : NoisyTournament.Strategy K (Order K) N) :
    Real.exp (-(N:ℝ)*cher p (1/(K:ℝ)) - logOdds p*(1+(K:ℝ)*Real.sqrt ((N:ℝ)+1))) /
      (K.factorial:ℝ) ≤ 1 - NoisyTournament.successR p t := by
  have h := ranking_error_lower hK hp hp' (normalize t)
  rwa [error_eq_one_sub_success, ranking_success_normalize] at h

end LE
