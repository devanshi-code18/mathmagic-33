import NoisyTournaments.P1.VChecker

/-!
# Agent P1: uniform optimality in `p`, forced first games, margins (statements)

* `uniform_of_sdDP`: if the root is simultaneously dominated (`sdDP`), one strategy is optimal
  at every `p ∈ [1/2, 1]`.
* `ContOptimal p d t`: `t` maximises the value from net state `d` (the success probability
  conditional on a history that leads to `d`, up to a factor that does not depend on `t`; see
  `graft5_success` / `graft4_success` for the bridge to the full-horizon problem).
* `margin d i j` (T5's definition): `0` if the leaders (maximum-likelihood orders at `d`) disagree
  on `i` versus `j`; otherwise the smallest upset gap `D_σ = dis σ - min dis` of an order on the
  other side. `IsMinMargin d x`: `x` is a game of smallest margin.
-/

namespace NoisyTournament.P1

open Finset NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1V

variable {K : ℕ}

section Uniform

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma successR_eq_netStratVal (p : F) {N : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR p t = ((K.factorial : ℕ) : F)⁻¹ * netStratVal RankCorrect p t (fun _ _ => 0) := by
  unfold successR
  rw [success_eq_stratVal, stratVal_eq_netStratVal _ _ t _ (fun _ => rfl), minCount_zero,
    netOf_zero, pow_zero, one_mul]

/-- **Uniform optimality from simultaneous domination**: one horizon-`N` strategy is optimal at
every `p ∈ [1/2, 1]`. -/
theorem uniform_of_sdDP (hK : 2 ≤ K) (N E : ℕ) (hE : N ≤ E) (h : sdDP E N (fun _ _ => 0 : Net K)) :
    ∃ t : Strategy K (Equiv.Perm (Fin K)) N, ∀ p : F, 1 / 2 ≤ p → p ≤ 1 → OptimalAtR p t := by
  obtain ⟨t, ht⟩ := exists_cumv_eq_of_sdDP hK E N _ h
  refine ⟨t, fun p hp hp1 t' => ?_⟩
  rw [successR_eq_netStratVal, successR_eq_netStratVal]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz : posPart (fun _ _ => (0 : ℤ) : Net K) = 0 := by simp [posPart]
  refine netStratVal_le_of_cumv hp hp1 t' t _ (fun a b => by simp) (fun e he => ?_)
  rw [hz, zero_add] at he
  rw [ht e (by omega)]
  exact cumv_le_cmaxDP t' _ e

end Uniform

/-! ## Continuation optimality -/

/-- `t` (with `r` games left) is an optimal continuation at net state `d`, win probability `p`. -/
def ContOptimal {F : Type*} [Field F] [LinearOrder F] (p : F) (d : Net K) {r : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) r) : Prop :=
  ∀ t' : Strategy K (Equiv.Perm (Fin K)) r,
    netStratVal RankCorrect p t' d ≤ netStratVal RankCorrect p t d

/-! ## Margins (T5's definition) -/

/-- Smallest number of disagreements of an order with the net results. -/
def minDis (d : Net K) : ℕ := univ.inf' univ_nonempty (fun τ : Equiv.Perm (Fin K) => disagree τ d)

/-- Upset gap of order `σ` behind the leaders. -/
def gap (d : Net K) (σ : Equiv.Perm (Fin K)) : ℕ := disagree σ d - minDis d

/-- `σ` is a leader (maximum-likelihood order) at `d`. -/
def IsLeader (d : Net K) (σ : Equiv.Perm (Fin K)) : Prop := disagree σ d = minDis d

instance (d : Net K) (σ : Equiv.Perm (Fin K)) : Decidable (IsLeader d σ) :=
  inferInstanceAs (Decidable (disagree σ d = minDis d))

/-- Smallest gap `dis σ - m` of an order that ranks `i` above `j` (`⊤` if none); used with
`m = minDis d`. -/
def sideGap (m : ℕ) (d : Net K) (i j : Fin K) : WithTop ℕ :=
  (univ.filter (fun σ : Equiv.Perm (Fin K) => σ i < σ j)).inf
    (fun σ => ((disagree σ d - m : ℕ) : WithTop ℕ))

/-- T5's margin of the game `{i, j}`: `0` if it splits the leaders (`IsLeader d σ` ⟺
`disagree σ d = m`, `m = minDis d`), else the smallest gap of an order on the other side. -/
def margin (d : Net K) (i j : Fin K) : WithTop ℕ :=
  let m := minDis d
  if (∃ σ : Equiv.Perm (Fin K), disagree σ d = m ∧ σ i < σ j) ∧
      (∃ σ : Equiv.Perm (Fin K), disagree σ d = m ∧ σ j < σ i) then 0
  else if ∃ σ : Equiv.Perm (Fin K), disagree σ d = m ∧ σ i < σ j then sideGap m d j i
  else sideGap m d i j

lemma margin_def (d : Net K) (i j : Fin K) : margin d i j =
    if (∃ σ, IsLeader d σ ∧ σ i < σ j) ∧ (∃ σ, IsLeader d σ ∧ σ j < σ i) then 0
    else if ∃ σ, IsLeader d σ ∧ σ i < σ j then
      (univ.filter (fun σ : Equiv.Perm (Fin K) => σ j < σ i)).inf (fun σ => ((gap d σ : ℕ) : WithTop ℕ))
    else (univ.filter (fun σ : Equiv.Perm (Fin K) => σ i < σ j)).inf (fun σ => ((gap d σ : ℕ) : WithTop ℕ)) :=
  rfl

/-- `x` is a game of minimum margin at `d`. -/
def IsMinMargin (d : Net K) (x : Fin K × Fin K) : Prop :=
  x ∈ pairs K ∧ ∀ y ∈ pairs K, margin d x.1 x.2 ≤ margin d y.1 y.2

instance (d : Net K) (x : Fin K × Fin K) : Decidable (IsMinMargin d x) :=
  inferInstanceAs (Decidable (x ∈ pairs K ∧ ∀ y ∈ pairs K, margin d x.1 x.2 ≤ margin d y.1 y.2))

lemma margin_swap (d : Net K) (i j : Fin K) (hij : i ≠ j) : margin d j i = margin d i j := by
  have hσ : ∀ σ : Equiv.Perm (Fin K), σ i < σ j ∨ σ j < σ i := fun σ =>
    lt_or_gt_of_ne (fun h => hij (σ.injective h))
  rw [margin_def, margin_def]
  by_cases h1 : ∃ σ, IsLeader d σ ∧ σ i < σ j <;> by_cases h2 : ∃ σ, IsLeader d σ ∧ σ j < σ i
  · simp [h1, h2]
  · simp only [h1, h2, and_true, and_false, if_false, if_true, true_and]
  · simp only [h1, h2, and_false, false_and, if_false, if_true]
  · exfalso
    obtain ⟨τ, -, hτ⟩ := Finset.exists_min_image univ (fun σ : Equiv.Perm (Fin K) => disagree σ d)
      univ_nonempty
    have hl : IsLeader d τ := by
      unfold IsLeader minDis
      exact le_antisymm (Finset.le_inf' _ _ (fun σ _ => hτ σ (mem_univ σ)))
        (Finset.inf'_le _ (mem_univ τ))
    rcases hσ τ with h | h
    · exact h1 ⟨τ, hl, h⟩
    · exact h2 ⟨τ, hl, h⟩

lemma isMinMargin_swap (d : Net K) (i j : Fin K) (hij : i ≠ j) :
    IsMinMargin d (j, i) ↔ IsMinMargin d (i, j) := by
  simp only [IsMinMargin, mem_pairs, margin_swap d i j hij, ne_comm]

lemma isMinMargin_sortPair (d : Net K) (x : Fin K × Fin K) (hx : x.1 ≠ x.2) :
    IsMinMargin d (sortPair x) ↔ IsMinMargin d x := by
  unfold sortPair
  split_ifs
  · exact Iff.rfl
  · exact isMinMargin_swap d x.1 x.2 hx

lemma firstPair_ne {α : Type} {n : ℕ} (t : Strategy K α (n + 1)) : (firstPair t).1 ≠ (firstPair t).2 := by
  cases t with
  | game i j hij _ _ => exact hij

end NoisyTournament.P1
