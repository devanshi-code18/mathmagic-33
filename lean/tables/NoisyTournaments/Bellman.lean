import NoisyTournaments.Defs

/-!
# Bellman theorem: the win-count DP equals the optimum over all adaptive strategies

General `p`, any guess type (`R`: permutations, `W`: players).
-/

namespace NoisyTournament

open Finset

variable {K : ℕ} {α : Type}

/-- Win-count state: `w i j` = number of games `i` has won against `j` so far. -/
abbrev Wins (K : ℕ) := Fin K → Fin K → ℕ

/-- Record one more win of `i` over `j`. -/
def addWin (w : Wins K) (i j : Fin K) : Wins K :=
  fun a b => if a = i ∧ b = j then w a b + 1 else w a b

/-- All ordered pairs of distinct players (a game `{i,j}` appears as `(i,j)` and `(j,i)`). -/
def pairs (K : ℕ) : Finset (Fin K × Fin K) := univ.filter (fun x => x.1 ≠ x.2)

lemma mem_pairs {x : Fin K × Fin K} : x ∈ pairs K ↔ x.1 ≠ x.2 := by simp [pairs]

lemma pairs_nonempty (hK : 2 ≤ K) : (pairs K).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs, Fin.ext_iff]⟩

lemma sum_succ_bool {M : Type*} [AddCommMonoid M] {n : ℕ} (f : (Fin (n + 1) → Bool) → M) :
    ∑ ω, f ω = ∑ ω' : Fin n → Bool, (f (Fin.cons true ω') + f (Fin.cons false ω')) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  rfl

section General

variable {F : Type*} [Field F]

/-- Likelihood of a win-count state under true order `σ`. -/
def lik (p : F) (σ : Equiv.Perm (Fin K)) (w : Wins K) : F :=
  ∏ a, ∏ b, winProb p σ a b ^ w a b

lemma lik_zero (p : F) (σ : Equiv.Perm (Fin K)) : lik p σ (fun _ _ => 0) = 1 := by
  simp [lik]

lemma lik_addWin (p : F) (σ : Equiv.Perm (Fin K)) (w : Wins K) (i j : Fin K) :
    lik p σ (addWin w i j) = lik p σ w * winProb p σ i j := by
  have h : ∀ a b, winProb p σ a b ^ (addWin w i j a b)
      = winProb p σ a b ^ w a b * (if a = i then (if b = j then winProb p σ a b else 1) else 1) := by
    intro a b
    unfold addWin
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb, pow_succ]
  simp only [lik, h, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ ha; simp [ha]
  · simp

variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]

/-- Unnormalised value of strategy `t` started from win-count state `w`. -/
def stratVal (p : F) : {n : ℕ} → Strategy K α n → Wins K → F
  | _, .leaf g, w => ∑ σ, if correct g σ then lik p σ w else 0
  | _, .game i j _ a b, w => stratVal p a (addWin w i j) + stratVal p b (addWin w j i)

lemma sum_paths_eq_stratVal (p : F) {n : ℕ} (t : Strategy K α n) (w : Wins K) :
    ∑ σ : Equiv.Perm (Fin K), ∑ ω : Fin n → Bool,
      (if correct (t.leafGuess ω) σ then lik p σ w * pathProb p σ t ω else 0)
      = stratVal correct p t w := by
  induction t generalizing w with
  | leaf g => simp [Strategy.leafGuess, pathProb, stratVal]
  | game i j hij a b iha ihb =>
    simp only [sum_succ_bool, Strategy.leafGuess, pathProb, Fin.cons_zero, Fin.tail_cons,
      ite_true, Bool.false_eq_true, ite_false, Finset.sum_add_distrib, stratVal]
    rw [← iha, ← ihb]
    congr 1 <;> refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun ω _ => ?_)) <;>
      split_ifs <;> simp [lik_addWin, mul_assoc]

theorem success_eq_stratVal (p : F) {N : ℕ} (t : Strategy K α N) :
    success correct p t = ((K.factorial : ℕ) : F)⁻¹ * stratVal correct p t (fun _ _ => 0) := by
  rw [success, ← sum_paths_eq_stratVal]
  simp [lik_zero]

end General

section DP

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
variable [Fintype α] [Nonempty α]

/-- Leaf value: best guess at a win-count state. -/
def leafVal (p : F) (w : Wins K) : F :=
  univ.sup' univ_nonempty (fun g : α => ∑ σ, if correct g σ then lik p σ w else 0)

/-- The win-count dynamic program with `r` games to go. -/
def dp (p : F) : ℕ → Wins K → F
  | 0, w => leafVal correct p w
  | r + 1, w =>
      if h : (pairs K).Nonempty then
        (pairs K).sup' h (fun x => dp p r (addWin w x.1 x.2) + dp p r (addWin w x.2 x.1))
      else 0

theorem stratVal_le_dp (p : F) {n : ℕ} (t : Strategy K α n) (w : Wins K) :
    stratVal correct p t w ≤ dp correct p n w := by
  induction t generalizing w with
  | leaf g =>
    simp only [stratVal, dp, leafVal]
    exact Finset.le_sup' (fun g : α => ∑ σ, if correct g σ then lik p σ w else 0) (mem_univ g)
  | game i j hij a b iha ihb =>
    have hmem : (i, j) ∈ pairs K := mem_pairs.2 hij
    have hne : (pairs K).Nonempty := ⟨_, hmem⟩
    simp only [stratVal, dp, hne, dite_true]
    exact le_trans (add_le_add (iha _) (ihb _))
      (Finset.le_sup' (fun x : Fin K × Fin K => dp correct p _ (addWin w x.1 x.2)
        + dp correct p _ (addWin w x.2 x.1)) hmem)

omit [IsStrictOrderedRing F] in
theorem exists_stratVal_eq_dp (hK : 2 ≤ K) (p : F) (r : ℕ) (w : Wins K) :
    ∃ t : Strategy K α r, stratVal correct p t w = dp correct p r w := by
  induction r generalizing w with
  | zero =>
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := α))
      (fun g : α => ∑ σ, if correct g σ then lik p σ w else 0)
    exact ⟨.leaf g, by simp only [stratVal, dp, leafVal]; exact hg.symm⟩
  | succ r ih =>
    have hne := pairs_nonempty hK
    obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hne
      (fun x : Fin K × Fin K => dp correct p r (addWin w x.1 x.2) + dp correct p r (addWin w x.2 x.1))
    obtain ⟨ta, hta⟩ := ih (addWin w x.1 x.2)
    obtain ⟨tb, htb⟩ := ih (addWin w x.2 x.1)
    refine ⟨.game x.1 x.2 (mem_pairs.1 hx) ta tb, ?_⟩
    simp only [stratVal, dp, hne, dite_true, hta, htb]
    exact hxeq.symm

/-- **Bellman theorem** (general `p`, any objective): the optimum over all horizon-`N`
adaptive strategies equals `(1/K!) · dp N 0`. -/
theorem isOptimal_dp (hK : 2 ≤ K) (p : F) (N : ℕ) :
    IsOptimal correct p N (((K.factorial : ℕ) : F)⁻¹ * dp correct p N (fun _ _ => 0)) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [success_eq_stratVal]
    exact mul_le_mul_of_nonneg_left (stratVal_le_dp correct p t _) (by positivity)
  · obtain ⟨t, ht⟩ := exists_stratVal_eq_dp correct hK p N (fun _ _ => 0)
    exact ⟨t, by rw [success_eq_stratVal, ht]⟩

end DP

section RW

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Bellman theorem for ranking (R). -/
theorem isOptimalR_dp (hK : 2 ≤ K) (p : F) (N : ℕ) :
    IsOptimalR p K N (((K.factorial : ℕ) : F)⁻¹ *
      dp (α := Equiv.Perm (Fin K)) RankCorrect p N (fun _ _ => 0)) :=
  isOptimal_dp _ hK p N

/-- Bellman theorem for winner (W). -/
theorem isOptimalW_dp (hK : 2 ≤ K) (p : F) (N : ℕ) :
    haveI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    IsOptimalW p K N (((K.factorial : ℕ) : F)⁻¹ *
      dp (α := Fin K) WinnerCorrect p N (fun _ _ => 0)) :=
  haveI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  isOptimal_dp _ hK p N

end RW

end NoisyTournament
