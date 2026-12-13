import NoisyTournaments.Checker

/-!
# Leaf evaluators (brute force over all orders) with proofs, untrusted canonical relabelling
heuristic, and the untrusted memoised builder.
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

/-! ## Enumerating permutations -/

/-- All permutations of `Fin K` (Mathlib's `permsOfList`). -/
def permList (K : ℕ) : List (Equiv.Perm (Fin K)) := permsOfList (List.finRange K)

lemma permList_nodup (K : ℕ) : (permList K).Nodup := nodup_permsOfList (List.nodup_finRange K)

lemma mem_permList {K : ℕ} (σ : Equiv.Perm (Fin K)) : σ ∈ permList K :=
  mem_permsOfList_of_mem (fun x _ => List.mem_finRange x)

lemma toFinset_permList (K : ℕ) : (permList K).toFinset = Finset.univ := by
  ext σ; simp [mem_permList]

lemma sum_perm_eq_list {K : ℕ} {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin K) → M) :
    ∑ σ, f σ = ((permList K).map f).sum := by
  rw [← List.sum_toFinset f (permList_nodup K), toFinset_permList]

/-- Rank array of a permutation. -/
def rankArr {K : ℕ} (σ : Equiv.Perm (Fin K)) : Array ℕ := Array.ofFn (fun i => (σ i).val)

lemma rankArr_get {K : ℕ} (σ : Equiv.Perm (Fin K)) (i : Fin K) :
    (rankArr σ)[i.val]! = (σ i).val := by
  simp [rankArr]

lemma sumUpTo_eq (n : ℕ) (f : ℕ → ℕ) : sumUpTo n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ]

lemma agreeA_rankArr {K : ℕ} (σ : Equiv.Perm (Fin K)) (a : St) :
    agreeA K (rankArr σ) a = agree σ (toNet K a) := by
  simp only [agreeA, sumUpTo_eq]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [rankArr_get, Better, Fin.lt_def]
  rfl

lemma listMax_map {β γ : Type} (l : List β) (f : β → γ) (g : γ → ℕ) :
    listMax (l.map f) g = listMax l (g ∘ f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [listMax, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih]; rfl

/-! ## Ranking leaf -/

/-- The rank-array table. -/
def rankTable (K : ℕ) : List (Array ℕ) := (permList K).map rankArr

lemma leafR_eq {K : ℕ} (a : St) :
    leafR K (rankTable K) a = hLeaf (α := Equiv.Perm (Fin K)) RankCorrect (toNet K a) := by
  simp only [leafR, rankTable, listMax_map, hLeaf, Finset.sup'_eq_sup]
  rw [listMax_eq_sup, toFinset_permList]
  refine Finset.sup_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_eq_single σ]
  · rw [if_pos (show RankCorrect σ σ from rfl)]; simp [agreeA_rankArr]
  · intro b _ hb; exact if_neg (show ¬ RankCorrect σ b from Ne.symm hb)
  · simp

/-! ## Winner leaf -/

lemma zsumA_eq {K : ℕ} (a : St) (x : Fin K) :
    zsumA K (rankTable K) a x
      = ∑ σ : Equiv.Perm (Fin K), if WinnerCorrect x σ then 2 ^ agree σ (toNet K a) else 0 := by
  rw [sum_perm_eq_list, zsumA, rankTable, List.map_map]
  congr 1
  refine List.map_congr_left (fun σ _ => ?_)
  simp only [Function.comp_apply, rankArr_get, agreeA_rankArr]
  exact if_congr Iff.rfl rfl rfl

lemma leafW_eq {K : ℕ} [Nonempty (Fin K)] (a : St) :
    leafW K (rankTable K) a = hLeaf (α := Fin K) WinnerCorrect (toNet K a) := by
  simp only [leafW, hLeaf, Finset.sup'_eq_sup]
  rw [listMax_eq_sup, List.toFinset_finRange]
  exact Finset.sup_congr rfl (fun x _ => zsumA_eq a x)

/-- Base evaluator for ranking at `r = 0`. -/
def baseR (K : ℕ) : St → Option ℕ := fun a => some (leafR K (rankTable K) a)

lemma baseR_spec (K : ℕ) : ∀ a : St, a.size = K * K → ∀ v, baseR K a = some v →
    v = hDP (α := Equiv.Perm (Fin K)) RankCorrect 0 (toNet K a) := by
  intro a _ v h
  simp only [baseR, Option.some.injEq] at h
  rw [← h]; exact leafR_eq a

/-- Base evaluator for winner at `r = 0`. -/
def baseW0 (K : ℕ) : St → Option ℕ := fun a => some (leafW K (rankTable K) a)

lemma baseW0_spec (K : ℕ) [Nonempty (Fin K)] : ∀ a : St, a.size = K * K → ∀ v, baseW0 K a = some v →
    v = hDP (α := Fin K) WinnerCorrect 0 (toNet K a) := by
  intro a _ v h
  simp only [baseW0, Option.some.injEq] at h
  rw [← h]; exact leafW_eq a

/-- The canonicalisation is a relabelling. -/
lemma canonFn_spec (K : ℕ) (a : St) (ha : a.size = K * K) :
    (canonFn K a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canonFn K a) = relabel π (toNet K a) :=
  canonSafe_spec K (heur K) a ha

end NoisyTournament.Impl
