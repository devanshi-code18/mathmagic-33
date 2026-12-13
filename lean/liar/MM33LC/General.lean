import MM33LC.MaskStrategy
import MM33LC.Bridge

/-! A uniform sign-mask certificate for every number of players.

The label of a mask is its cardinality.  Zero states query a missing adjacent
pair and, on a reversal, swap that pair.  No finite computation is used. -/
namespace MM33LC.General

open Margins MaskStrategy

variable {d : ℕ}

theorem card_orient (ρ : Order (d+1)) (m : Mask d) : (orient ρ m).card = m.card := by
  apply Finset.card_bij (fun q _ => Query.rebase ρ q)
  · intro q hq
    simpa using hq
  · intro a _ b _ h
    exact Query.rebase_injective ρ h
  · intro p hp
    refine ⟨Query.rebase ρ.symm p, ?_, ?_⟩
    · rw [mem_orient, Query.rebase_comp, Equiv.symm_trans_self, Query.rebase_refl]
      exact hp
    · rw [Query.rebase_comp, Equiv.symm_trans_self, Query.rebase_refl]

/-- The cardinality labeling. -/
def label (m : Mask d) : Option ℤ := some (m.card : ℤ)

private theorem credit {m : Mask d} {n : ℤ} (h : n ≤ m.card) : HasCredit label m n :=
  ⟨m.card, rfl, h⟩

/-- Swapping a missing adjacent pair preserves the orientation of every other pair. -/
private theorem swap_keeps (i : Fin d) (p : Pair d) (hp : p ≠ normAdj i) :
    (Equiv.swap i.castSucc i.succ).symm p.val.1 < (Equiv.swap i.castSucc i.succ).symm p.val.2 := by
  rw [Equiv.symm_swap]
  obtain ⟨⟨a, b⟩, hab⟩ := p
  change a < b at hab
  have hne : ¬ (a = i.castSucc ∧ b = i.succ) := by
    rintro ⟨rfl, rfl⟩
    exact hp rfl
  simp only
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  rw [Fin.lt_def] at hab ⊢
  have h1 : (i.castSucc : Fin (d+1)).val = i.val := rfl
  have h2 : (i.succ : Fin (d+1)).val = i.val + 1 := rfl
  have hne' : ¬ (a.val = i.val ∧ b.val = i.val + 1) := by
    rintro ⟨ha, hb⟩
    exact hne ⟨Fin.ext ha, Fin.ext hb⟩
  split_ifs with ha hb hb' hc hd hd' <;> simp_all [Fin.ext_iff] <;> omega

private theorem swap_reverses (i : Fin d) :
    (Equiv.swap i.castSucc i.succ).symm (normAdj i).val.2 <
      (Equiv.swap i.castSucc i.succ).symm (normAdj i).val.1 := by
  rw [Equiv.symm_swap]
  simp only [normAdj, Equiv.swap_apply_right, Equiv.swap_apply_left]
  rw [Fin.lt_def]
  simp

/-- The cardinality labeling is a valid certificate with limit equal to the number of pairs. -/
def rules (d : ℕ) : Rules d (Fintype.card (Pair d)) where
  label := label
  start := credit (by simp)
  pos := by
    intro m g hg hp
    simp only [label, Option.some.injEq] at hg
    subst hg
    refine ⟨by exact_mod_cast Finset.card_le_univ m, Equiv.refl _, fun i => credit ?_⟩
    have hc := Finset.card_erase_add_one (hp i)
    have hi := (Equiv.refl (Fin d) i).isLt
    omega
  zero := by
    intro m g hg hz
    simp only [label, Option.some.injEq] at hg
    subst hg
    simp only [IsPositive, not_forall] at hz
    obtain ⟨i, hi⟩ := hz
    refine ⟨by exact_mod_cast Finset.card_lt_univ_of_notMem hi, normAdj i,
      Equiv.swap i.castSucc i.succ, hi, ?_, swap_reverses i, credit ?_, credit ?_⟩
    · intro p hp
      exact swap_keeps i p (by rintro rfl; exact hi hp)
    · rw [Finset.card_insert_of_notMem hi]
      push_cast
      exact le_rfl
    · rw [card_orient, Finset.card_insert_of_notMem hi]
      push_cast
      exact le_rfl

theorem card_pair (d : ℕ) : Fintype.card (Pair d) = (d+1) * d / 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel]

/-- For every K ≥ 2 and every e: N_K(e) ≤ K·e + K(K−1)/2 (shared exact-horizon model). -/
theorem liar_upper_quadratic (K e : ℕ) (hK : 2 ≤ K) :
    NoisyTournament.liarNumber K e ≤ K * e + K * (K - 1) / 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, K = d + 1 := ⟨K - 1, by omega⟩
  rw [Bridge.shared_liarNumber_eq hK]
  have h := MaskStrategy.upper (by omega) _ (rules d) e
  rw [card_pair] at h
  simpa using h

end MM33LC.General
