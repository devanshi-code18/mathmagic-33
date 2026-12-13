import NoisyTournaments.NetDP

/-!
# Relabelling invariance of the integer DP, and the half-pairs form of its recursion
-/

namespace NoisyTournament

open Finset

variable {K : ℕ} {α : Type}

/-- Relabel players: `(relabel π d) a b = d (π a) (π b)`. -/
def relabel (π : Equiv.Perm (Fin K)) (d : Net K) : Net K := fun a b => d (π a) (π b)

lemma agree_relabel (π σ : Equiv.Perm (Fin K)) (d : Net K) :
    agree σ (relabel π d) = agree (π.symm.trans σ) d := by
  let H : Fin K → Fin K → ℕ := fun a' b' =>
    if Better (π.symm.trans σ) a' b' then (d a' b').toNat else 0
  have hG : ∀ a b, (if Better σ a b then (relabel π d a b).toNat else 0) = H (π a) (π b) := by
    intro a b
    exact if_congr (by simp [Better, Equiv.trans_apply]) rfl rfl
  simp only [agree, hG]
  rw [Equiv.sum_comp π (fun a' => ∑ b, H a' (π b))]
  exact Finset.sum_congr rfl (fun a' _ => Equiv.sum_comp π (fun b' => H a' b'))

lemma sup'_reindex {ι β : Type*} [LinearOrder β] {s : Finset ι} (hs : s.Nonempty) (f : ι → β)
    (e : ι ≃ ι) (he : ∀ x, x ∈ s ↔ e x ∈ s) :
    s.sup' hs (fun x => f (e x)) = s.sup' hs f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun x hx => Finset.le_sup' f ((he x).1 hx))
  · refine Finset.sup'_le _ _ (fun x hx => ?_)
    have hx' : e.symm x ∈ s := (he _).2 (by simpa using hx)
    have := Finset.le_sup' (fun x => f (e x)) hx'
    calc f x = f (e (e.symm x)) := by simp
      _ ≤ _ := this

section Leaf

variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
variable [Fintype α] [Nonempty α]

lemma hLeaf_relabel (π : Equiv.Perm (Fin K)) (e : α ≃ α)
    (he : ∀ g τ, correct g (π.trans τ) ↔ correct (e g) τ) (d : Net K) :
    hLeaf correct (relabel π d) = hLeaf correct d := by
  have hin : ∀ g : α, (∑ σ, if correct g σ then 2 ^ agree σ (relabel π d) else 0)
      = ∑ τ, if correct (e g) τ then 2 ^ agree τ d else 0 := by
    intro g
    rw [← Equiv.sum_comp (Equiv.mulRight π)]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have h1 : (Equiv.mulRight π) τ = π.trans τ := by
      ext x; simp [Equiv.Perm.mul_apply, Equiv.trans_apply]
    rw [h1, agree_relabel]
    have h2 : π.symm.trans (π.trans τ) = τ := by ext x; simp
    rw [h2]
    simp only [he]
  simp only [hLeaf, hin]
  exact sup'_reindex _ (fun g => ∑ τ, if correct g τ then 2 ^ agree τ d else 0) e (by simp)

end Leaf

lemma addNet_relabel (π : Equiv.Perm (Fin K)) (d : Net K) (i j : Fin K) :
    addNet (relabel π d) i j = relabel π (addNet d (π i) (π j)) := by
  funext a b
  simp [addNet, relabel, π.injective.eq_iff]

lemma hGain_relabel (π : Equiv.Perm (Fin K)) (d : Net K) (i j : Fin K) :
    hGain (relabel π d) i j = hGain d (π i) (π j) := rfl

section DPInv

variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
variable [Fintype α] [Nonempty α]

theorem hDP_relabel (π : Equiv.Perm (Fin K))
    (hleaf : ∀ d, hLeaf correct (relabel π d) = hLeaf correct d) (r : ℕ) (d : Net K) :
    hDP correct r (relabel π d) = hDP correct r d := by
  induction r generalizing d with
  | zero => exact hleaf d
  | succ r ih =>
    simp only [hDP]
    split_ifs with hne
    · simp only [addNet_relabel, hGain_relabel, ih]
      let e : (Fin K × Fin K) ≃ (Fin K × Fin K) := Equiv.prodCongr π π
      exact sup'_reindex hne (fun x : Fin K × Fin K => hGain d x.1 x.2 *
          hDP correct r (addNet d x.1 x.2) + hGain d x.2 x.1 * hDP correct r (addNet d x.2 x.1))
        e (fun x => by simp [e, mem_pairs, π.injective.eq_iff])
    · rfl

/-- Relabelling invariance for ranking. -/
theorem hDP_relabel_R (π : Equiv.Perm (Fin K)) (r : ℕ) (d : Net K) :
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r (relabel π d) = hDP RankCorrect r d := by
  refine hDP_relabel _ π (fun d => hLeaf_relabel _ π
    (Equiv.mulRight π.symm) (fun g τ => ?_) d) r d
  simp only [RankCorrect, Equiv.coe_mulRight]
  constructor
  · rintro rfl; ext x; simp [Equiv.Perm.mul_apply]
  · intro h; rw [← h]; ext x; simp [Equiv.Perm.mul_apply]

/-- Relabelling invariance for winner. -/
theorem hDP_relabel_W [Nonempty (Fin K)] (π : Equiv.Perm (Fin K)) (r : ℕ) (d : Net K) :
    hDP (α := Fin K) WinnerCorrect r (relabel π d) = hDP WinnerCorrect r d := by
  refine hDP_relabel _ π (fun d => hLeaf_relabel _ π π (fun g τ => ?_) d) r d
  simp [WinnerCorrect, Equiv.trans_apply]

end DPInv

/-! ## Half-pairs form: a game `{i,j}` needs to be tried once -/

/-- Pairs `(i, j)` with `i < j`. -/
def pairsLT (K : ℕ) : Finset (Fin K × Fin K) := univ.filter (fun x => x.1 < x.2)

lemma sup'_pairs_eq_pairsLT {β : Type*} [LinearOrder β] (f : Fin K × Fin K → β)
    (hf : ∀ i j, f (i, j) = f (j, i)) (hne : (pairs K).Nonempty) (hne' : (pairsLT K).Nonempty) :
    (pairs K).sup' hne f = (pairsLT K).sup' hne' f := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun x hx => ?_)
    rcases lt_or_gt_of_ne (mem_pairs.1 hx) with h | h
    · exact Finset.le_sup' f (by simp [pairsLT, h])
    · rw [show x = (x.1, x.2) from rfl, hf]
      exact Finset.le_sup' f (by simp [pairsLT, h])
  · exact Finset.sup'_le _ _ (fun x hx => Finset.le_sup' f
      (mem_pairs.2 (ne_of_lt (by simpa [pairsLT] using hx))))

end NoisyTournament
