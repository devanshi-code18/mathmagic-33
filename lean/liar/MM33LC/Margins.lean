import MM33LC.Three

namespace MM33LC

namespace Query
variable {k : ℕ}

private theorem mkPair_comm (a b : Fin k) (h : a ≠ b) : mkPair a b h = mkPair b a h.symm := by
  rcases lt_or_gt_of_ne h with ht | ht
  · have hn := not_lt_of_gt ht
    exact Subtype.ext (by simp [mkPair, ht, hn])
  · have hn := not_lt_of_gt ht
    exact Subtype.ext (by simp [mkPair, ht, hn])

/-- Interpret the endpoints of a relative query as positions in `π`. -/
def rebase (π : Order k) (q : Query k) : Query k := relative π q.property

@[simp] theorem rebase_refl (q : Query k) : rebase (Equiv.refl _) q = q := by
  apply Subtype.ext
  simp [rebase, relative, mkPair, q.property]

theorem rebase_comp (π ρ : Order k) (q : Query k) : rebase π (rebase ρ q) = rebase (ρ.trans π) q := by
  by_cases h : ρ q.val.1 < ρ q.val.2
  · have h1 : (rebase ρ q).val.1 = ρ q.val.1 := by simp [rebase, relative, mkPair, h]
    have h2 : (rebase ρ q).val.2 = ρ q.val.2 := by simp [rebase, relative, mkPair, h]
    simp only [rebase, relative] at h1 h2
    unfold rebase relative
    simp only [h1, h2, Equiv.trans_apply]
  · have h1 : (rebase ρ q).val.1 = ρ q.val.2 := by simp [rebase, relative, mkPair, h]
    have h2 : (rebase ρ q).val.2 = ρ q.val.1 := by simp [rebase, relative, mkPair, h]
    simp only [rebase, relative] at h1 h2
    unfold rebase relative
    simp only [h1, h2, Equiv.trans_apply]
    apply mkPair_comm

/-- Relabeling unordered pairs is a bijection. -/
def relabel (π : Order k) : Equiv.Perm (Query k) where
  toFun := rebase π
  invFun := rebase π.symm
  left_inv q := by rw [rebase_comp, Equiv.self_trans_symm, rebase_refl]
  right_inv q := by rw [rebase_comp, Equiv.symm_trans_self, rebase_refl]

theorem rebase_injective (π : Order k) : Function.Injective (rebase π) := (relabel π).injective

theorem rebase_agrees (π ρ : Order k) (q : Query k) :
    (rebase π q).answer (ρ.trans π) = (rebase π q).answer π ↔ ρ.symm q.val.1 < ρ.symm q.val.2 := by
  rw [rebase, relative_agrees]
  simp [Equiv.symm_trans_apply]

end Query

namespace Margins

variable {d : ℕ}
abbrev Pair (d : ℕ) := Query (d+1)
abbrev Mask (d : ℕ) := Finset (Pair d)

/-- The adjacent pair of consecutive positions in normalized coordinates. -/
def normAdj (i : Fin d) : Pair d :=
  ⟨(i.castSucc, i.succ), by change i.val < i.val + 1; omega⟩

@[simp] theorem adj_rebase (π : Order (d+1)) (i : Fin d) :
    Query.rebase π (normAdj i) = adjacent π i := rfl

def IsPositive (m : Mask d) : Prop := ∀ i : Fin d, normAdj i ∈ m
instance (m : Mask d) : Decidable (IsPositive m) := inferInstanceAs (Decidable (∀ i, normAdj i ∈ m))

/-- For each new-coordinate pair, test the support of the corresponding old-coordinate pair. -/
def orient (ρ : Order (d+1)) (m : Mask d) : Mask d :=
  Finset.univ.filter fun q => Query.rebase ρ q ∈ m

@[simp] theorem mem_orient (ρ : Order (d+1)) (m : Mask d) (q : Pair d) :
    q ∈ orient ρ m ↔ Query.rebase ρ q ∈ m := by simp [orient]

/-- Nonnegative margins are stored on actual player labels, not on reorderable positions. -/
structure State (d : ℕ) where
  order : Order (d+1)
  margin : Pair d → ℕ
  losses : ℕ
  time : ℕ

def init (d : ℕ) : State d := ⟨Equiv.refl _, fun _ => 0, 0, 0⟩

def mask (s : State d) : Mask d := Finset.univ.filter fun q => 0 < s.margin (Query.rebase s.order q)

@[simp] theorem mem_mask (s : State d) (q : Pair d) :
    q ∈ mask s ↔ 0 < s.margin (Query.rebase s.order q) := by simp [mask]

@[simp] theorem mask_init (d : ℕ) : mask (init d) = ∅ := by ext q; simp [init]

def adj (s : State d) (i : Fin d) : ℕ := s.margin (adjacent s.order i)

theorem positive_iff (s : State d) : IsPositive (mask s) ↔ ∀ i : Fin d, 0 < adj s i := by
  simp [IsPositive, adj]

def contribution (s : State d) (σ : Order (d+1)) (q : Pair d) : ℕ :=
  if q.answer σ = q.answer s.order then 0 else s.margin q

def score (s : State d) (σ : Order (d+1)) : ℕ := s.losses + ∑ q : Pair d, contribution s σ q

@[simp] theorem score_init (d : ℕ) (σ : Order (d+1)) : score (init d) σ = 0 := by
  simp [score, contribution, init]
  intro a b hab
  by_cases h : Query.answer ⟨(a,b),hab⟩ σ = Query.answer ⟨(a,b),hab⟩ (Equiv.refl _)
  · exact ite_eq_left h
  · exact ite_eq_right h

def change (s : State d) (q : Pair d) (result : ℕ) (extraLoss : ℕ) (π : Order (d+1)) : State d :=
  ⟨π, Function.update s.margin q result, s.losses + extraLoss, s.time + 1⟩

def posStep (s : State d) (q : Pair d) (b : Bool) : State d :=
  if b = q.answer s.order then change s q (s.margin q + 1) 0 s.order
  else change s q (s.margin q - 1) 1 s.order

def zeroStep (s : State d) (q : Pair d) (ρ : Order (d+1)) : State d :=
  change s (Query.rebase s.order q) 1 0 (ρ.trans s.order)

private theorem score_decomp (s u : State d) (σ : Order (d+1)) (w : Pair d)
    (he : ∀ q, q ≠ w → contribution s σ q = contribution u σ q) :
    (score u σ : ℤ) - score s σ = (u.losses : ℤ) - s.losses + (contribution u σ w : ℤ) - contribution s σ w := by
  let rest := (Finset.univ : Finset (Pair d)).erase w
  have hsum : (∑ q ∈ rest, contribution s σ q) = (∑ q ∈ rest, contribution u σ q) := by
    apply Finset.sum_congr rfl
    intro q hq
    exact he q (Finset.mem_erase.mp hq).1
  have h₁ := Finset.sum_erase_add Finset.univ (contribution s σ) (Finset.mem_univ w)
  have h₂ := Finset.sum_erase_add Finset.univ (contribution u σ) (Finset.mem_univ w)
  change (∑ q ∈ rest, contribution s σ q) + contribution s σ w = _ at h₁
  change (∑ q ∈ rest, contribution u σ q) + contribution u σ w = _ at h₂
  unfold score
  omega

/-- Updating a positive margin preserves exact accounting against every true order. -/
theorem pos_step_score (s : State d) (q : Pair d) (b : Bool) (σ : Order (d+1))
    (h : 0 < s.margin q) : score (posStep s q b) σ = score s σ + (if b = q.answer σ then 0 else 1) := by
  have hd := score_decomp s (posStep s q b) σ q (by
    intro p hp
    by_cases hb : b = q.answer s.order <;> simp [posStep, hb, change, contribution, hp])
  cases b <;> cases hp : q.answer s.order <;> cases hσ : q.answer σ <;>
    simp [posStep, hp, hσ, change, contribution] at hd ⊢ <;> omega

/-- Updating a zero margin is valid if the new order satisfies every old sign and the answer. -/
theorem zero_step_score (s : State d) (q : Pair d) (ρ σ : Order (d+1)) (b : Bool)
    (hq : s.margin (Query.rebase s.order q) = 0)
    (known : ∀ p : Pair d, p ∈ mask s → ρ.symm p.val.1 < ρ.symm p.val.2)
    (hb : (Query.rebase s.order q).answer (ρ.trans s.order) = b) :
    score (zeroStep s q ρ) σ = score s σ + (if b = (Query.rebase s.order q).answer σ then 0 else 1) := by
  let w := Query.rebase s.order q
  have hd := score_decomp s (zeroStep s q ρ) σ w (by
    intro r hr
    let p := Query.rebase s.order.symm r
    have he : Query.rebase s.order p = r := (Query.relabel s.order).apply_symm_apply r
    by_cases hpos : 0 < s.margin r
    · have hp : p ∈ mask s := (mem_mask s p).mpr (he ▸ hpos)
      have hagree := (Query.rebase_agrees s.order ρ p).mpr (known p hp)
      rw [he] at hagree
      simp [contribution, zeroStep, change, show r ≠ Query.rebase s.order q from hr, hagree]
    · have hz : s.margin r = 0 := by omega
      simp [contribution, zeroStep, change, show r ≠ Query.rebase s.order q from hr, hz])
  have hz : contribution s σ w = 0 := by
    have hz' : s.margin w = 0 := hq
    unfold contribution
    rw [hz']
    split <;> rfl
  have ha : w.answer (ρ.trans s.order) = b := hb
  have hy : contribution (zeroStep s q ρ) σ w = (if w.answer σ = b then 0 else 1) := by
    change (if w.answer σ = w.answer (ρ.trans s.order) then 0 else Function.update s.margin w 1 w) = _
    rw [ha, Function.update_self]
  have hsame : (zeroStep s q ρ).losses = s.losses := by simp [zeroStep, change]
  rw [hz, hy, hsame] at hd
  change score (zeroStep s q ρ) σ = score s σ + (if b = w.answer σ then 0 else 1)
  by_cases ht : b = w.answer σ
  · rw [ite_eq_left ht, Nat.add_zero]
    rw [ite_eq_left ht.symm] at hd
    omega
  · rw [ite_eq_right ht]
    rw [ite_eq_right (Ne.symm ht)] at hd
    omega

/-- After a query on an unrecorded pair, only its new sign is added before reorienting. -/
theorem mask_zero_step (s : State d) (q : Pair d) (ρ : Order (d+1)) :
    mask (zeroStep s q ρ) = orient ρ (insert q (mask s)) := by
  ext p
  simp only [mem_mask, mem_orient, Finset.mem_insert, zeroStep, change, ← Query.rebase_comp]
  rw [Function.update_apply]
  have he : Query.rebase s.order (Query.rebase ρ p) = Query.rebase s.order q ↔ Query.rebase ρ p = q :=
    (Query.rebase_injective s.order).eq_iff
  simp only [he]
  by_cases hh : Query.rebase ρ p = q <;> simp [hh]

/-- Changing a positive margin only changes the mask when the margin reaches zero. -/
theorem mask_change_same (s : State d) (i : Fin d) (v l : ℕ) (hv : 0 < v) (hi : 0 < adj s i) :
    mask (change s (adjacent s.order i) v l s.order) = mask s := by
  ext p
  simp only [mem_mask, change, Function.update_apply, ← adj_rebase]
  by_cases hp : p = normAdj i
  · subst p
    simpa [hv, adj] using hi
  · have hne : Query.rebase s.order p ≠ adjacent s.order i := by
      rw [← adj_rebase]
      exact (Query.rebase_injective s.order).ne hp
    simp [hne]

theorem mask_change_zero (s : State d) (i : Fin d) (l : ℕ) :
    mask (change s (adjacent s.order i) 0 l s.order) = (mask s).erase (normAdj i) := by
  ext p
  simp only [mem_mask, change, Function.update_apply, Finset.mem_erase, ← adj_rebase]
  by_cases hp : p = normAdj i
  · subst p; simp
  · have hne : Query.rebase s.order p ≠ adjacent s.order i := by
      rw [← adj_rebase]
      exact (Query.rebase_injective s.order).ne hp
    simp [hp, hne]

theorem adj_change (s : State d) (i : Fin d) (v l : ℕ) :
    adj (change s (adjacent s.order i) v l s.order) = Function.update (adj s) i v := by
  funext j
  simp only [adj, change, Function.update_apply, (adjacent_injective s.order).eq_iff]

/-- Certificate potential uses time minus `K` times current minimum errors. -/
def budget (s : State d) : ℤ := (s.time : ℤ) - (d+1 : ℕ) * (s.losses : ℤ)

private theorem strict_of_adj {f : Fin (d+1) → Fin (d+1)}
    (h : ∀ i : Fin d, f i.castSucc < f i.succ) : StrictMono f := by
  let g (i : ℕ) : ℕ := if hi : i < d+1 then (f ⟨i,hi⟩).val else i
  have step (i : ℕ) : g i < g (i+1) := by
    by_cases h₁ : i+1 < d+1
    · have h₀ : i < d+1 := by omega
      let j : Fin d := ⟨i, by omega⟩
      have e₀ : j.castSucc = (⟨i,h₀⟩ : Fin (d+1)) := Fin.ext rfl
      have e₁ : j.succ = (⟨i+1,h₁⟩ : Fin (d+1)) := Fin.ext rfl
      simp only [g, dite_eq_left h₀, dite_eq_left h₁, ← e₀, ← e₁]
      exact h j
    · by_cases h₀ : i < d+1
      · simp only [g, dite_eq_left h₀, dite_eq_right h₁]
        have := (f ⟨i,h₀⟩).isLt
        omega
      · simp only [g, dite_eq_right h₀, dite_eq_right h₁]
        omega
  have hm := strictMono_nat_of_lt_succ step
  intro i j hij
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,hj⟩ := j
  have hh := hm (show i < j from hij)
  simp only [g, dite_eq_left hi, dite_eq_left hj] at hh
  exact hh

private theorem eq_of_adj_agree (π σ : Order (d+1))
    (agree : ∀ i : Fin d, (adjacent π i).answer σ = (adjacent π i).answer π) : σ = π := by
  have hmon : StrictMono (fun i => σ.symm (π i)) := strict_of_adj (fun i => by
    have hx : (Query.rebase π (normAdj i)).answer σ = (Query.rebase π (normAdj i)).answer π := agree i
    exact (Query.relative_agrees π σ (normAdj i).property).mp hx)
  apply Query.ext_order
  intro q
  have hh : σ.symm q.val.1 < σ.symm q.val.2 ↔ π.symm q.val.1 < π.symm q.val.2 := by
    simpa using (hmon.lt_iff_lt (a := π.symm q.val.1) (b := π.symm q.val.2))
  by_cases hq : π.symm q.val.1 < π.symm q.val.2
  · simp [Query.answer, hq, hh.mpr hq]
  · simp [Query.answer, hq, mt hh.mp hq]

/-- Every distinct order disagrees on some adjacent comparison of the current order. -/
theorem exists_adj_disagree (π σ : Order (d+1)) (h : σ ≠ π) :
    ∃ i : Fin d, (adjacent π i).answer σ ≠ (adjacent π i).answer π := by
  classical
  by_contra! hno
  exact h (eq_of_adj_agree π σ hno)

theorem score_ge_loss (s : State d) (σ : Order (d+1)) : s.losses ≤ score s σ := by
  unfold score
  omega

theorem score_ge_adj (s : State d) (σ : Order (d+1)) (i : Fin d)
    (h : (adjacent s.order i).answer σ ≠ (adjacent s.order i).answer s.order) :
    s.losses + adj s i ≤ score s σ := by
  unfold score
  apply Nat.add_le_add_left
  have hb : contribution s σ (adjacent s.order i) ≤ ∑ q : Pair d, contribution s σ q :=
    Finset.single_le_sum (fun (_ : Pair d) _ => Nat.zero_le _) (Finset.mem_univ _)
  simpa [contribution, h, adj] using hb

end Margins
end MM33LC
