module

public import G17M.PosetBasic

/-! Module copy (namespace `...G17`) of `MM33P3/Poset/Sum.lean` for the sharded g(17) certificate. -/

/-!
# P3: ordinal sums (Theorem A), disjoint unions (L5) and binary insertion (L4)

Relations `r₁` on `Fin a` and `r₂` on `Fin b` are placed on `Fin (a + b)`: the left block is
`Fin.castAdd b i` (`i : Fin a`), the right block `Fin.natAdd a j` (`j : Fin b`).

* `osum r₁ r₂` (ordinal sum `P ⊕ Q`): every left element below every right element.
  **Theorem A** (`fR_osum`): `f(P ⊕ Q) = f(P) + f(Q)` when both have a linear extension.
  The core is `canReach_osum`: a non-redundant strategy of depth `k` exists on `P ⊕ Q` iff
  `k = k₁ + k₂` with depth `k₁` reachable on `P` and `k₂` on `Q` (a game between the blocks is
  always redundant; games inside one block never constrain the other block).
* `dsum r₁ r₂` (disjoint union `P + Q`): no relations between the blocks.
  **L5** (`fR_dsum_ge`): `f(P + Q) ≥ f(P) + f(Q) + M(a, b)` where
  `M(a, b) = f(C_a + C_b)` is the merging depth of two chains.
* **Binary insertion** (`log_le_M`): `M(n, 1) ≥ ⌊log₂ (n + 1)⌋`.
  **L4** (`fR_insert_ge`): `f(P + {x}) ≥ f(P) + ⌊log₂ (n + 1)⌋`, and
  `gNR_succ_ge`: `g(K + 1) ≥ g(K) + ⌊log₂ (K + 1)⌋`.
-/

@[expose] public section

namespace NoisyTournament.P3.G17

open Finset NoisyTournament.LB

variable {a b : ℕ}

/-! ### Blocks of `Fin (a + b)` -/

theorem castAdd_lt_castAdd_iff {i j : Fin a} : Fin.castAdd b i < Fin.castAdd b j ↔ i < j := by
  rw [Fin.lt_iff_val_lt_val, Fin.lt_iff_val_lt_val, Fin.val_castAdd, Fin.val_castAdd]

theorem natAdd_lt_natAdd_iff {i j : Fin b} : Fin.natAdd a i < Fin.natAdd a j ↔ i < j := by
  rw [Fin.lt_iff_val_lt_val, Fin.lt_iff_val_lt_val, Fin.val_natAdd, Fin.val_natAdd]; omega

theorem castAdd_lt_natAdd (i : Fin a) (j : Fin b) : Fin.castAdd b i < Fin.natAdd a j := by
  rw [Fin.lt_iff_val_lt_val, Fin.val_castAdd, Fin.val_natAdd]; omega

theorem castAdd_ne_natAdd (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a j :=
  (castAdd_lt_natAdd i j).ne

theorem castAdd_inj {i j : Fin a} : Fin.castAdd b i = Fin.castAdd b j ↔ i = j :=
  ⟨fun h => Fin.castAdd_injective a b h, fun h => h ▸ rfl⟩

theorem natAdd_inj {i j : Fin b} : Fin.natAdd a i = Fin.natAdd a j ↔ i = j :=
  ⟨fun h => Fin.natAdd_injective b a h, fun h => h ▸ rfl⟩

/-- The order on `Fin (a + b)` placing `τ₁` on the left block and `τ₂` on the right block. -/
def sumPerm (τ₁ : Equiv.Perm (Fin a)) (τ₂ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a + b)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr τ₁ τ₂)).trans finSumFinEquiv

@[simp] theorem sumPerm_left (τ₁ : Equiv.Perm (Fin a)) (τ₂ : Equiv.Perm (Fin b)) (i : Fin a) :
    sumPerm τ₁ τ₂ (Fin.castAdd b i) = Fin.castAdd b (τ₁ i) := by
  simp [sumPerm]

@[simp] theorem sumPerm_right (τ₁ : Equiv.Perm (Fin a)) (τ₂ : Equiv.Perm (Fin b)) (j : Fin b) :
    sumPerm τ₁ τ₂ (Fin.natAdd a j) = Fin.natAdd a (τ₂ j) := by
  simp [sumPerm]

/-! ### Ordinal sum -/

/-- Ordinal sum `P ⊕ Q`. -/
def osum (r₁ : Fin a → Fin a → Prop) (r₂ : Fin b → Fin b → Prop) (x y : Fin (a + b)) : Prop :=
  Fin.addCases (motive := fun _ => Prop)
    (fun i => Fin.addCases (motive := fun _ => Prop) (fun j => r₁ i j) (fun _ => True) y)
    (fun i => Fin.addCases (motive := fun _ => Prop) (fun _ => False) (fun j => r₂ i j) y) x

/-- Disjoint union `P + Q`. -/
def dsum (r₁ : Fin a → Fin a → Prop) (r₂ : Fin b → Fin b → Prop) (x y : Fin (a + b)) : Prop :=
  Fin.addCases (motive := fun _ => Prop)
    (fun i => Fin.addCases (motive := fun _ => Prop) (fun j => r₁ i j) (fun _ => False) y)
    (fun i => Fin.addCases (motive := fun _ => Prop) (fun _ => False) (fun j => r₂ i j) y) x

variable {r₁ : Fin a → Fin a → Prop} {r₂ : Fin b → Fin b → Prop}

@[simp] theorem osum_LL (i j : Fin a) : osum r₁ r₂ (Fin.castAdd b i) (Fin.castAdd b j) = r₁ i j := by
  simp [osum]
@[simp] theorem osum_LR (i : Fin a) (j : Fin b) : osum r₁ r₂ (Fin.castAdd b i) (Fin.natAdd a j) := by
  simp [osum]
@[simp] theorem osum_RL (i : Fin b) (j : Fin a) : osum r₁ r₂ (Fin.natAdd a i) (Fin.castAdd b j) = False := by
  simp [osum]
@[simp] theorem osum_RR (i j : Fin b) : osum r₁ r₂ (Fin.natAdd a i) (Fin.natAdd a j) = r₂ i j := by
  simp [osum]
@[simp] theorem dsum_LL (i j : Fin a) : dsum r₁ r₂ (Fin.castAdd b i) (Fin.castAdd b j) = r₁ i j := by
  simp [dsum]
@[simp] theorem dsum_LR (i : Fin a) (j : Fin b) : dsum r₁ r₂ (Fin.castAdd b i) (Fin.natAdd a j) = False := by
  simp [dsum]
@[simp] theorem dsum_RL (i : Fin b) (j : Fin a) : dsum r₁ r₂ (Fin.natAdd a i) (Fin.castAdd b j) = False := by
  simp [dsum]
@[simp] theorem dsum_RR (i j : Fin b) : dsum r₁ r₂ (Fin.natAdd a i) (Fin.natAdd a j) = r₂ i j := by
  simp [dsum]

theorem osum_addEdge_left (i j : Fin a) :
    osum (addEdge r₁ i j) r₂ = addEdge (osum r₁ r₂) (Fin.castAdd b i) (Fin.castAdd b j) := by
  funext x y
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp [addEdge, castAdd_inj, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm]

theorem osum_addEdge_right (i j : Fin b) :
    osum r₁ (addEdge r₂ i j) = addEdge (osum r₁ r₂) (Fin.natAdd a i) (Fin.natAdd a j) := by
  funext x y
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp [addEdge, natAdd_inj, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm]

theorem dsum_addEdge_left (i j : Fin a) :
    dsum (addEdge r₁ i j) r₂ = addEdge (dsum r₁ r₂) (Fin.castAdd b i) (Fin.castAdd b j) := by
  funext x y
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp [addEdge, castAdd_inj, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm]

theorem dsum_addEdge_right (i j : Fin b) :
    dsum r₁ (addEdge r₂ i j) = addEdge (dsum r₁ r₂) (Fin.natAdd a i) (Fin.natAdd a j) := by
  funext x y
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp [addEdge, natAdd_inj, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm]

theorem sumPerm_mem_Ext_osum {τ₁ : Equiv.Perm (Fin a)} {τ₂ : Equiv.Perm (Fin b)}
    (h₁ : τ₁ ∈ Ext r₁) (h₂ : τ₂ ∈ Ext r₂) : sumPerm τ₁ τ₂ ∈ Ext (osum r₁ r₂) := by
  rw [mem_Ext] at h₁ h₂ ⊢
  intro x y hxy
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp only [osum_LL, osum_LR, osum_RL, osum_RR] at hxy <;>
    simp only [sumPerm_left, sumPerm_right, castAdd_lt_castAdd_iff, natAdd_lt_natAdd_iff] <;>
    first | exact h₁ _ _ hxy | exact castAdd_lt_natAdd _ _ | exact hxy.elim | exact h₂ _ _ hxy

theorem sumPerm_mem_Ext_dsum {τ₁ : Equiv.Perm (Fin a)} {τ₂ : Equiv.Perm (Fin b)}
    (h₁ : τ₁ ∈ Ext r₁) (h₂ : τ₂ ∈ Ext r₂) : sumPerm τ₁ τ₂ ∈ Ext (dsum r₁ r₂) := by
  rw [mem_Ext] at h₁ h₂ ⊢
  intro x y hxy
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp only [dsum_LL, dsum_LR, dsum_RL, dsum_RR] at hxy <;>
    simp only [sumPerm_left, sumPerm_right, castAdd_lt_castAdd_iff, natAdd_lt_natAdd_iff] <;>
    first | exact h₁ _ _ hxy | exact hxy.elim | exact h₂ _ _ hxy

theorem Ext_osum_nonempty_iff :
    (Ext (osum r₁ r₂)).Nonempty ↔ (Ext r₁).Nonempty ∧ (Ext r₂).Nonempty := by
  constructor
  · rintro ⟨σ, hσ⟩
    rw [mem_Ext] at hσ
    exact ⟨Ext_nonempty_of_restrict (Fin.castAdd b) σ fun i j h => hσ _ _ (by simpa using h),
      Ext_nonempty_of_restrict (Fin.natAdd a) σ fun i j h => hσ _ _ (by simpa using h)⟩
  · rintro ⟨⟨τ₁, h₁⟩, ⟨τ₂, h₂⟩⟩
    exact ⟨_, sumPerm_mem_Ext_osum h₁ h₂⟩

theorem Ext_dsum_nonempty (h₁ : (Ext r₁).Nonempty) (h₂ : (Ext r₂).Nonempty) :
    (Ext (dsum r₁ r₂)).Nonempty := by
  obtain ⟨τ₁, h₁⟩ := h₁
  obtain ⟨τ₂, h₂⟩ := h₂
  exact ⟨_, sumPerm_mem_Ext_dsum h₁ h₂⟩

/-- A game between the two blocks of an ordinal sum is redundant. -/
theorem osum_cross_empty (i : Fin a) (j : Fin b) :
    ((Ext (osum r₁ r₂)).filter fun σ => σ (Fin.natAdd a j) < σ (Fin.castAdd b i)) = ∅ := by
  ext σ
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt, mem_Ext]
  intro hσ
  exact (hσ _ _ (by simp)).le

/-- **Core of Theorem A.** On an ordinal sum, depth `k` is reachable iff `k = k₁ + k₂` with
`k₁` reachable on the left block and `k₂` on the right block. -/
theorem canReach_osum : ∀ (k : ℕ) (r₁ : Fin a → Fin a → Prop) (r₂ : Fin b → Fin b → Prop),
    canReach (Ext (osum r₁ r₂)) k ↔
      ∃ k₁ k₂, k₁ + k₂ = k ∧ canReach (Ext r₁) k₁ ∧ canReach (Ext r₂) k₂
  | 0, r₁, r₂ => by
      simp only [canReach_zero_iff, Ext_osum_nonempty_iff]
      constructor
      · rintro ⟨h₁, h₂⟩; exact ⟨0, 0, rfl, h₁, h₂⟩
      · rintro ⟨k₁, k₂, hk, h₁, h₂⟩
        have : k₁ = 0 := by omega
        have : k₂ = 0 := by omega
        subst k₁; subst k₂
        exact ⟨h₁, h₂⟩
  | k + 1, r₁, r₂ => by
      constructor
      · rintro ⟨x, y, h₁, h₂⟩
        induction x using Fin.addCases with
        | left i =>
          induction y using Fin.addCases with
          | left j =>
            rw [← Ext_addEdge, ← osum_addEdge_left, canReach_osum k] at h₁
            rw [← Ext_addEdge, ← osum_addEdge_left, canReach_osum k] at h₂
            obtain ⟨u₁, v₁, e₁, c₁, d₁⟩ := h₁
            obtain ⟨u₂, v₂, e₂, c₂, d₂⟩ := h₂
            refine ⟨min u₁ u₂ + 1, k - min u₁ u₂, by omega, ?_, ?_⟩
            · refine ⟨i, j, ?_, ?_⟩
              · rw [← Ext_addEdge]; exact canReach_mono (min_le_left _ _) c₁
              · rw [← Ext_addEdge]; exact canReach_mono (min_le_right _ _) c₂
            · rcases le_total u₁ u₂ with h | h
              · rw [min_eq_left h, show k - u₁ = v₁ by omega]; exact d₁
              · rw [min_eq_right h, show k - u₂ = v₂ by omega]; exact d₂
          | right j =>
            exfalso
            have := canReach_nonempty h₂
            rw [osum_cross_empty] at this
            exact Finset.not_nonempty_empty this
        | right i =>
          induction y using Fin.addCases with
          | left j =>
            exfalso
            have := canReach_nonempty h₁
            rw [osum_cross_empty] at this
            exact Finset.not_nonempty_empty this
          | right j =>
            rw [← Ext_addEdge, ← osum_addEdge_right, canReach_osum k] at h₁
            rw [← Ext_addEdge, ← osum_addEdge_right, canReach_osum k] at h₂
            obtain ⟨u₁, v₁, e₁, c₁, d₁⟩ := h₁
            obtain ⟨u₂, v₂, e₂, c₂, d₂⟩ := h₂
            refine ⟨k - min v₁ v₂, min v₁ v₂ + 1, by omega, ?_, ?_⟩
            · rcases le_total v₁ v₂ with h | h
              · rw [min_eq_left h, show k - v₁ = u₁ by omega]; exact c₁
              · rw [min_eq_right h, show k - v₂ = u₂ by omega]; exact c₂
            · refine ⟨i, j, ?_, ?_⟩
              · rw [← Ext_addEdge]; exact canReach_mono (min_le_left _ _) d₁
              · rw [← Ext_addEdge]; exact canReach_mono (min_le_right _ _) d₂
      · rintro ⟨k₁, k₂, hk, h₁, h₂⟩
        rcases k₁ with _ | m
        · obtain ⟨i, j, c₁, c₂⟩ : canReach (Ext r₂) (k + 1) := by
            rw [show k + 1 = k₂ by omega]; exact h₂
          refine ⟨Fin.natAdd a i, Fin.natAdd a j, ?_, ?_⟩
          · rw [← Ext_addEdge, ← osum_addEdge_right, canReach_osum k]
            exact ⟨0, k, by omega, h₁, by rw [← Ext_addEdge] at c₁; exact c₁⟩
          · rw [← Ext_addEdge, ← osum_addEdge_right, canReach_osum k]
            exact ⟨0, k, by omega, h₁, by rw [← Ext_addEdge] at c₂; exact c₂⟩
        · obtain ⟨i, j, c₁, c₂⟩ := h₁
          refine ⟨Fin.castAdd b i, Fin.castAdd b j, ?_, ?_⟩
          · rw [← Ext_addEdge, ← osum_addEdge_left, canReach_osum k]
            exact ⟨m, k₂, by omega, by rw [← Ext_addEdge] at c₁; exact c₁, h₂⟩
          · rw [← Ext_addEdge, ← osum_addEdge_left, canReach_osum k]
            exact ⟨m, k₂, by omega, by rw [← Ext_addEdge] at c₂; exact c₂, h₂⟩

/-- **Theorem A.** For relations `r₁`, `r₂` with linear extensions (e.g. posets),
`f(P ⊕ Q) = f(P) + f(Q)`. -/
theorem fR_osum (h₁ : (Ext r₁).Nonempty) (h₂ : (Ext r₂).Nonempty) :
    fR (osum r₁ r₂) = fR r₁ + fR r₂ := by
  have hne : (Ext (osum r₁ r₂)).Nonempty := Ext_osum_nonempty_iff.2 ⟨h₁, h₂⟩
  apply le_antisymm
  · obtain ⟨k₁, k₂, hk, c₁, c₂⟩ := (canReach_osum _ r₁ r₂).1 (canReach_fE hne)
    have := le_fE_of_canReach c₁
    have := le_fE_of_canReach c₂
    simp only [fR] at *
    omega
  · exact le_fE_of_canReach ((canReach_osum _ r₁ r₂).2
      ⟨_, _, rfl, canReach_fE h₁, canReach_fE h₂⟩)

/-- Theorem A for posets (strict partial orders). -/
theorem fR_osum_of_strictOrder (hirr₁ : ∀ x, ¬ r₁ x x) (htr₁ : ∀ x y z, r₁ x y → r₁ y z → r₁ x z)
    (hirr₂ : ∀ x, ¬ r₂ x x) (htr₂ : ∀ x y z, r₂ x y → r₂ y z → r₂ x z) :
    fR (osum r₁ r₂) = fR r₁ + fR r₂ :=
  fR_osum (Ext_nonempty_of_strictOrder hirr₁ htr₁) (Ext_nonempty_of_strictOrder hirr₂ htr₂)

/-! ### Disjoint unions: L5 -/

/-- The total order of `τ`. -/
def tot {m : ℕ} (τ : Equiv.Perm (Fin m)) : Fin m → Fin m → Prop := fun i j => τ i < τ j

/-- The chain `0 < 1 < … < m-1`. -/
def chain (m : ℕ) : Fin m → Fin m → Prop := fun i j => i < j

/-- `M(a, b) = f(C_a + C_b)`: the non-redundant depth of merging two sorted chains. -/
noncomputable def M (a b : ℕ) : ℕ := fR (dsum (chain a) (chain b))

theorem Ext_dsum_mono {r₁ r₁' : Fin a → Fin a → Prop} {r₂ r₂' : Fin b → Fin b → Prop}
    (h₁ : ∀ i j, r₁ i j → r₁' i j) (h₂ : ∀ i j, r₂ i j → r₂' i j) :
    Ext (dsum r₁' r₂') ⊆ Ext (dsum r₁ r₂) := by
  apply Ext_anti
  intro x y hxy
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp only [dsum_LL, dsum_LR, dsum_RL, dsum_RR] at hxy ⊢ <;>
    first | exact h₁ _ _ hxy | exact hxy | exact h₂ _ _ hxy

/-- Merging two sorted chains is the same game whatever the chains' orders: relabelling. -/
theorem canReach_merge (τ₁ : Equiv.Perm (Fin a)) (τ₂ : Equiv.Perm (Fin b)) {m : ℕ}
    (h : canReach (Ext (dsum (chain a) (chain b))) m) :
    canReach (Ext (dsum (tot τ₁) (tot τ₂))) m := by
  have h' := canReach_relabel (sumPerm τ₁.symm τ₂.symm) h
  refine canReach_superset ?_ h'
  intro σ hσ
  simp only [mem_filter, mem_univ, true_and, mem_Ext] at hσ
  rw [mem_Ext]
  intro x y hxy
  induction x using Fin.addCases with
  | left i =>
    induction y using Fin.addCases with
    | left j =>
      simp only [dsum_LL, tot] at hxy
      have := hσ (Fin.castAdd b (τ₁ i)) (Fin.castAdd b (τ₁ j)) (by simpa [chain] using hxy)
      simpa using this
    | right j => simp at hxy
  | right i =>
    induction y using Fin.addCases with
    | left j => simp at hxy
    | right j =>
      simp only [dsum_RR, tot] at hxy
      have := hσ (Fin.natAdd a (τ₂ i)) (Fin.natAdd a (τ₂ j)) (by simpa [chain] using hxy)
      simpa using this

/-- Sorting the blocks of a disjoint union, then merging. -/
theorem canReach_dsum_lift {m : ℕ}
    (hm : ∀ (τ₁ : Equiv.Perm (Fin a)) (τ₂ : Equiv.Perm (Fin b)),
      canReach (Ext (dsum (tot τ₁) (tot τ₂))) m) :
    ∀ (k₁ k₂ : ℕ) (r₁ : Fin a → Fin a → Prop) (r₂ : Fin b → Fin b → Prop),
      canReach (Ext r₁) k₁ → canReach (Ext r₂) k₂ → canReach (Ext (dsum r₁ r₂)) (k₁ + k₂ + m)
  | 0, 0, r₁, r₂, h₁, h₂ => by
      obtain ⟨τ₁, hτ₁⟩ := canReach_nonempty h₁
      obtain ⟨τ₂, hτ₂⟩ := canReach_nonempty h₂
      rw [mem_Ext] at hτ₁ hτ₂
      simpa using canReach_superset (Ext_dsum_mono hτ₁ hτ₂) (hm τ₁ τ₂)
  | 0, k₂ + 1, r₁, r₂, h₁, ⟨i, j, c₁, c₂⟩ => by
      rw [show 0 + (k₂ + 1) + m = (0 + k₂ + m) + 1 by omega]
      refine ⟨Fin.natAdd a i, Fin.natAdd a j, ?_, ?_⟩
      · rw [← Ext_addEdge, ← dsum_addEdge_right]
        exact canReach_dsum_lift hm 0 k₂ r₁ _ h₁ (by rw [Ext_addEdge]; exact c₁)
      · rw [← Ext_addEdge, ← dsum_addEdge_right]
        exact canReach_dsum_lift hm 0 k₂ r₁ _ h₁ (by rw [Ext_addEdge]; exact c₂)
  | k₁ + 1, k₂, r₁, r₂, ⟨i, j, c₁, c₂⟩, h₂ => by
      rw [show k₁ + 1 + k₂ + m = (k₁ + k₂ + m) + 1 by omega]
      refine ⟨Fin.castAdd b i, Fin.castAdd b j, ?_, ?_⟩
      · rw [← Ext_addEdge, ← dsum_addEdge_left]
        exact canReach_dsum_lift hm k₁ k₂ _ r₂ (by rw [Ext_addEdge]; exact c₁) h₂
      · rw [← Ext_addEdge, ← dsum_addEdge_left]
        exact canReach_dsum_lift hm k₁ k₂ _ r₂ (by rw [Ext_addEdge]; exact c₂) h₂

theorem chain_Ext_nonempty (m : ℕ) : (Ext (chain m)).Nonempty :=
  Ext_nonempty_of_potential (fun i => i.val) fun _ _ h => h

/-- **L5.** For relations `r₁`, `r₂` with linear extensions (e.g. posets),
`f(P + Q) ≥ f(P) + f(Q) + M(|P|, |Q|)`. -/
theorem fR_dsum_ge (h₁ : (Ext r₁).Nonempty) (h₂ : (Ext r₂).Nonempty) :
    fR r₁ + fR r₂ + M a b ≤ fR (dsum r₁ r₂) := by
  have hM : canReach (Ext (dsum (chain a) (chain b))) (M a b) :=
    canReach_fE (Ext_dsum_nonempty (chain_Ext_nonempty a) (chain_Ext_nonempty b))
  exact le_fE_of_canReach (canReach_dsum_lift (fun τ₁ τ₂ => canReach_merge τ₁ τ₂ hM) _ _ r₁ r₂
    (canReach_fE h₁) (canReach_fE h₂))

theorem dsum_empty : dsum (fun _ _ : Fin a => False) (fun _ _ : Fin b => False) =
    fun _ _ => False := by
  funext x y
  induction x using Fin.addCases <;> induction y using Fin.addCases <;> simp

/-- **L5 for `g`.** `g(a + b) ≥ g(a) + g(b) + M(a, b)`. -/
theorem gNR_add_ge (a b : ℕ) : gNR a + gNR b + M a b ≤ gNR (a + b) := by
  have h := fR_dsum_ge (r₁ := fun _ _ : Fin a => False) (r₂ := fun _ _ : Fin b => False)
    (by rw [Ext_empty_rel]; exact ⟨1, mem_univ _⟩) (by rw [Ext_empty_rel]; exact ⟨1, mem_univ _⟩)
  rwa [dsum_empty, fR_antichain, fR_antichain, fR_antichain] at h

/-! ### Binary insertion: `M(n, 1) ≥ ⌊log₂ (n + 1)⌋` and L4 -/

section Insertion

variable {n : ℕ}

/-- The new element `x` (the right block of `Fin (n + 1)`). -/
abbrev xNew (n : ℕ) : Fin (n + 1) := Fin.natAdd n (0 : Fin 1)

/-- Chain `C_n` plus `x`, where `x` is known to lie above the chain elements `i < lo` and below
the chain elements `i ≥ hi` (so `hi - lo + 1` slots remain). -/
def insRel (n lo hi : ℕ) (u v : Fin (n + 1)) : Prop :=
  dsum (chain n) (chain 1) u v ∨ (∃ i : Fin n, i.val < lo ∧ u = Fin.castAdd 1 i ∧ v = xNew n) ∨
    (∃ i : Fin n, hi ≤ i.val ∧ u = xNew n ∧ v = Fin.castAdd 1 i)

theorem insRel_nonempty {lo hi : ℕ} (hlh : lo ≤ hi) : (Ext (insRel n lo hi)).Nonempty := by
  refine Ext_nonempty_of_potential
    (Fin.addCases (motive := fun _ => ℕ) (fun i => 2 * i.val + 2) (fun _ => 2 * lo + 1)) ?_
  intro u v huv
  rcases huv with h | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
  · induction u using Fin.addCases with
    | left i =>
      induction v using Fin.addCases with
      | left j => simp only [dsum_LL, chain] at h; simp only [Fin.addCases_left]; omega
      | right j => simp at h
    | right i =>
      induction v using Fin.addCases with
      | left j => simp at h
      | right j => simp only [dsum_RR, chain] at h; omega
  · simp only [Fin.addCases_left, Fin.addCases_right]; omega
  · simp only [Fin.addCases_left, Fin.addCases_right]; omega

theorem Ext_insRel_mono {lo hi lo' hi' : ℕ} (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    Ext (insRel n lo' hi') ⊆ Ext (insRel n lo hi) := by
  apply Ext_anti
  rintro u v (h | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨i, by omega, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, by omega, rfl, rfl⟩)

/-- Binary insertion: with `m = hi - lo + 1` slots left, depth `⌊log₂ m⌋` is reachable. -/
theorem canReach_insRel : ∀ (m lo hi : ℕ), 1 ≤ m → hi + 1 = lo + m → hi ≤ n →
    canReach (Ext (insRel n lo hi)) (Nat.log 2 m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro lo hi hm1 hm hhi
  have hlh : lo ≤ hi := by omega
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have : Nat.log 2 m = 0 := Nat.log_of_lt hm2
    rw [this]
    exact insRel_nonempty hlh
  -- compare `x` with chain element `k = lo + m/2 - 1`
  set h := m / 2 with hh
  have h1 : 1 ≤ h := by omega
  have h2 : h ≤ m - h := by omega
  set k := lo + h - 1 with hk
  have hkn : k < n := by omega
  have hlog : Nat.log 2 m = Nat.log 2 h + 1 := by
    have := Nat.log_div_base 2 m
    have hpos : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) (by simpa using hm2)
    rw [← hh] at this; omega
  rw [hlog]
  refine ⟨xNew n, Fin.castAdd 1 ⟨k, hkn⟩, ?_, ?_⟩
  · -- `x` below chain element `k`: slots `lo..k`, i.e. `h` of them
    have c := ih h (by omega) lo k (by omega) (by omega) (by omega)
    refine canReach_superset ?_ c
    intro σ hσ
    rw [mem_filter]
    refine ⟨Ext_insRel_mono le_rfl (by omega) hσ, ?_⟩
    rw [mem_Ext] at hσ
    exact hσ _ _ (Or.inr (Or.inr ⟨⟨k, hkn⟩, le_rfl, rfl, rfl⟩))
  · -- `x` above chain element `k`: slots `k+1..hi`, i.e. `m - h` of them
    have c := ih (m - h) (by omega) (k + 1) hi (by omega) (by omega) hhi
    have c' := canReach_mono (Nat.log_mono_right h2) c
    refine canReach_superset ?_ c'
    intro σ hσ
    rw [mem_filter]
    refine ⟨Ext_insRel_mono (by omega) le_rfl hσ, ?_⟩
    rw [mem_Ext] at hσ
    exact hσ _ _ (Or.inr (Or.inl ⟨⟨k, hkn⟩, by simp, rfl, rfl⟩))

theorem insRel_full : insRel n 0 n = dsum (chain n) (chain 1) := by
  funext u v
  apply propext
  constructor
  · rintro (h | ⟨i, hi, -, -⟩ | ⟨i, hi, -, -⟩)
    · exact h
    · omega
    · have := i.2; omega
  · exact Or.inl

/-- **Binary insertion.** `M(n, 1) ≥ ⌊log₂ (n + 1)⌋`. -/
theorem log_le_M (n : ℕ) : Nat.log 2 (n + 1) ≤ M n 1 := by
  have := canReach_insRel (n := n) (n + 1) 0 n (by omega) (by omega) le_rfl
  rw [insRel_full] at this
  exact le_fE_of_canReach this

/-- **L4.** For a relation `r` on `Fin n` with a linear extension (e.g. a poset), adding a new
element `x` incomparable to everything: `f(P + {x}) ≥ f(P) + ⌊log₂ (n + 1)⌋`. -/
theorem fR_insert_ge {r : Fin n → Fin n → Prop} (hr : (Ext r).Nonempty) :
    fR r + Nat.log 2 (n + 1) ≤ fR (dsum r (fun _ _ : Fin 1 => False)) := by
  have h := fR_dsum_ge (r₁ := r) (r₂ := fun _ _ : Fin 1 => False) hr
    (by rw [Ext_empty_rel]; exact ⟨1, mem_univ _⟩)
  have := log_le_M n
  omega

end Insertion

/-- **L4 for `g`.** `g(K + 1) ≥ g(K) + ⌊log₂ (K + 1)⌋`. -/
theorem gNR_succ_ge (K : ℕ) : gNR K + Nat.log 2 (K + 1) ≤ gNR (K + 1) := by
  have h := gNR_add_ge K 1
  have := log_le_M K
  omega

end NoisyTournament.P3.G17

end
