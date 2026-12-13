import MM33P3.Poset.Sum

/-!
# P3: `e(P ⊕ Q) = e(P) · e(Q)` and additivity of the loss over ordinal sums

`card_Ext_osum`: the linear extensions of an ordinal sum are exactly the concatenations of a
linear extension of each block (`Ext_osum_eq_image`), so `e(P ⊕ Q) = e(P) e(Q)`.
With Theorem A this gives `loss_osum`: the loss `λ(P) = log₂ e(P) − f(P)` is additive,
`λ(P ⊕ Q) = λ(P) + λ(Q)`.
-/

namespace NoisyTournament.P3

open Finset NoisyTournament.LB

variable {a b : ℕ} {r₁ : Fin a → Fin a → Prop} {r₂ : Fin b → Fin b → Prop}

theorem left_lt {σ : Equiv.Perm (Fin (a + b))} (hσ : σ ∈ Ext (osum r₁ r₂)) (i : Fin a) :
    (σ (Fin.castAdd b i) : ℕ) < a := by
  rw [mem_Ext] at hσ
  have hinj : Set.InjOn (fun j : Fin b => σ (Fin.natAdd a j)) (univ : Finset (Fin b)) :=
    fun x _ y _ h => Fin.natAdd_injective b a (σ.injective h)
  have hmaps : ∀ j ∈ (univ : Finset (Fin b)), (fun j : Fin b => σ (Fin.natAdd a j)) j ∈
      Finset.Ioi (σ (Fin.castAdd b i)) := by
    intro j _
    rw [Finset.mem_Ioi]
    exact hσ _ _ (by simp)
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_univ, Fintype.card_fin, Fin.card_Ioi] at this
  have := (σ (Fin.castAdd b i)).2
  omega

theorem right_ge {σ : Equiv.Perm (Fin (a + b))} (hσ : σ ∈ Ext (osum r₁ r₂)) (j : Fin b) :
    a ≤ (σ (Fin.natAdd a j) : ℕ) := by
  rw [mem_Ext] at hσ
  have hinj : Set.InjOn (fun i : Fin a => σ (Fin.castAdd b i)) (univ : Finset (Fin a)) :=
    fun x _ y _ h => Fin.castAdd_injective a b (σ.injective h)
  have hmaps : ∀ i ∈ (univ : Finset (Fin a)), (fun i : Fin a => σ (Fin.castAdd b i)) i ∈
      Finset.Iio (σ (Fin.natAdd a j)) := by
    intro i _
    rw [Finset.mem_Iio]
    exact hσ _ _ (by simp)
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_univ, Fintype.card_fin, Fin.card_Iio] at this

/-- The left block of `σ`. -/
noncomputable def leftPerm {σ : Equiv.Perm (Fin (a + b))} (hσ : σ ∈ Ext (osum r₁ r₂)) :
    Equiv.Perm (Fin a) :=
  Equiv.ofBijective (fun i => ⟨σ (Fin.castAdd b i), left_lt hσ i⟩)
    (Finite.injective_iff_bijective.1 fun x y h => by
      have := congrArg Fin.val h
      simp only at this
      exact Fin.castAdd_injective a b (σ.injective (Fin.ext this)))

/-- The right block of `σ`. -/
noncomputable def rightPerm {σ : Equiv.Perm (Fin (a + b))} (hσ : σ ∈ Ext (osum r₁ r₂)) :
    Equiv.Perm (Fin b) :=
  Equiv.ofBijective (fun j => ⟨σ (Fin.natAdd a j) - a, by have := (σ (Fin.natAdd a j)).2; have := j.2; omega⟩)
    (Finite.injective_iff_bijective.1 fun x y h => by
      have := congrArg Fin.val h
      simp only at this
      have h1 := right_ge hσ x
      have h2 := right_ge hσ y
      exact Fin.natAdd_injective b a (σ.injective (Fin.ext (by omega))))

theorem sumPerm_left_right {σ : Equiv.Perm (Fin (a + b))} (hσ : σ ∈ Ext (osum r₁ r₂)) :
    sumPerm (leftPerm hσ) (rightPerm hσ) = σ := by
  ext x
  induction x using Fin.addCases with
  | left i => simp [leftPerm]
  | right j =>
    have := right_ge hσ j
    simp only [sumPerm_right, Fin.val_natAdd, rightPerm, Equiv.ofBijective_apply]
    omega

theorem leftPerm_mem {σ : Equiv.Perm (Fin (a + b))} (hσ : σ ∈ Ext (osum r₁ r₂)) :
    leftPerm hσ ∈ Ext r₁ := by
  have h := hσ
  rw [mem_Ext] at h ⊢
  intro i j hij
  have := h (Fin.castAdd b i) (Fin.castAdd b j) (by simp only [osum_LL]; exact hij)
  show (σ (Fin.castAdd b i) : ℕ) < σ (Fin.castAdd b j)
  exact this

theorem rightPerm_mem {σ : Equiv.Perm (Fin (a + b))} (hσ : σ ∈ Ext (osum r₁ r₂)) :
    rightPerm hσ ∈ Ext r₂ := by
  have h := hσ
  rw [mem_Ext] at h ⊢
  intro i j hij
  have := h (Fin.natAdd a i) (Fin.natAdd a j) (by simp only [osum_RR]; exact hij)
  have hi := right_ge hσ i
  have hj := right_ge hσ j
  show (σ (Fin.natAdd a i) : ℕ) - a < σ (Fin.natAdd a j) - a
  have : (σ (Fin.natAdd a i) : ℕ) < σ (Fin.natAdd a j) := this
  omega

theorem sumPerm_injective :
    Function.Injective (fun p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) => sumPerm p.1 p.2) := by
  rintro ⟨τ₁, τ₂⟩ ⟨τ₁', τ₂'⟩ h
  simp only at h
  have h1 : τ₁ = τ₁' := by
    ext i
    have := congrArg (fun σ : Equiv.Perm (Fin (a + b)) => (σ (Fin.castAdd b i) : ℕ)) h
    simpa using this
  have h2 : τ₂ = τ₂' := by
    ext j
    have := congrArg (fun σ : Equiv.Perm (Fin (a + b)) => (σ (Fin.natAdd a j) : ℕ)) h
    simpa using this
  rw [h1, h2]

/-- The linear extensions of `P ⊕ Q` are the concatenations of extensions of `P` and `Q`. -/
theorem Ext_osum_eq_image :
    Ext (osum r₁ r₂) = ((Ext r₁) ×ˢ (Ext r₂)).image fun p => sumPerm p.1 p.2 := by
  ext σ
  simp only [mem_image, mem_product, Prod.exists]
  constructor
  · intro hσ
    exact ⟨_, _, ⟨leftPerm_mem hσ, rightPerm_mem hσ⟩, sumPerm_left_right hσ⟩
  · rintro ⟨τ₁, τ₂, ⟨h₁, h₂⟩, rfl⟩
    exact sumPerm_mem_Ext_osum h₁ h₂

/-- `e(P ⊕ Q) = e(P) · e(Q)`. -/
theorem card_Ext_osum : (Ext (osum r₁ r₂)).card = (Ext r₁).card * (Ext r₂).card := by
  rw [Ext_osum_eq_image, Finset.card_image_of_injective _ sumPerm_injective, Finset.card_product]

/-- The loss `λ(P) = log₂ e(P) − f(P)`. -/
noncomputable def loss {n : ℕ} (r : Fin n → Fin n → Prop) : ℝ :=
  Real.logb 2 ((Ext r).card : ℝ) - fR r

/-- **The loss is additive over ordinal sums**: `λ(P ⊕ Q) = λ(P) + λ(Q)` (Theorem A and
`e(P ⊕ Q) = e(P) e(Q)`). -/
theorem loss_osum (h₁ : (Ext r₁).Nonempty) (h₂ : (Ext r₂).Nonempty) :
    loss (osum r₁ r₂) = loss r₁ + loss r₂ := by
  have c₁ : ((Ext r₁).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 h₁).ne'
  have c₂ : ((Ext r₂).card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 h₂).ne'
  simp only [loss, card_Ext_osum, fR_osum h₁ h₂]
  push_cast
  rw [Real.logb_mul c₁ c₂]
  ring

end NoisyTournament.P3
