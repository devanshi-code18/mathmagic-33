import MM33LC.Defs

namespace MM33LC

namespace Query

variable {k : ℕ}

private theorem mkPair_eq_iff (q : Query k) (a b : Fin k) (h : a ≠ b) :
    q = mkPair a b h ↔ (q.val.1 = a ∧ q.val.2 = b) ∨ (q.val.1 = b ∧ q.val.2 = a) := by
  unfold mkPair
  split <;> rename_i hab
  · simp only [Subtype.ext_iff, Prod.ext_iff]
    constructor
    · exact Or.inl
    · rintro (h₁ | ⟨h₁, h₂⟩)
      · exact h₁
      · have hq := q.property
        rw [h₁, h₂] at hq
        exact (not_lt_of_gt hab hq).elim
  · simp only [Subtype.ext_iff, Prod.ext_iff]
    constructor
    · exact Or.inr
    · rintro (⟨h₁, h₂⟩ | h₂)
      · have hq := q.property
        rw [h₁, h₂] at hq
        exact (hab hq).elim
      · exact h₂

private theorem rank_mono {σ τ : Order k} (h : ∀ q : Query k, q.answer σ = q.answer τ) :
    StrictMono (fun i => τ.symm (σ i)) := by
  intro i j hij
  have hne : σ i ≠ σ j := fun h' => (ne_of_lt hij) (σ.injective h')
  have hq := h (mkPair (σ i) (σ j) hne)
  by_cases hlt : σ i < σ j
  · simpa [mkPair, hlt, answer, hij] using hq.symm
  · have hji : ¬j < i := not_lt_of_gt hij
    have hn : ¬τ.symm (σ j) < τ.symm (σ i) := by
      simpa [mkPair, hlt, answer, hji] using hq.symm
    exact lt_of_le_of_ne (le_of_not_gt hn) (fun h' => hne (τ.symm.injective h'))

private theorem val_le_of_strictMono {f : Fin k → Fin k} (hf : StrictMono f) (i : Fin k) :
    i.val ≤ (f i).val := by
  suffices ∀ n (j : Fin k), j.val = n → n ≤ (f j).val from this i.val i rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro j hj
    let p : Fin k := ⟨n, by have := j.isLt; omega⟩
    have hjp : p < j := by change n < j.val; omega
    have h₁ := ih p rfl
    have h₂ : (f p).val < (f j).val := hf hjp
    omega

/-- An order is determined by the result of every pairwise comparison. -/
theorem ext_order {σ τ : Order k} (h : ∀ q : Query k, q.answer σ = q.answer τ) : σ = τ := by
  have h₁ := val_le_of_strictMono (rank_mono h)
  have h₂ := val_le_of_strictMono (rank_mono (fun q => (h q).symm))
  apply Equiv.ext
  intro i
  have ha := h₁ i
  have hb := h₂ (τ.symm (σ i))
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hb
  have he : τ.symm (σ i) = i := Fin.ext (Nat.le_antisymm hb ha)
  simpa using congrArg τ he

end Query

section Adjacent
variable {k : ℕ}

private theorem castSucc_ne_succ (i : Fin k) : i.castSucc ≠ i.succ := by
  simp [Fin.ext_iff]

def adjacent (σ : Order (k + 1)) (i : Fin k) : Query (k + 1) :=
  Query.mkPair (σ i.castSucc) (σ i.succ) (fun h => castSucc_ne_succ i (σ.injective h))

def swapped (σ : Order (k + 1)) (i : Fin k) : Order (k + 1) :=
  (Equiv.swap i.castSucc i.succ).trans σ

private theorem adjacent_iff (σ : Order (k + 1)) (i : Fin k) (q : Query (k + 1)) :
    q = adjacent σ i ↔
      (σ.symm q.val.1 = i.castSucc ∧ σ.symm q.val.2 = i.succ) ∨
      (σ.symm q.val.1 = i.succ ∧ σ.symm q.val.2 = i.castSucc) := by
  rw [adjacent, Query.mkPair_eq_iff]
  constructor <;> rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
  · left; exact ⟨by simpa using congrArg σ.symm h₁, by simpa using congrArg σ.symm h₂⟩
  · right; exact ⟨by simpa using congrArg σ.symm h₁, by simpa using congrArg σ.symm h₂⟩
  · left; exact ⟨by simpa using congrArg σ h₁, by simpa using congrArg σ h₂⟩
  · right; exact ⟨by simpa using congrArg σ h₁, by simpa using congrArg σ h₂⟩

private theorem adjacent_self (σ : Order (k + 1)) (i : Fin k) :
    ((σ.symm (adjacent σ i).val.1 = i.castSucc) ∧ (σ.symm (adjacent σ i).val.2 = i.succ)) ∨
    ((σ.symm (adjacent σ i).val.1 = i.succ) ∧ (σ.symm (adjacent σ i).val.2 = i.castSucc)) :=
  (adjacent_iff σ i _).mp rfl

theorem adjacent_injective (σ : Order (k + 1)) : Function.Injective (adjacent σ) := by
  intro i j h
  have hi := adjacent_self σ i
  have hj := adjacent_self σ j
  rw [h] at hi
  rcases hi with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
    rcases hj with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
    have h₅ := congrArg Fin.val (h₁.symm.trans h₃) <;>
    have h₆ := congrArg Fin.val (h₂.symm.trans h₄) <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at h₅ h₆ <;>
    apply Fin.ext <;> omega

theorem swapped_ne (σ : Order (k + 1)) (i : Fin k) : swapped σ i ≠ σ := by
  intro h
  have he : σ i.succ = σ i.castSucc := by
    simpa [swapped] using congrArg (fun f : Order (k + 1) => f i.castSucc) h
  exact castSucc_ne_succ i (σ.injective he).symm

private theorem swap_lt_iff (i : Fin k) (x y : Fin (k + 1)) :
    let a := i.castSucc
    let b := i.succ
    (Equiv.swap a b x < Equiv.swap a b y) ↔
      (if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then ¬x < y else x < y) := by
  dsimp only
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, -Fin.val_fin_lt] <;> omega

/-- Swapping consecutive positions changes precisely their comparison. -/
theorem answer_diff (σ : Order (k + 1)) (i : Fin k) (q : Query (k + 1)) :
    (q.answer σ != q.answer (swapped σ i)) = decide (q = adjacent σ i) := by
  have h := swap_lt_iff i (σ.symm q.val.1) (σ.symm q.val.2)
  dsimp only at h
  simp only [Query.answer, swapped, Equiv.symm_trans_apply, Equiv.symm_swap]
  by_cases he : q = adjacent σ i
  · have hh := (adjacent_iff σ i q).mp he
    simp only [ite_eq_left hh] at h
    rw [show decide (q = adjacent σ i) = true from decide_eq_true he]
    by_cases hlt : σ.symm q.val.1 < σ.symm q.val.2
    · have hn := mt h.mp (not_not_intro hlt)
      simp [hlt, hn]
    · have hp := h.mpr hlt
      simp [hlt, hp]
  · have hh := mt (adjacent_iff σ i q).mpr he
    simp only [ite_eq_right hh] at h
    rw [show decide (q = adjacent σ i) = false from decide_eq_false he]
    by_cases hlt : σ.symm q.val.1 < σ.symm q.val.2
    · simp [hlt, h.mpr hlt]
    · simp [hlt, mt h.mp hlt]

end Adjacent
end MM33LC
