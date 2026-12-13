import MM33LC.Three

/-! T3's positive-block estimates, independent of the finite mask certificate. -/
namespace MM33LC.Positive

variable {d : ℕ}

structure Block (d : ℕ) where
  entry : Fin d → ℕ
  now : Fin d → ℕ
  peak : Fin d → ℕ
  losses : ℕ

abbrev Priority (d : ℕ) := Equiv.Perm (Fin d)

/-- The chosen edge minimizes the margin, then the priority rank. -/
def Least (x : Fin d → ℕ) (rank : Priority d) (i : Fin d) : Prop :=
  ∀ j, x i ≤ x j ∧ (x i = x j → rank i ≤ rank j)

theorem exists_least (hd : 0 < d) (x : Fin d → ℕ) (rank : Priority d) : ∃ i, Least x rank i := by
  classical
  have hn : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ x hn
  let ties := (Finset.univ : Finset (Fin d)).filter fun j => x j = x a
  have hties : ties.Nonempty := ⟨a, by simp [ties]⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image ties (fun j => rank j) hties
  have he : x i = x a := (Finset.mem_filter.mp hi).2
  refine ⟨i, fun j => ⟨he ▸ ha j (Finset.mem_univ j), ?_⟩⟩
  intro hj
  exact hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm.trans he⟩)

def gain (rank : Priority d) (i j : Fin d) : ℕ := if rank i < rank j then 1 else 0

structure Valid (rank : Priority d) (c : Block d) : Prop where
  entry_pos : ∀ i, 0 < c.entry i
  entry_below_peak : ∀ i, c.entry i ≤ c.peak i
  now_below_peak : ∀ i, c.now i ≤ c.peak i
  peak_bounded : ∀ i, c.peak i ≤ c.now i + c.losses
  spread : ∀ i j, i ≠ j → c.now i ≤ max (c.entry i) (c.peak j + gain rank i j)

def begin (x : Fin d → ℕ) : Block d := ⟨x, x, x, 0⟩

theorem begin_valid (rank : Priority d) {x : Fin d → ℕ} (h : ∀ i, 0 < x i) :
    Valid rank (begin x) := by
  exact ⟨h, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ => le_max_left _ _⟩

def bump (a : ℕ) (up : Bool) : ℕ := if up then a+1 else a-1

def advance (c : Block d) (i : Fin d) (up : Bool) : Block d :=
  let x := bump (c.now i) up
  ⟨c.entry, Function.update c.now i x, Function.update c.peak i (max (c.peak i) x),
    c.losses + if up then 0 else 1⟩

theorem advance_valid {c : Block d} {rank : Priority d} (h : Valid rank c)
    {i : Fin d} (hi : Least c.now rank i) (up : Bool) : Valid rank (advance c i up) := by
  let c' := advance c i up
  have hm (j : Fin d) : c.peak j ≤ c'.peak j := by
    by_cases hj : j = i <;> simp [c', advance, Function.update_apply, hj]
  have hl : c.losses ≤ c'.losses := by simp [c', advance]
  refine ⟨h.entry_pos, fun j => (h.entry_below_peak j).trans (hm j), ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j; simp [c', advance]
    · simpa [c', advance, Function.update_apply, hj] using h.now_below_peak j
  · intro j
    by_cases hj : j = i
    · subst j
      have hp := h.peak_bounded i
      cases up <;> simp [c', advance, bump] <;> omega
    · have hp := h.peak_bounded j
      cases up <;> simp [c', advance, Function.update_apply, hj] <;> omega
  · intro j w hjw
    have hs := h.spread j w hjw
    have hp := hm w
    have he : c.entry j = c'.entry j := rfl
    have hg : max (c.entry j) (c.peak w + gain rank j w) ≤
        max (c'.entry j) (c'.peak w + gain rank j w) := by rw [← he]; omega
    by_cases hj : j = i
    · subst j
      cases up
      · have hd : c'.now i ≤ c.now i := by simp [c', advance, bump]
        exact hd.trans (hs.trans hg)
      · have hh : c'.now i = c.now i + 1 := by simp [c', advance, bump]
        rw [hh]
        change c.now i + 1 ≤ max (c'.entry i) (c'.peak w + gain rank i w)
        have hw := hi w
        have hw' := h.now_below_peak w
        by_cases hf : rank i < rank w
        · rw [show gain rank i w = 1 from ite_eq_left hf]
          exact (show c.now i + 1 ≤ c'.peak w + 1 by omega).trans (le_max_right _ _)
        · have hne : rank i ≠ rank w := fun e => hjw (rank.injective e)
          have hlt : c.now i < c.now w := lt_of_le_of_ne hw.1 (fun e =>
            hne (le_antisymm (hw.2 e) (le_of_not_gt hf)))
          rw [show gain rank i w = 0 from ite_eq_right hf, Nat.add_zero]
          exact (show c.now i + 1 ≤ c'.peak w by omega).trans (le_max_right _ _)
    · have he' : c'.now j = c.now j := by simp [c', advance, Function.update_apply, hj]
      rw [he']
      exact hs.trans hg

/-- The change in time minus `(d+1)` times lies since the start of the block. -/
def drift (c : Block d) : ℤ :=
  (∑ i : Fin d, ((c.now i : ℤ) - c.entry i)) - ((d - 1 : ℕ) : ℤ) * c.losses

@[simp] theorem drift_begin (x : Fin d → ℕ) : drift (begin x) = 0 := by simp [drift, begin]

private theorem sum_update_delta (f g : Fin d → ℕ) (i : Fin d) (n : ℕ) :
    (∑ j : Fin d, ((Function.update f i n j : ℤ) - g j)) =
    (∑ j : Fin d, ((f j : ℤ) - g j)) + (n : ℤ) - f i := by
  let a := fun j => (f j : ℤ) - g j
  have he : (fun j => (Function.update f i n j : ℤ) - g j) =
      Function.update a i ((n : ℤ) - g i) := by
    funext j
    by_cases hj : j = i <;> simp [Function.update_apply, hj, a]
  rw [he, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  have ht := Finset.sum_erase_add Finset.univ a (Finset.mem_univ i)
  dsimp [a] at *
  omega

theorem drift_advance (c : Block d) (i : Fin d) (h : 0 < c.now i) (up : Bool) :
    drift (advance c i up) = drift c + 1 - if up then 0 else (d + 1 : ℕ) := by
  unfold drift advance
  dsimp only
  rw [sum_update_delta]
  have hd : 1 ≤ d := by have := i.isLt; omega
  have hcast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub hd
  rw [hcast]
  cases up <;> simp [bump, Nat.cast_sub (show 1 ≤ c.now i by omega)] <;> ring

private theorem count_gain (rank : Priority d) (w : Fin d) :
    (∑ i ∈ (Finset.univ : Finset (Fin d)).erase w, (gain rank i w : ℤ)) = (rank w).val := by
  let s := (Finset.univ : Finset (Fin d)).erase w
  have hc : (s.filter (fun i => rank i < rank w)).card = (rank w).val := by
    rw [← Fin.card_Iio (rank w)]
    apply Finset.card_bij (fun i _ => rank i)
    · intro a ha
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp ha).2
    · intro a _ b _ he
      exact rank.injective he
    · intro j hj
      refine ⟨rank.symm j, ?_, rank.apply_symm_apply j⟩
      have hlt := Finset.mem_Iio.mp hj
      have hne : rank.symm j ≠ w := by
        intro he
        have h := congrArg rank he
        simp at h
        exact (ne_of_lt hlt) h
      simp [s, hne, hlt]
  change (∑ i ∈ s, (gain rank i w : ℤ)) = (rank w).val
  simp only [gain, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.sum_filter]
  simpa using congrArg (fun n : ℕ => (n : ℤ)) hc

/-- Exiting the positive block through rank `j` costs at least `d-j` units of drift. -/
theorem exit_bound {c : Block d} {rank : Priority d} (h : Valid rank c) (w : Fin d)
    (hw : c.now w = 0) : drift c ≤ ((rank w).val : ℤ) - d := by
  let M := (c.peak w : ℤ)
  let A := ((d - 1 : ℕ) : ℤ)
  let s := (Finset.univ : Finset (Fin d)).erase w
  have hd : 1 ≤ d := by have := w.isLt; omega
  have hA : A + 1 = (d : ℤ) := by dsimp [A]; omega
  have hcard : (s.card : ℤ) = A := by simp [s, A]
  have hM : 1 ≤ M := by have := h.entry_pos w; have := h.entry_below_peak w; dsimp [M]; omega
  have hZ : M ≤ c.losses := by have := h.peak_bounded w; dsimp [M]; omega
  have hterm (i : Fin d) (hi : i ∈ s) : (c.now i : ℤ) - c.entry i ≤ M - 1 + gain rank i w := by
    have hb := h.spread i w (Finset.mem_erase.mp hi).1
    have ha := h.entry_pos i
    dsimp [M] at *
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, count_gain] at hsum
  have hone := Finset.sum_erase_add Finset.univ (fun i : Fin d => (c.now i : ℤ) - c.entry i)
    (Finset.mem_univ w)
  have hmul := mul_le_mul_of_nonneg_left hZ (show 0 ≤ A by positivity)
  have hp := h.entry_pos w
  change (∑ i : Fin d, ((c.now i : ℤ) - c.entry i)) - A * c.losses ≤ _
  change (∑ i ∈ s, ((c.now i : ℤ) - c.entry i)) + ((c.now w : ℤ) - c.entry w) = _ at hone
  rw [hw] at hone
  push_cast at hone
  linarith only [hsum, hone, hmul, hA, show (1:ℤ) ≤ c.entry w by exact_mod_cast hp]

/-- Within a positive block, any adjacent rival's current margin pays for the drift. -/
theorem prefix_bound {c : Block d} {rank : Priority d} (h : Valid rank c) (w : Fin d)
    (hw : 0 < c.now w) : drift c - (d + 1 : ℕ) * (c.now w : ℤ) ≤ -2 := by
  let M := (c.peak w : ℤ)
  let A := ((d - 1 : ℕ) : ℤ)
  let s := (Finset.univ : Finset (Fin d)).erase w
  have hA : A + 1 = (d : ℤ) := by have := w.isLt; dsimp [A]; omega
  have hcard : (s.card : ℤ) = A := by simp [s, A]
  have hM : 0 ≤ M := by positivity
  have hZ : M - c.now w ≤ c.losses := by have := h.peak_bounded w; dsimp [M]; omega
  have hterm (i : Fin d) (hi : i ∈ s) : (c.now i : ℤ) - c.entry i ≤ M := by
    have hb := h.spread i w (Finset.mem_erase.mp hi).1
    have ha := h.entry_pos i
    have hg : gain rank i w ≤ 1 := by unfold gain; split <;> omega
    dsimp [M] at *
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hone := Finset.sum_erase_add Finset.univ (fun i : Fin d => (c.now i : ℤ) - c.entry i)
    (Finset.mem_univ w)
  change (∑ i ∈ s, ((c.now i : ℤ) - c.entry i)) + ((c.now w : ℤ) - c.entry w) = _ at hone
  have hmul := mul_le_mul_of_nonneg_left hZ (show 0 ≤ A by positivity)
  have hp := h.entry_pos w
  change (∑ i : Fin d, ((c.now i : ℤ) - c.entry i)) - A * c.losses - (d + 1 : ℕ) * (c.now w : ℤ) ≤ _
  have hcoef : ((d+1 : ℕ) : ℤ) = A+2 := by push_cast; linarith
  rw [hcoef]
  linarith only [hsum, hone, hmul, show (1:ℤ) ≤ c.entry w by exact_mod_cast hp,
    show (1:ℤ) ≤ c.now w by exact_mod_cast hw]

end MM33LC.Positive
