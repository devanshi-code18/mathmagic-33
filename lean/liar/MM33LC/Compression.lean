import MM33LC.Order

namespace MM33LC

namespace Tree
variable {k : ℕ} {α : Type}

/-- At most the first `n` queries on the truthful path. -/
def prefixQueries (σ : Order k) : ℕ → Tree k α → List (Query k)
  | 0, _ => []
  | _, .leaf _ => []
  | n + 1, .ask q yes no =>
    q :: (if q.answer σ then prefixQueries σ n yes else prefixQueries σ n no)

theorem prefix_length_le (σ : Order k) (n : ℕ) (t : Tree k α) :
    (prefixQueries σ n t).length ≤ n := by
  induction n generalizing t with
  | zero => simp [prefixQueries]
  | succ d ih =>
    cases t with
    | leaf => simp [prefixQueries]
    | ask q y z => cases h : q.answer σ <;> simp [prefixQueries, h, ih]

end Tree

section Compression
open scoped Classical
variable {k : ℕ}

/-- Nonempty consistent sets have a chosen representative; empty branches never use it. -/
noncomputable def pickOrder (c : Order k → Prop) : Order k :=
  if h : ∃ s, c s then Classical.choose h else Equiv.refl _

theorem pickOrder_mem {c : Order k → Prop} (h : ∃ s, c s) : c (pickOrder c) := by
  rw [pickOrder, dite_eq_left h]
  exact Classical.choose_spec h

private def side (c : Order k → Prop) (q : Query k) (b : Bool) : Order k → Prop :=
  fun s => c s ∧ q.answer s = b

/-- Compress an initial decision tree by deleting comparisons with just one feasible answer. -/
noncomputable def compress : ℕ → SortTree k → (Order k → Prop) → SortTree k
  | 0, _, c => .leaf (pickOrder c)
  | _ + 1, .leaf _, c => .leaf (pickOrder c)
  | n + 1, .ask q yes no, c =>
    if ∃ s, side c q true s then
      if ∃ s, side c q false s then
        .ask q (compress n yes (side c q true)) (compress n no (side c q false))
      else compress n yes (side c q true)
    else compress n no (side c q false)

def Identifies (n : ℕ) (t : SortTree k) (c : Order k → Prop) : Prop :=
  ∀ s u, c s → c u → (∀ q ∈ Tree.prefixQueries s n t, q.answer s = q.answer u) → u = s

private theorem identifies_side {n : ℕ} {q : Query k} {y z : SortTree k} {c : Order k → Prop}
    (h : Identifies (n + 1) (.ask q y z) c) (b : Bool) :
    Identifies n (if b then y else z) (side c q b) := by
  intro s u hs hu hagree
  apply h s u hs.1 hu.1
  intro p hp
  rw [Tree.prefixQueries, hs.2] at hp
  rcases List.mem_cons.mp hp with (rfl | hp)
  · exact hs.2.trans hu.2.symm
  · apply hagree p
    cases b <;> simpa using hp

private theorem output_ask (q : Query k) (y z : SortTree k) (s : Order k) :
    (Tree.ask q y z).truthfulOutput s = if q.answer s then y.truthfulOutput s else z.truthfulOutput s := by
  cases h : q.answer s <;> simp [Tree.truthfulOutput, Tree.eval, Tree.truthful, h] <;> rfl

theorem compress_correct {n : ℕ} {t : SortTree k} {c : Order k → Prop}
    (h : Identifies n t c) {s : Order k} (hs : c s) : (compress n t c).truthfulOutput s = s := by
  induction n generalizing t c with
  | zero =>
    exact h s (pickOrder c) hs (pickOrder_mem ⟨s, hs⟩) (by simp [Tree.prefixQueries])
  | succ n ih =>
    cases t with
    | leaf =>
      exact h s (pickOrder c) hs (pickOrder_mem ⟨s, hs⟩) (by simp [Tree.prefixQueries])
    | ask q y z =>
      have hy : Identifies n y (side c q true) := identifies_side h true
      have hz : Identifies n z (side c q false) := identifies_side h false
      by_cases hit : ∃ u, side c q true u
      · by_cases miss : ∃ u, side c q false u
        · rw [compress, ite_eq_left hit, ite_eq_left miss, output_ask]
          cases hq : q.answer s
          · simpa [hq] using ih hz (show side c q false s from ⟨hs,hq⟩)
          · simpa [hq] using ih hy (show side c q true s from ⟨hs,hq⟩)
        · have hq : q.answer s = true := by
            cases he : q.answer s
            · exact (miss ⟨s, hs, he⟩).elim
            · rfl
          simpa [compress, hit, miss] using ih hy (show side c q true s from ⟨hs,hq⟩)
      · have hq : q.answer s = false := by
          cases he : q.answer s
          · rfl
          · exact (hit ⟨s, hs, he⟩).elim
        simpa [compress, hit] using ih hz (show side c q false s from ⟨hs,hq⟩)

private theorem skip_card {β : Type} [DecidableEq β] (q : β) (xs seen : Finset β) :
    (xs \ seen).card ≤ ((insert q xs) \ seen).card := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1,
    (Finset.mem_sdiff.mp hx).2⟩

private theorem split_card {β : Type} [DecidableEq β] {q : β} (xs seen : Finset β)
    (h : q ∉ seen) :
    ((insert q xs) \ seen).card = (xs \ insert q seen).card + 1 := by
  have he : (insert q xs) \ seen = insert q (xs \ insert q seen) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    by_cases hx : x = q
    · subst x; simp [h]
    · simp [hx]
  rw [he, Finset.card_insert_of_notMem]
  simp

/-- On a nonempty candidate subtree, all branches of the compressed tree are feasible.
    Its height is bounded by the largest number of distinct, not already known queries
    on any truthful path in that subtree. -/
theorem compress_height_aux {n : ℕ} {t : SortTree k} {c : Order k → Prop}
    {seen : Finset (Query k)} {d : ℕ} (hn : ∃ s, c s)
    (known : ∀ q ∈ seen, ∀ s u, c s → c u → q.answer s = q.answer u)
    (bound : ∀ s, c s → ((Tree.prefixQueries s n t).toFinset \ seen).card ≤ d) :
    (compress n t c).height ≤ d := by
  induction n generalizing t c seen d with
  | zero => simp [compress, Tree.height]
  | succ n ih =>
    cases t with
    | leaf => simp [compress, Tree.height]
    | ask q y z =>
      have bside (b : Bool) (s : Order k) (h : side c q b s) :
          ((insert q (Tree.prefixQueries s n (if b then y else z)).toFinset) \ seen).card ≤ d := by
        cases b <;> simpa [Tree.prefixQueries, h.2] using bound s h.1
      have sub (b : Bool) :
          ∀ p ∈ seen, ∀ s u, side c q b s → side c q b u → p.answer s = p.answer u :=
        fun p hp s u hs hu => known p hp s u hs.1 hu.1
      by_cases hit : ∃ s, side c q true s
      · by_cases miss : ∃ s, side c q false s
        · have fresh : q ∉ seen := by
            intro hq
            obtain ⟨s, hs⟩ := hit
            obtain ⟨u, hu⟩ := miss
            have he := known q hq s u hs.1 hu.1
            simp [hs.2, hu.2] at he
          have dpos : 0 < d := by
            obtain ⟨s, hs⟩ := hit
            have hb := bside true s hs
            rw [split_card _ _ fresh] at hb
            omega
          have bsplit (b : Bool) (ex : ∃ s, side c q b s) :
              (compress n (if b then y else z) (side c q b)).height ≤ d - 1 := by
            apply ih (seen := insert q seen) ex
            · intro r hr s u hs hu
              rcases Finset.mem_insert.mp hr with (rfl | hr)
              · exact hs.2.trans hu.2.symm
              · exact sub b r hr s u hs hu
            · intro s hs
              have hb := bside b s hs
              rw [split_card _ _ fresh] at hb
              omega
          have hy := bsplit true hit
          have hz := bsplit false miss
          rw [compress, ite_eq_left hit, ite_eq_left miss, Tree.height]
          simp only [ite_true, Bool.false_eq_true, ite_false] at hy hz
          omega
        · rw [compress, ite_eq_left hit, ite_eq_right miss]
          apply ih hit (sub true)
          intro s hs
          exact (skip_card q _ _).trans (bside true s hs)
      · rw [compress, ite_eq_right hit]
        have miss : ∃ s, side c q false s := by
          obtain ⟨s, hs⟩ := hn
          cases hb : q.answer s
          · exact ⟨s, hs, hb⟩
          · exact (hit ⟨s, hs, hb⟩).elim
        apply ih miss (sub false)
        intro s hs
        exact (skip_card q _ _).trans (bside false s hs)

theorem compress_height {n d : ℕ} {t : SortTree k} {c : Order k → Prop}
    (hn : ∃ s, c s) (hb : ∀ s, c s → (Tree.prefixQueries s n t).toFinset.card ≤ d) :
    (compress n t c).height ≤ d :=
  compress_height_aux (seen := ∅) hn (by simp) (by simpa using hb)

end Compression
end MM33LC
