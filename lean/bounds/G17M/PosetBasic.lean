module

public import G17M.Closure

/-! Module copy (namespace `...G17`) of `MM33P3/Poset/Basic.lean` for the sharded g(17) certificate. -/

/-!
# P3: the sorting depth `f(P)` of a poset

A poset (more generally, any relation `r` on `Fin n`) is represented by its set of linear
extensions `Ext r` (orders `σ`, `σ i` = position of `i`, with `σ i < σ j` whenever `r i j`).
The game of LB's `canReach` runs on any set `E` of orders: `canReach E k` says a non-redundant
comparison strategy of `k` further games exists (both results of every game stay consistent
with some order of `E`). `fE E` is the largest such `k` (T4's `f`), and `fR r := fE (Ext r)`.

* `fE_eq_zero_of_card_le_one`, `succ_le_fE_iff`: T4's recursion (`f = 0` on a total order,
  `f ≥ k + 1` iff some pair splits `E` into two nonempty halves each with `f ≥ k`);
* `two_pow_fE_le` (L1, counting): `2 ^ f(E) ≤ |E|`;
* `fE_mono`, `fR_antitone` (L2): adding relations never raises `f`;
* `fR_swap` (L3): if an automorphism of `r` swaps `a` and `b`, the two children of the game
  `a`-`b` have the same `f`, and `f(r) ≥ 1 + f(r + a<b)`.
-/

@[expose] public section

namespace NoisyTournament.P3.G17

open Finset NoisyTournament.LB

variable {n : ℕ}

/-! ### Sets of orders -/

theorem le_card_of_canReach {E : Finset (Equiv.Perm (Fin n))} {k : ℕ} (h : canReach E k) :
    k ≤ E.card :=
  (Nat.lt_two_pow_self).le.trans (two_pow_le_card_of_canReach h)

open Classical in
/-- `f(E)`: the largest `k` with `canReach E k` (`0` if `E` is empty). -/
noncomputable def fE (E : Finset (Equiv.Perm (Fin n))) : ℕ :=
  Nat.findGreatest (fun k => canReach E k) E.card

theorem canReach_fE {E : Finset (Equiv.Perm (Fin n))} (hE : E.Nonempty) : canReach E (fE E) := by
  classical
  unfold fE
  exact Nat.findGreatest_spec (P := fun k => canReach E k) (Nat.zero_le _) (show canReach E 0 from hE)

theorem le_fE_of_canReach {E : Finset (Equiv.Perm (Fin n))} {k : ℕ} (h : canReach E k) :
    k ≤ fE E := by
  classical
  unfold fE
  exact Nat.le_findGreatest (le_card_of_canReach h) h

/-- For a nonempty set of orders, `canReach E k ↔ k ≤ f(E)`. -/
theorem canReach_iff_le_fE {E : Finset (Equiv.Perm (Fin n))} (hE : E.Nonempty) {k : ℕ} :
    canReach E k ↔ k ≤ fE E :=
  ⟨le_fE_of_canReach, fun h => canReach_mono h (canReach_fE hE)⟩

theorem not_canReach_fE_succ {E : Finset (Equiv.Perm (Fin n))} : ¬ canReach E (fE E + 1) := by
  intro h
  have := le_fE_of_canReach h
  omega

theorem fE_empty : fE (∅ : Finset (Equiv.Perm (Fin n))) = 0 := by
  classical
  simp [fE]

/-- **L1 (counting bound).** `2 ^ f(E) ≤ |E|` for a nonempty set of orders. -/
theorem two_pow_fE_le {E : Finset (Equiv.Perm (Fin n))} (hE : E.Nonempty) : 2 ^ fE E ≤ E.card :=
  two_pow_le_card_of_canReach (canReach_fE hE)

/-- `f` of the full set of orders is `g`. -/
theorem fE_univ : fE (univ : Finset (Equiv.Perm (Fin n))) = gNR n := by
  have hne : (univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, mem_univ _⟩
  apply le_antisymm
  · exact canReach_univ_iff.1 (canReach_fE hne)
  · exact le_fE_of_canReach (canReach_univ_iff.2 le_rfl)

/-- T4's recursion, total case: a set with at most one order has `f = 0`. -/
theorem fE_eq_zero_of_card_le_one {E : Finset (Equiv.Perm (Fin n))} (h : E.card ≤ 1) :
    fE E = 0 := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact fE_empty
  have := two_pow_fE_le hE
  by_contra hne
  have : 2 ≤ 2 ^ fE E := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ fE E := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 hne)
  omega

/-- T4's recursion: `f(E) ≥ k + 1` iff some game `i`-`j` has both results consistent with some
order of `E` and both children have `f ≥ k`. -/
theorem succ_le_fE_iff {E : Finset (Equiv.Perm (Fin n))} {k : ℕ} :
    k + 1 ≤ fE E ↔ ∃ i j : Fin n, (E.filter fun σ => σ i < σ j).Nonempty ∧
      (E.filter fun σ => σ j < σ i).Nonempty ∧ k ≤ fE (E.filter fun σ => σ i < σ j) ∧
      k ≤ fE (E.filter fun σ => σ j < σ i) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [fE_empty]
  constructor
  · intro h
    obtain ⟨i, j, h1, h2⟩ := (canReach_iff_le_fE hE).2 h
    exact ⟨i, j, canReach_nonempty h1, canReach_nonempty h2, le_fE_of_canReach h1,
      le_fE_of_canReach h2⟩
  · rintro ⟨i, j, n1, n2, h1, h2⟩
    exact (canReach_iff_le_fE hE).1
      ⟨i, j, (canReach_iff_le_fE n1).2 h1, (canReach_iff_le_fE n2).2 h2⟩

/-- `canReach` is monotone in the set of orders. -/
theorem canReach_superset : ∀ {k : ℕ} {E E' : Finset (Equiv.Perm (Fin n))}, E ⊆ E' →
    canReach E k → canReach E' k
  | 0, _, _, hs, h => Finset.Nonempty.mono hs h
  | _ + 1, _, _, hs, ⟨i, j, h1, h2⟩ =>
      ⟨i, j, canReach_superset (filter_subset_filter _ hs) h1,
        canReach_superset (filter_subset_filter _ hs) h2⟩

/-- **L2 (sets).** A smaller set of consistent orders never has larger `f`. -/
theorem fE_mono {E E' : Finset (Equiv.Perm (Fin n))} (hs : E ⊆ E') : fE E ≤ fE E' := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [fE_empty]
  · exact le_fE_of_canReach (canReach_superset hs (canReach_fE hE))

/-! ### Relations and their linear extensions -/

open Classical in
/-- Linear extensions of a relation `r` on `Fin n`. -/
noncomputable def Ext (r : Fin n → Fin n → Prop) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ i j, r i j → σ i < σ j

theorem mem_Ext {r : Fin n → Fin n → Prop} {σ : Equiv.Perm (Fin n)} :
    σ ∈ Ext r ↔ ∀ i j, r i j → σ i < σ j := by
  classical
  simp [Ext]

/-- `f(r)` for a relation (a poset): `f` of its set of linear extensions. -/
noncomputable def fR (r : Fin n → Fin n → Prop) : ℕ := fE (Ext r)

/-- `r` with the result `i` before `j` added. -/
def addEdge (r : Fin n → Fin n → Prop) (i j : Fin n) : Fin n → Fin n → Prop :=
  fun x y => r x y ∨ (x = i ∧ y = j)

theorem Ext_addEdge (r : Fin n → Fin n → Prop) (i j : Fin n) :
    Ext (addEdge r i j) = (Ext r).filter fun σ => σ i < σ j := by
  ext σ
  simp only [mem_Ext, mem_filter, addEdge]
  constructor
  · intro h
    exact ⟨fun x y hxy => h x y (Or.inl hxy), h i j (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨h, hij⟩ x y (hxy | ⟨rfl, rfl⟩)
    · exact h x y hxy
    · exact hij

theorem Ext_empty_rel : Ext (fun _ _ : Fin n => False) = univ := by
  ext σ; simp [mem_Ext]

/-- `g(n)` is `f` of the antichain (the empty relation). -/
theorem fR_antichain : fR (fun _ _ : Fin n => False) = gNR n := by
  rw [fR, Ext_empty_rel, fE_univ]

theorem Ext_anti {r r' : Fin n → Fin n → Prop} (h : ∀ i j, r i j → r' i j) : Ext r' ⊆ Ext r := by
  intro σ hσ
  rw [mem_Ext] at hσ ⊢
  exact fun i j hij => hσ i j (h i j hij)

/-- **L2 (monotone).** If `r'` is `r` with relations added, `f(r') ≤ f(r)`. -/
theorem fR_antitone {r r' : Fin n → Fin n → Prop} (h : ∀ i j, r i j → r' i j) :
    fR r' ≤ fR r :=
  fE_mono (Ext_anti h)

/-- The canReach game on `Ext r`: `k + 1 ≤ f(r)` iff some game `i`-`j` has both
`r + i<j` and `r + j<i` consistent and both of `f ≥ k`. -/
theorem succ_le_fR_iff {r : Fin n → Fin n → Prop} {k : ℕ} :
    k + 1 ≤ fR r ↔ ∃ i j : Fin n, (Ext (addEdge r i j)).Nonempty ∧
      (Ext (addEdge r j i)).Nonempty ∧ k ≤ fR (addEdge r i j) ∧ k ≤ fR (addEdge r j i) := by
  simp only [fR, Ext_addEdge]
  exact succ_le_fE_iff

/-- A relation with a strictly increasing potential has a linear extension. -/
theorem Ext_nonempty_of_potential {r : Fin n → Fin n → Prop} (φ : Fin n → ℕ)
    (h : ∀ x y, r x y → φ x < φ y) : (Ext r).Nonempty := by
  have ht : ∀ x y, Relation.TransGen r x y → φ x < φ y := by
    intro x y hxy
    induction hxy with
    | single hab => exact h _ _ hab
    | tail _ hbc ih => exact ih.trans (h _ _ hbc)
  obtain ⟨σ, hσ⟩ := G17.exists_linext r (fun a ha => lt_irrefl _ (ht a a ha))
  exact ⟨σ, mem_Ext.2 fun i j hij => hσ i j (Relation.TransGen.single hij)⟩

/-- A strict partial order (irreflexive, transitive) has a linear extension. -/
theorem Ext_nonempty_of_strictOrder {r : Fin n → Fin n → Prop} (hirr : ∀ x, ¬ r x x)
    (htr : ∀ x y z, r x y → r y z → r x z) : (Ext r).Nonempty := by
  have ht : ∀ x y, Relation.TransGen r x y → r x y := by
    intro x y hxy
    induction hxy with
    | single hab => exact hab
    | tail _ hbc ih => exact htr _ _ _ ih hbc
  obtain ⟨σ, hσ⟩ := G17.exists_linext r (fun a ha => hirr a (ht a a ha))
  exact ⟨σ, mem_Ext.2 fun i j hij => hσ i j (Relation.TransGen.single hij)⟩

/-- If `σ` restricted along `e` respects `r`, then `r` has a linear extension. -/
theorem Ext_nonempty_of_restrict {m : ℕ} {r : Fin m → Fin m → Prop} (e : Fin m → Fin n)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i j, r i j → σ (e i) < σ (e j)) : (Ext r).Nonempty := by
  let s : Fin m → Fin m → Prop := fun i j => σ (e i) < σ (e j)
  have ht : ∀ x y, Relation.TransGen s x y → σ (e x) < σ (e y) := by
    intro x y hxy
    induction hxy with
    | single hab => exact hab
    | tail _ hbc ih => exact ih.trans hbc
  obtain ⟨τ, hτ⟩ := G17.exists_linext s (fun a ha => lt_irrefl _ (ht a a ha))
  exact ⟨τ, mem_Ext.2 fun i j hij => hτ i j (Relation.TransGen.single (h i j hij))⟩

/-! ### L3: comparing an automorphism-swapped pair costs nothing -/

/-- Relabelling the extension set of `r + a<b` by an automorphism `π` of `r` swapping `a, b`
gives the extension set of `r + b<a`. -/
theorem Ext_addEdge_swap {r : Fin n → Fin n → Prop} (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j, r (π i) (π j) ↔ r i j) {a b : Fin n} (ha : π a = b) (hb : π b = a) :
    (univ.filter fun τ : Equiv.Perm (Fin n) => τ * π ∈ Ext (addEdge r a b)) =
      Ext (addEdge r b a) := by
  ext τ
  simp only [mem_filter, mem_univ, true_and, mem_Ext, addEdge, Equiv.Perm.coe_mul,
    Function.comp_apply]
  constructor
  · intro h x y hxy
    rcases hxy with hxy | ⟨hx, hy⟩
    · have := h (π.symm x) (π.symm y) (Or.inl (by rw [← hπ]; simpa using hxy))
      simpa using this
    · have := h a b (Or.inr ⟨rfl, rfl⟩)
      rw [ha, hb] at this
      rw [hx, hy]; exact this
  · intro h i j hij
    rcases hij with hij | ⟨hi, hj⟩
    · exact h _ _ (Or.inl ((hπ i j).2 hij))
    · rw [hi, hj, ha, hb]; exact h _ _ (Or.inr ⟨rfl, rfl⟩)

/-- **L3.** If an automorphism `π` of `r` swaps `a` and `b` and `r + a<b` is consistent, then
both children of the game `a`-`b` have the same `f`, and `f(r) ≥ 1 + f(r + a<b)`. -/
theorem fR_swap {r : Fin n → Fin n → Prop} (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j, r (π i) (π j) ↔ r i j) {a b : Fin n} (ha : π a = b) (hb : π b = a)
    (hne : (Ext (addEdge r a b)).Nonempty) :
    fR (addEdge r a b) = fR (addEdge r b a) ∧ fR (addEdge r a b) + 1 ≤ fR r := by
  have e1 := Ext_addEdge_swap π hπ ha hb
  have e2 := Ext_addEdge_swap π hπ hb ha
  have c1 : canReach (Ext (addEdge r a b)) (fR (addEdge r a b)) := canReach_fE hne
  have c2 : canReach (Ext (addEdge r b a)) (fR (addEdge r a b)) := by
    rw [← e1]; exact canReach_relabel π c1
  have hne2 : (Ext (addEdge r b a)).Nonempty := canReach_nonempty c2
  have c3 : canReach (Ext (addEdge r a b)) (fR (addEdge r b a)) := by
    rw [← e2]; exact canReach_relabel π (canReach_fE hne2)
  have heq : fR (addEdge r a b) = fR (addEdge r b a) :=
    le_antisymm (le_fE_of_canReach c2) (le_fE_of_canReach c3)
  refine ⟨heq, ?_⟩
  apply le_fE_of_canReach
  refine ⟨a, b, ?_, ?_⟩
  · rw [← Ext_addEdge]; exact c1
  · rw [← Ext_addEdge]; exact c2

end NoisyTournament.P3.G17

end
