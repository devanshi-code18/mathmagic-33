module

public import G17M.Lists

/-! Module copy (namespace `...G17`) of `MM33LB/Closure.lean` for the sharded g(17) certificate. -/

/-!
# `g(K)` in the transitive-closure formulation of the notes

The notes define a game `{i, j}` as redundant if `i` and `j` are already ordered by the
transitive closure of the earlier results. `nonredundant_iff` proves this is the same as
"both results are consistent with some order" (the formulation of `canReach`), using that an
acyclic relation on `Fin K` has a linear extension (`exists_linext`, finite Szpilrajn). Hence
`ncReach` (the notes' notion: a strategy whose first `n` levels only compare pairs that are
incomparable in the transitive closure of the results so far) agrees with `canReach`, and
`gNR K` is the notes' `g(K)` (`gNR_eq_notes`).
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset Relation

variable {K : ℕ}

/-- Orders consistent with the results `R` (`(a, b) ∈ R`: `a` beat `b`). -/
def cons (R : List (Fin K × Fin K)) : Finset (Equiv.Perm (Fin K)) :=
  univ.filter fun σ => ∀ p ∈ R, σ p.1 < σ p.2

/-- The result relation. -/
def beat (R : List (Fin K × Fin K)) (a b : Fin K) : Prop := (a, b) ∈ R

theorem lt_of_transGen {R : List (Fin K × Fin K)} {σ : Equiv.Perm (Fin K)} (hσ : σ ∈ cons R)
    {a b : Fin K} (h : TransGen (beat R) a b) : σ a < σ b := by
  simp only [cons, mem_filter, mem_univ, true_and] at hσ
  induction h with
  | single hab => exact hσ _ hab
  | tail _ hbc ih => exact ih.trans (hσ _ hbc)

/-- An acyclic relation on `Fin K` has a linear extension. -/
theorem exists_linext (r : Fin K → Fin K → Prop) (hacyc : ∀ a, ¬ TransGen r a a) :
    ∃ σ : Equiv.Perm (Fin K), ∀ a b, TransGen r a b → σ a < σ b := by
  classical
  haveI : IsTrans (Fin K) (TransGen r) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  haveI : Std.Irrefl (TransGen r) := ⟨hacyc⟩
  have wf : WellFounded (TransGen r) := Finite.wellFounded_of_trans_of_irrefl _
  let rB : Fin K → Fin K → Bool := fun a b => decide (TransGen r a b)
  have key : ∀ n (S : Finset (Fin K)), S.card = n → 0 < (VL rB S).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro S hS
    rw [card_VL]
    split_ifs with h0
    · exact Nat.one_pos
    · obtain ⟨x, hxS, hmin⟩ := wf.has_min (S : Set (Fin K))
        (by obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 h0; exact ⟨y, hy⟩)
      have hm : ∀ y ∈ S, rB y x = false := by
        intro y hy
        simp only [rB, decide_eq_false_iff_not]
        exact hmin y hy
      have hpos := ih _ (hS ▸ Finset.card_erase_lt_of_mem hxS) (S.erase x) rfl
      have : (if ∀ y ∈ S, rB y x = false then (VL rB (S.erase x)).card else 0) ≤
          ∑ z ∈ S, if ∀ y ∈ S, rB y z = false then (VL rB (S.erase z)).card else 0 :=
        Finset.single_le_sum (f := fun z => if ∀ y ∈ S, rB y z = false then
          (VL rB (S.erase z)).card else 0) (fun _ _ => Nat.zero_le _) hxS
      rw [if_pos hm] at this
      omega
  have h := key _ univ rfl
  rw [← card_ExtR] at h
  obtain ⟨σ, hσ⟩ := Finset.card_pos.1 h
  refine ⟨σ, fun a b hab => ?_⟩
  simp only [ExtR, mem_filter, mem_univ, true_and] at hσ
  exact hσ a b (by simp [rB, hab])

theorem transGen_cons_cases {R : List (Fin K × Fin K)} {i j a b : Fin K}
    (h : TransGen (beat ((i, j) :: R)) a b) :
    TransGen (beat R) a b ∨
      ((a = i ∨ TransGen (beat R) a i) ∧ (b = j ∨ TransGen (beat R) j b)) := by
  induction h with
  | @single c hc =>
    simp only [beat, List.mem_cons, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩ | hc
    · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
    · exact Or.inl (TransGen.single hc)
  | @tail c d _ hcd ih =>
    simp only [beat, List.mem_cons, Prod.mk.injEq] at hcd
    rcases hcd with ⟨rfl, rfl⟩ | hcd
    · rcases ih with h1 | ⟨h1, _⟩
      · exact Or.inr ⟨Or.inr h1, Or.inl rfl⟩
      · exact Or.inr ⟨h1, Or.inl rfl⟩
    · rcases ih with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.tail hcd)
      · refine Or.inr ⟨h1, Or.inr ?_⟩
        rcases h2 with rfl | h2
        · exact TransGen.single hcd
        · exact h2.tail hcd

theorem cons_filter (R : List (Fin K × Fin K)) (i j : Fin K) :
    (cons R).filter (fun σ => σ i < σ j) = cons ((i, j) :: R) := by
  ext σ
  simp only [cons, mem_filter, mem_univ, true_and, List.mem_cons, forall_eq_or_imp]
  tauto

/-- **Non-redundancy, two formulations.** For consistent results `R`, a game `{i, j}`
compares players not ordered by the transitive closure of `R` iff both results remain
consistent with some order. -/
theorem nonredundant_iff (R : List (Fin K × Fin K)) (hR : (cons R).Nonempty) (i j : Fin K) :
    (i ≠ j ∧ ¬ TransGen (beat R) i j ∧ ¬ TransGen (beat R) j i) ↔
      ((cons R).filter (fun σ => σ i < σ j)).Nonempty ∧
        ((cons R).filter (fun σ => σ j < σ i)).Nonempty := by
  obtain ⟨σ0, hσ0⟩ := hR
  have acyc : ∀ a, ¬ TransGen (beat R) a a := fun a h =>
    lt_irrefl _ (lt_of_transGen hσ0 h)
  -- one direction of each orientation
  have side : ∀ x y : Fin K, x ≠ y → ¬ TransGen (beat R) y x →
      ((cons R).filter (fun σ => σ x < σ y)).Nonempty := by
    intro x y hxy hyx
    have acyc' : ∀ a, ¬ TransGen (beat ((x, y) :: R)) a a := by
      intro a ha
      rcases transGen_cons_cases ha with h | ⟨h1, h2⟩
      · exact acyc a h
      · rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
        · exact hxy h2
        · exact hyx h2
        · subst h2; exact hyx h1
        · exact hyx (h2.trans h1)
    obtain ⟨σ, hσ⟩ := exists_linext _ acyc'
    refine ⟨σ, ?_⟩
    rw [cons_filter]
    simp only [cons, mem_filter, mem_univ, true_and]
    exact fun p hp => hσ _ _ (TransGen.single hp)
  constructor
  · rintro ⟨hij, h1, h2⟩
    exact ⟨side i j hij h2, side j i (Ne.symm hij) h1⟩
  · rintro ⟨⟨σ, hσ⟩, ⟨τ, hτ⟩⟩
    simp only [mem_filter] at hσ hτ
    refine ⟨fun h => by subst h; exact lt_irrefl _ hσ.2, fun h => ?_, fun h => ?_⟩
    · exact lt_asymm (lt_of_transGen hτ.1 h) hτ.2
    · exact lt_asymm (lt_of_transGen hσ.1 h) hσ.2

/-- The notes' notion: a strategy of `n` more games from results `R`, every game comparing two
players not ordered by the transitive closure of the results so far. -/
def ncReach : List (Fin K × Fin K) → ℕ → Prop
  | _, 0 => True
  | R, n + 1 => ∃ i j : Fin K, i ≠ j ∧ ¬ TransGen (beat R) i j ∧ ¬ TransGen (beat R) j i ∧
      ncReach ((i, j) :: R) n ∧ ncReach ((j, i) :: R) n

theorem ncReach_iff : ∀ (n : ℕ) (R : List (Fin K × Fin K)), (cons R).Nonempty →
    (ncReach R n ↔ canReach (cons R) n)
  | 0, R, hR => by simp [ncReach, canReach, hR]
  | n + 1, R, hR => by
      simp only [ncReach, canReach]
      constructor
      · rintro ⟨i, j, hij, h1, h2, hl, hr⟩
        obtain ⟨n1, n2⟩ := (nonredundant_iff R hR i j).1 ⟨hij, h1, h2⟩
        refine ⟨i, j, ?_, ?_⟩
        · rw [cons_filter] at n1 ⊢; exact (ncReach_iff n _ n1).1 hl
        · rw [cons_filter] at n2 ⊢; exact (ncReach_iff n _ n2).1 hr
      · rintro ⟨i, j, hl, hr⟩
        have n1 := canReach_nonempty hl
        have n2 := canReach_nonempty hr
        obtain ⟨hij, h1, h2⟩ := (nonredundant_iff R hR i j).2 ⟨n1, n2⟩
        rw [cons_filter] at n1 n2 hl hr
        exact ⟨i, j, hij, h1, h2, (ncReach_iff n _ n1).2 hl, (ncReach_iff n _ n2).2 hr⟩

theorem cons_nil : cons ([] : List (Fin K × Fin K)) = univ := by
  ext σ; simp [cons]

/-- `gNR K` is the notes' `g(K)`: for every `n`, a strategy whose first `n` levels never compare
two players already ordered by the transitive closure of the earlier results exists iff
`n ≤ gNR K`. -/
theorem gNR_eq_notes (n : ℕ) : ncReach ([] : List (Fin K × Fin K)) n ↔ n ≤ gNR K := by
  rw [ncReach_iff n [] (by rw [cons_nil]; exact ⟨1, mem_univ _⟩), cons_nil, canReach_univ_iff]

end NoisyTournament.LB.G17

end
