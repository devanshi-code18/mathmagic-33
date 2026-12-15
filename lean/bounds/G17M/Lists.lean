module

public import MM33LB.GDef

/-! Module copy (namespace `...G17`) of `MM33LB/GCert/Lists.lean` for the sharded g(17) certificate. -/

/-!
# Counting linear extensions: specification via lists

For a relation `r` on `Fin K`, `ExtR r` is the set of orders `σ` with `σ i < σ j` whenever
`r i j`. `VL r S` is the finite set of "valid" orderings of `S`: lists listing `S` once each in
which every element is `r`-minimal among itself and the elements after it. We prove
`(ExtR r).card = (VL r univ).card` and the recursion
`#VL r S = Σ_{x ∈ S minimal} #VL r (S \ {x})` (`card_VL`), which the DP counter implements.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset

variable {K : ℕ} (r : Fin K → Fin K → Bool)

/-- Linear extensions of `r`. -/
def ExtR : Finset (Equiv.Perm (Fin K)) :=
  univ.filter fun σ => ∀ i j : Fin K, r i j = true → σ i < σ j

/-- Valid list: no element is `r`-above an element listed before it, and `r` is irreflexive on it. -/
def Good (l : List (Fin K)) : Prop :=
  l.Pairwise (fun a b => r b a = false) ∧ ∀ a ∈ l, r a a = false

/-- Valid orderings of `S`. -/
def VL (S : Finset (Fin K)) : Finset (List (Fin K)) :=
  if S = ∅ then {[]} else
    S.attach.biUnion fun x =>
      if ∀ y ∈ S, r y x.1 = false then
        (VL (S.erase x.1)).map ⟨List.cons x.1, List.cons_injective⟩
      else ∅
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem x.2

theorem mem_VL_aux : ∀ (n : ℕ) (S : Finset (Fin K)), S.card = n → ∀ l : List (Fin K),
    l ∈ VL r S ↔ l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ Good r l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS l
  rw [VL]
  split_ifs with hS0
  · subst hS0
    simp only [mem_singleton, notMem_empty, iff_false]
    constructor
    · rintro rfl
      exact ⟨List.nodup_nil, fun x => List.not_mem_nil, by simp [Good]⟩
    · rintro ⟨_, hm, _⟩
      exact List.eq_nil_iff_forall_not_mem.2 hm
  · simp only [mem_biUnion, mem_attach, true_and]
    constructor
    · rintro ⟨⟨x, hx⟩, hl⟩
      split_ifs at hl with hmin
      · simp only [mem_map, Function.Embedding.coeFn_mk] at hl
        obtain ⟨l', hl', rfl⟩ := hl
        have hlt : (S.erase x).card < n := hS ▸ Finset.card_erase_lt_of_mem hx
        rw [ih _ hlt (S.erase x) rfl l'] at hl'
        obtain ⟨hnd, hmem, hgood⟩ := hl'
        refine ⟨List.nodup_cons.2 ⟨fun h => by simpa using (hmem x).1 h, hnd⟩, ?_, ?_⟩
        · intro z
          rw [List.mem_cons, hmem z, mem_erase]
          constructor
          · rintro (rfl | ⟨_, hz⟩)
            · exact hx
            · exact hz
          · intro hz
            by_cases hzx : z = x
            · exact Or.inl hzx
            · exact Or.inr ⟨hzx, hz⟩
        · refine ⟨List.pairwise_cons.2 ⟨fun y hy => hmin y ?_, hgood.1⟩, ?_⟩
          · exact (mem_erase.1 ((hmem y).1 hy)).2
          · intro a ha
            rcases List.mem_cons.1 ha with rfl | ha
            · exact hmin a hx
            · exact hgood.2 a ha
      · simp at hl
    · rintro ⟨hnd, hmem, hgood⟩
      cases l with
      | nil =>
        exfalso
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hS0
        simpa using (hmem x).2 hx
      | cons x l' =>
        have hx : x ∈ S := (hmem x).1 List.mem_cons_self
        refine ⟨⟨x, hx⟩, ?_⟩
        have hmin : ∀ y ∈ S, r y x = false := by
          intro y hy
          rcases List.mem_cons.1 ((hmem y).2 hy) with rfl | h
          · exact hgood.2 _ List.mem_cons_self
          · exact (List.pairwise_cons.1 hgood.1).1 y h
        rw [if_pos hmin]
        simp only [mem_map, Function.Embedding.coeFn_mk, List.cons.injEq]
        refine ⟨l', ?_, by simp⟩
        have hlt : (S.erase x).card < n := hS ▸ Finset.card_erase_lt_of_mem hx
        rw [ih _ hlt (S.erase x) rfl l']
        have hnd' := List.nodup_cons.1 hnd
        refine ⟨hnd'.2, ?_, ?_⟩
        · intro z
          rw [mem_erase, ← hmem z, List.mem_cons]
          constructor
          · intro hz
            exact ⟨fun h => hnd'.1 (h ▸ hz), Or.inr hz⟩
          · rintro ⟨hzx, rfl | hz⟩
            · exact absurd rfl hzx
            · exact hz
        · exact ⟨(List.pairwise_cons.1 hgood.1).2, fun a ha => hgood.2 a (List.mem_cons_of_mem _ ha)⟩

theorem mem_VL (S : Finset (Fin K)) (l : List (Fin K)) :
    l ∈ VL r S ↔ l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ Good r l :=
  mem_VL_aux r _ S rfl l

theorem card_VL (S : Finset (Fin K)) :
    (VL r S).card = if S = ∅ then 1 else
      ∑ x ∈ S, if ∀ y ∈ S, r y x = false then (VL r (S.erase x)).card else 0 := by
  rw [VL]
  split_ifs with hS0
  · exact card_singleton _
  · rw [card_biUnion]
    · rw [← Finset.sum_attach S (fun x => if ∀ y ∈ S, r y x = false then (VL r (S.erase x)).card else 0)]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · intro x _ y _ hxy
      rw [Function.onFun]
      split_ifs <;> try simp only [disjoint_empty_left, disjoint_empty_right]
      rw [disjoint_left]
      intro l h1 h2
      simp only [mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨l1, _, rfl⟩ := h1
      obtain ⟨l2, _, h⟩ := h2
      exact hxy (Subtype.ext (List.cons.inj h).1.symm)

/-- Players in rank order. -/
def toL (σ : Equiv.Perm (Fin K)) : List (Fin K) := List.ofFn fun k => σ.symm k

theorem toL_injective : Function.Injective (toL (K := K)) := by
  intro σ τ h
  have := List.ofFn_injective h
  have h2 : σ.symm = τ.symm := Equiv.ext (congrFun this)
  exact Equiv.symm_bijective.injective h2

theorem toL_nodup (σ : Equiv.Perm (Fin K)) : (toL σ).Nodup :=
  List.nodup_ofFn.2 σ.symm.injective

theorem mem_toL (σ : Equiv.Perm (Fin K)) (x : Fin K) : x ∈ toL σ := by
  rw [toL, List.mem_ofFn]
  exact ⟨σ x, by simp⟩

theorem good_toL_iff (σ : Equiv.Perm (Fin K)) : Good r (toL σ) ↔ σ ∈ ExtR r := by
  rw [Good, toL, List.pairwise_ofFn, ExtR, mem_filter]
  simp only [mem_univ, true_and, List.forall_mem_ofFn_iff]
  constructor
  · rintro ⟨h1, h2⟩ i j hij
    by_contra hlt
    rcases (not_lt.1 hlt).lt_or_eq with h | h
    · have := @h1 (σ j) (σ i) h
      simp only [Equiv.symm_apply_apply] at this
      rw [this] at hij; exact absurd hij (by simp)
    · have : j = i := σ.injective h
      subst this
      have := h2 (σ j)
      simp only [Equiv.symm_apply_apply] at this
      rw [this] at hij; exact absurd hij (by simp)
  · intro h
    refine ⟨fun {i j} hij => ?_, fun i => ?_⟩
    · by_contra hc
      have := h _ _ (by simpa using hc)
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hij (not_lt.2 this.le)
    · by_contra hc
      have := h _ _ (by simpa using hc)
      exact lt_irrefl _ this

theorem exists_toL_eq {l : List (Fin K)} (hnd : l.Nodup) (hall : ∀ x, x ∈ l) :
    ∃ σ : Equiv.Perm (Fin K), toL σ = l := by
  have hlen : l.length = K := by
    apply le_antisymm
    · simpa using hnd.length_le_card
    · have : (univ : Finset (Fin K)) ⊆ l.toFinset := fun x _ => List.mem_toFinset.2 (hall x)
      have := Finset.card_le_card this
      simp only [card_univ, Fintype.card_fin] at this
      exact this.trans (List.toFinset_card_le l)
  let g : Fin K → Fin K := fun k => l.get (Fin.cast hlen.symm k)
  have ginj : Function.Injective g := by
    intro a b hab
    have := (List.Nodup.get_inj_iff hnd).1 hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have gsurj : Function.Surjective g := by
    intro x
    obtain ⟨n, hn⟩ := List.mem_iff_get.1 (hall x)
    refine ⟨Fin.cast hlen n, ?_⟩
    show l.get (Fin.cast hlen.symm (Fin.cast hlen n)) = x
    rw [show Fin.cast hlen.symm (Fin.cast hlen n) = n from Fin.ext rfl]
    exact hn
  let e := Equiv.ofBijective g ⟨ginj, gsurj⟩
  refine ⟨e.symm, ?_⟩
  apply List.ext_get
  · simp [toL, hlen]
  · intro n h1 h2
    simp [toL, e, g]
    rfl

theorem VL_univ_eq : VL r univ = (ExtR r).image toL := by
  ext l
  rw [mem_VL, mem_image]
  constructor
  · rintro ⟨hnd, hall, hgood⟩
    obtain ⟨σ, rfl⟩ := exists_toL_eq hnd (fun x => (hall x).2 (mem_univ x))
    exact ⟨σ, (good_toL_iff r σ).1 hgood, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨toL_nodup σ, fun x => ⟨fun _ => mem_univ x, fun _ => mem_toL σ x⟩,
      (good_toL_iff r σ).2 hσ⟩

theorem card_ExtR : (ExtR r).card = (VL r univ).card := by
  rw [VL_univ_eq, card_image_of_injective _ toL_injective]

end NoisyTournament.LB.G17

end
