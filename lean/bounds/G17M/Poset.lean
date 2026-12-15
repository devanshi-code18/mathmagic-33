module

public import G17M.Lists
public import G17MCore.Checker

/-! Module copy (namespace `...G17`) of `MM33LB/GCert/Poset.lean` for the sharded g(17) certificate. -/

/-!
# Posets as arrays of bitmasks; closure, relabelling and the counting DP, with proofs

A poset on `K` elements is an `Array Nat` of rows; bit `j` of row `i` means `i` precedes `j`.
`extA K up` is the set of orders consistent with all listed relations. Everything the checker
computes is proved to act on `extA` as intended:
* `extA_closureAdd`: adding `a < b` and running Warshall's closure gives
  `{σ ∈ extA up | σ a < σ b}`;
* `extA_relabel_*`: an explicit relabelling of the rows transports `extA` by the permutation;
* `count_eq_card`: the subset DP returns `(extA K up).card`.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset

/-- The relation as a function on `Fin K`. -/
def relF (K : ℕ) (up : Array Nat) : Fin K → Fin K → Bool := fun i j => relA up i j

/-- Orders consistent with the poset. -/
def extA (K : ℕ) (up : Array Nat) : Finset (Equiv.Perm (Fin K)) := ExtR (relF K up)

theorem mem_extA {K : ℕ} {up : Array Nat} {σ : Equiv.Perm (Fin K)} :
    σ ∈ extA K up ↔ ∀ i j : Fin K, relA up i j = true → σ i < σ j := by
  unfold extA ExtR
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, relF]

/-! ### Row updates -/

theorem size_orRow (up : Array Nat) (i v : ℕ) : (orRow up i v).size = up.size := by
  simp [orRow]

theorem row_orRow (up : Array Nat) (i v j : ℕ) (hi : i < up.size) :
    row (orRow up i v) j = if i = j then row up i ||| v else row up j := by
  unfold row orRow
  by_cases hj : j < up.size
  · have hj' : j < (up.modify i (· ||| v)).size := by simpa using hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some,
      Array.getElem_modify]
    split_ifs with h1
    · subst h1; simp [Array.getElem?_eq_getElem hi]
    · simp [Array.getElem?_eq_getElem hj]
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [if_neg hij]
    simp only [Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_none (by simpa using hj), Array.getElem?_eq_none (by omega)]

theorem relA_orRow (up : Array Nat) (i v x y : ℕ) (hi : i < up.size) :
    relA (orRow up i v) x y = (relA up x y || (decide (x = i) && v.testBit y)) := by
  unfold relA
  rw [row_orRow up i v x hi]
  by_cases h : i = x
  · subst h; simp [Nat.testBit_or]
  · simp [h, Ne.symm h]

/-! ### Closure -/

theorem size_step (up : Array Nat) (i k : ℕ) : (step up i k).size = up.size := by
  unfold step; split_ifs <;> simp [size_orRow]

theorem extA_step {K : ℕ} (up : Array Nat) (i k : ℕ) (hi : i < K) (hk : k < K)
    (hs : up.size = K) : extA K (step up i k) = extA K up := by
  unfold step
  split_ifs with hik
  · ext σ
    simp only [mem_extA]
    constructor
    · intro h x y hxy
      apply h
      rw [relA_orRow _ _ _ _ _ (by omega), hxy, Bool.true_or]
    · intro h x y hxy
      rw [relA_orRow _ _ _ _ _ (by omega)] at hxy
      rcases Bool.or_eq_true_iff.1 hxy with h1 | h1
      · exact h x y h1
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        obtain ⟨hx, hky⟩ := h1
        have e1 : σ x < σ ⟨k, hk⟩ := h x ⟨k, hk⟩ (by rw [hx]; exact hik)
        have e2 : σ ⟨k, hk⟩ < σ y := h ⟨k, hk⟩ y hky
        exact e1.trans e2
  · rfl

theorem foldl_step_spec {K : ℕ} (k : ℕ) (hk : k < K) :
    ∀ (L : List ℕ) (up : Array Nat), (∀ i ∈ L, i < K) → up.size = K →
      (L.foldl (fun acc i => step acc i k) up).size = K ∧
      extA K (L.foldl (fun acc i => step acc i k) up) = extA K up
  | [], up, _, hs => ⟨hs, rfl⟩
  | i :: L, up, hL, hs => by
      simp only [List.foldl_cons]
      have hi : i < K := hL i List.mem_cons_self
      have h1 : (step up i k).size = K := by rw [size_step]; exact hs
      obtain ⟨a, b⟩ := foldl_step_spec k hk L (step up i k)
        (fun j hj => hL j (List.mem_cons_of_mem _ hj)) h1
      exact ⟨a, b.trans (extA_step up i k hi hk hs)⟩

theorem stepAll_spec {K : ℕ} (up : Array Nat) (k : ℕ) (hk : k < K) (hs : up.size = K) :
    (stepAll K up k).size = K ∧ extA K (stepAll K up k) = extA K up :=
  foldl_step_spec k hk (List.range K) up (fun i hi => List.mem_range.1 hi) hs

theorem foldl_stepAll_spec {K : ℕ} :
    ∀ (L : List ℕ) (up : Array Nat), (∀ k ∈ L, k < K) → up.size = K →
      (L.foldl (fun acc k => stepAll K acc k) up).size = K ∧
      extA K (L.foldl (fun acc k => stepAll K acc k) up) = extA K up
  | [], up, _, hs => ⟨hs, rfl⟩
  | k :: L, up, hL, hs => by
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := stepAll_spec up k (hL k List.mem_cons_self) hs
      obtain ⟨a, b⟩ := foldl_stepAll_spec L (stepAll K up k)
        (fun j hj => hL j (List.mem_cons_of_mem _ hj)) h1
      exact ⟨a, b.trans h2⟩

theorem warshall_spec {K : ℕ} (up : Array Nat) (hs : up.size = K) :
    (warshall K up).size = K ∧ extA K (warshall K up) = extA K up :=
  foldl_stepAll_spec (List.range K) up (fun k hk => List.mem_range.1 hk) hs

theorem extA_addEdge {K : ℕ} (up : Array Nat) (a b : Fin K) (hs : up.size = K) :
    extA K (addEdge up a b) = (extA K up).filter (fun σ => σ a < σ b) := by
  ext σ
  simp only [mem_filter, mem_extA, addEdge]
  have ha : (a : ℕ) < up.size := by omega
  constructor
  · intro h
    refine ⟨fun x y hxy => h x y (by rw [relA_orRow _ _ _ _ _ ha, hxy, Bool.true_or]), ?_⟩
    apply h
    rw [relA_orRow _ _ _ _ _ ha]
    simp [Nat.testBit_two_pow_self]
  · rintro ⟨h, hab⟩ x y hxy
    rw [relA_orRow _ _ _ _ _ ha] at hxy
    rcases Bool.or_eq_true_iff.1 hxy with h1 | h1
    · exact h x y h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_two_pow] at h1
      obtain ⟨hx, hy⟩ := h1
      have hx' : x = a := Fin.ext hx
      have hy' : y = b := Fin.ext hy.symm
      rw [hx', hy']; exact hab

theorem size_addEdge (up : Array Nat) (a b : ℕ) : (addEdge up a b).size = up.size :=
  size_orRow _ _ _

theorem closureAdd_spec {K : ℕ} (up : Array Nat) (a b : Fin K) (hs : up.size = K) :
    (closureAdd K up a b).size = K ∧
      extA K (closureAdd K up a b) = (extA K up).filter (fun σ => σ a < σ b) := by
  have h1 : (addEdge up a b).size = K := by rw [size_addEdge]; exact hs
  obtain ⟨h2, h3⟩ := warshall_spec (addEdge up a b) h1
  exact ⟨h2, h3.trans (extA_addEdge up a b hs)⟩

/-! ### Bit-collecting folds -/

theorem testBit_foldl_or (P : ℕ → Bool) (f : ℕ → ℕ) (t : ℕ) :
    ∀ (L : List ℕ) (acc : ℕ),
      (L.foldl (fun acc j => if P j then acc ||| 2 ^ f j else acc) acc).testBit t = true ↔
        acc.testBit t = true ∨ ∃ j ∈ L, P j = true ∧ f j = t
  | [], acc => by simp
  | j :: L, acc => by
      simp only [List.foldl_cons]
      rw [testBit_foldl_or P f t L]
      by_cases hj : P j = true
      · simp only [hj, if_true, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
          decide_eq_true_eq, List.mem_cons, exists_eq_or_imp, true_and]
        tauto
      · simp only [hj, Bool.false_eq_true, if_false, List.mem_cons, exists_eq_or_imp, false_and,
          false_or]

/-! ### Relabelling -/

theorem testBit_mapMask (K m : ℕ) (perm : Array Nat) (t : ℕ) :
    (mapMask K m perm).testBit t = true ↔ ∃ j < K, m.testBit j = true ∧ perm.getD j 0 = t := by
  unfold mapMask
  rw [testBit_foldl_or (fun j => m.testBit j) (fun j => perm.getD j 0) t (List.range K) 0]
  simp [List.mem_range]

theorem permOK_lt {K : ℕ} {perm : Array Nat} (h : permOK K perm = true) (i : Fin K) :
    perm.getD i 0 < K := by
  simp only [permOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.1 i i.2

theorem permOK_inj {K : ℕ} {perm : Array Nat} (h : permOK K perm = true) {i j : ℕ} (hi : i < K)
    (hj : j < K) (e : perm.getD i 0 = perm.getD j 0) : i = j := by
  simp only [permOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h.2 i hi j hj with h1 | h1
  · exact h1
  · exact absurd e h1

/-- The permutation of `Fin K` described by a valid `perm`. -/
noncomputable def permOf (K : ℕ) (perm : Array Nat) (h : permOK K perm = true) : Equiv.Perm (Fin K) :=
  Equiv.ofBijective (fun i : Fin K => (⟨perm.getD i 0, permOK_lt h i⟩ : Fin K))
    (Finite.injective_iff_bijective.1 fun a b hab =>
      Fin.ext (permOK_inj h a.2 b.2 (congrArg Fin.val hab)))

theorem permOf_apply {K : ℕ} {perm : Array Nat} (h : permOK K perm = true) (i : Fin K) :
    ((permOf K perm h i : Fin K) : ℕ) = perm.getD i 0 := rfl

theorem relF_relabel {K : ℕ} {child perm target : Array Nat} (hp : permOK K perm = true)
    (hr : relabelOK K child perm target = true) (i j : Fin K) :
    relF K child i j = relF K target (permOf K perm hp i) (permOf K perm hp j) := by
  simp only [relabelOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hr
  have hi := hr i i.2
  simp only [relF, relA, permOf_apply]
  rw [← hi]
  apply Bool.eq_iff_iff.2
  rw [testBit_mapMask]
  constructor
  · intro h; exact ⟨j, j.2, h, rfl⟩
  · rintro ⟨j', hj', h1, h2⟩
    have : j' = j := permOK_inj hp hj' j.2 h2
    rw [← this]; exact h1

/-- `extA` of the target is the child's `extA` transported by the relabelling. -/
theorem extA_target_eq {K : ℕ} {child perm target : Array Nat} (hp : permOK K perm = true)
    (hr : relabelOK K child perm target = true) :
    extA K target = univ.filter fun τ => τ * permOf K perm hp ∈ extA K child := by
  ext τ
  simp only [mem_filter, mem_univ, true_and, mem_extA, Equiv.Perm.coe_mul, Function.comp_apply]
  constructor
  · intro h i j hij
    rw [show relA child i j = relF K child i j from rfl, relF_relabel hp hr] at hij
    exact h _ _ hij
  · intro h x y hxy
    have := h ((permOf K perm hp).symm x) ((permOf K perm hp).symm y) (by
      rw [show relA child ((permOf K perm hp).symm x) ((permOf K perm hp).symm y) =
          relF K child ((permOf K perm hp).symm x) ((permOf K perm hp).symm y) from rfl,
        relF_relabel hp hr, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hxy)
    simpa using this

theorem extA_child_eq {K : ℕ} {child perm target : Array Nat} (hp : permOK K perm = true)
    (hr : relabelOK K child perm target = true) :
    extA K child = univ.filter fun σ => σ * (permOf K perm hp)⁻¹ ∈ extA K target := by
  rw [extA_target_eq hp hr]
  ext σ
  simp

theorem canReach_child_of_target {K : ℕ} {child perm target : Array Nat}
    (hp : permOK K perm = true) (hr : relabelOK K child perm target = true) {n : ℕ}
    (h : canReach (extA K target) n) : canReach (extA K child) n := by
  rw [extA_child_eq hp hr]; exact canReach_relabel _ h

theorem canReach_target_of_child {K : ℕ} {child perm target : Array Nat}
    (hp : permOK K perm = true) (hr : relabelOK K child perm target = true) {n : ℕ}
    (h : canReach (extA K child) n) : canReach (extA K target) n := by
  rw [extA_target_eq hp hr]; exact canReach_relabel _ h

end NoisyTournament.LB.G17

end
