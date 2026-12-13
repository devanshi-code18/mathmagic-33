import MM33LC.MaskBits

namespace MM33LC.MaskBits
open Margins
variable {d : ℕ}

abbrev one (q : Pair d) : ℕ := 1 <<< index q

local instance : Std.Commutative Nat.lor := ⟨Nat.or_comm⟩
local instance : Std.Associative Nat.lor := ⟨Nat.or_assoc⟩

private theorem code_bit (m : Mask d) (j : ℕ) :
    (code m).testBit j = true ↔ ∃ q ∈ m, index q = j := by
  induction m using Finset.induction_on with
  | empty => simp [code]
  | insert a m ha hm =>
    rw [code, Finset.fold_insert ha]
    change (one a ||| code m).testBit j = true ↔ _
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, hm]
    constructor
    · rintro (he | ⟨q,hq,he⟩)
      · exact ⟨a, Finset.mem_insert_self _ _, he⟩
      · exact ⟨q, Finset.mem_insert_of_mem hq, he⟩
    · rintro ⟨q,hq,he⟩
      rcases Finset.mem_insert.mp hq with rfl | hn
      · exact Or.inl he
      · exact Or.inr ⟨q,hn,he⟩

private theorem equal_bits {x y : ℕ} (h : ∀ j, (x.testBit j = true ↔ y.testBit j = true)) : x = y :=
  Nat.eq_of_testBit_eq (fun j => Bool.eq_iff_iff.mpr (h j))

theorem code_insert (m : Mask d) (q : Pair d) : code (insert q m) = (code m ||| one q) := by
  apply equal_bits
  intro j
  simp only [code_bit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,he⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Or.inr he
    · exact Or.inl ⟨p,hp,he⟩
  · rintro (⟨p,hp,he⟩ | he)
    · exact ⟨p, Finset.mem_insert_of_mem hp, he⟩
    · exact ⟨q, Finset.mem_insert_self _ _, he⟩

theorem code_erase (m : Mask d) (q : Pair d) (h : q ∈ m) : code (m.erase q) = (code m ^^^ one q) := by
  apply equal_bits
  intro j
  by_cases hj : j = index q
  · subst j
    have ht := (testBit_code m q).2 h
    have ht' : ¬q ∈ m.erase q := Finset.notMem_erase _ _
    simp [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, ht, testBit_code, ht']
  · have hn : index q ≠ j := Ne.symm hj
    simp only [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false hn, Bool.xor_false,
      code_bit]
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨p,(Finset.mem_erase.mp hp).2,he⟩
    · rintro ⟨p,hp,he⟩
      have hne : p ≠ q := fun hh => hn (hh ▸ he)
      exact ⟨p,Finset.mem_erase.mpr ⟨hne,hp⟩,he⟩

/-- A computable list containing every possible pair, without any choice operator. -/
def queries (d : ℕ) : List (Pair d) :=
  (List.finRange (d+1)).flatMap fun i => (List.finRange (d+1)).filterMap fun j =>
    if h : i < j then some ⟨(i,j),h⟩ else none

@[simp] theorem mem_queries (q : Pair d) : q ∈ queries d := by
  obtain ⟨⟨a,b⟩,hab⟩ := q
  apply List.mem_flatMap.mpr
  refine ⟨a, by simp, List.mem_filterMap.mpr ?_⟩
  exact ⟨b, by simp, by simp only [dite_eq_left hab]⟩

def collect (f : Pair d → Bool) : List (Pair d) → ℕ
  | [] => 0
  | q::qs => if f q then collect f qs ||| one q else collect f qs

private theorem collect_bit (f : Pair d → Bool) (qs : List (Pair d)) (j : ℕ) :
    (collect f qs).testBit j = true ↔ ∃ p ∈ qs, f p = true ∧ index p = j := by
  induction qs with
  | nil => simp [collect]
  | cons q qs ih =>
    cases hf : f q
    · simp only [collect, hf, Bool.false_eq_true, ite_false, ih, List.mem_cons]
      constructor
      · rintro ⟨p,hp,hf',h⟩
        exact ⟨p,Or.inr hp,hf',h⟩
      · rintro ⟨p,hp,hf',h⟩
        rcases hp with rfl | hp
        · rw [hf] at hf'; cases hf'
        · exact ⟨p,hp,hf',h⟩
    · simp only [collect, hf, ite_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
      constructor
      · rintro (⟨p,hp,hf',h⟩ | h)
        · exact ⟨p,Or.inr hp,hf',h⟩
        · exact ⟨q,Or.inl rfl,hf,h⟩
      · rintro ⟨p,hp,hf',h⟩
        rcases hp with rfl | hp
        · exact Or.inr h
        · exact Or.inl ⟨p,hp,hf',h⟩

def permute (qs : List (Pair d)) (ρ : Order (d+1)) (raw : ℕ) : ℕ :=
  collect (fun q => raw.testBit (index (Query.rebase ρ q))) qs

theorem permute_code (m : Mask d) (ρ : Order (d+1)) :
    permute (queries d) ρ (code m) = code (orient ρ m) := by
  apply equal_bits
  intro j
  simp only [permute, collect_bit, mem_queries, true_and, testBit_code]
  rw [code_bit]
  simp only [mem_orient]

end MM33LC.MaskBits
