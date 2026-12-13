import MM33LC.FastBits
import MM33LC.PackedMask

/-! Bitwise certificate checker for the large table. Its map is only an index:
proofs use the raw row bounds and equality check, never an assumption on hash behavior. -/
namespace MM33LC.FastPacked
open Margins MaskStrategy MaskBits
open PackedMask (num size raw storedValue)
variable {d : ℕ}

abbrev Label := ℕ → Option ℤ

def credit (f : Label) (m : ℕ) (n : ℤ) : Bool :=
  (f m).elim false fun g => decide (n ≤ g)

private theorem credit_ok (f : Label) (m : Mask d) (n : ℤ)
    (h : credit f (code m) n = true) : HasCredit (fun u => f (code u)) m n := by
  cases hg : f (code m) with
  | none => simp [credit, hg] at h
  | some g => exact ⟨g,hg,of_decide_eq_true (by simpa only [credit, hg, Option.elim_some] using h)⟩

def isPos (d bits : ℕ) : Bool := (List.finRange d).all fun i => bits.testBit (index (normAdj i))

private theorem isPos_code (m : Mask d) : isPos d (code m) = true ↔ IsPositive m := by
  simp [isPos, List.all_eq_true, testBit_code, IsPositive]

def respects (qs : List (Pair d)) (bits : ℕ) (π : Order (d+1)) : Bool :=
  qs.all fun p => !bits.testBit (index p) || decide (π.symm p.val.1 < π.symm p.val.2)

private theorem respects_code (m : Mask d) (ρ : Order (d+1))
    (h : respects (queries d) (code m) ρ = true) :
    ∀ p : Pair d, p ∈ m → ρ.symm p.val.1 < ρ.symm p.val.2 := by
  intro p hp
  have hx := List.all_eq_true.mp h p (mem_queries p)
  have hb := (testBit_code m p).mpr hp
  simpa only [hb, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hx

def row (qs : List (Pair d)) (f : Label) (limit : ℤ) (bits : ℕ) (g : ℤ) : MaskCert.Action d → Bool
  | .positive r =>
    (isPos d bits && decide (g ≤ limit)) && (List.finRange d).all fun i =>
      credit f (bits ^^^ one (normAdj i)) (g + (r i).val - d)
  | .zero q ρ =>
    (!isPos d bits && decide (g < limit)) &&
    ((!bits.testBit (index q) && respects qs bits ρ) && decide (ρ.symm q.val.2 < ρ.symm q.val.1)) &&
    (credit f (bits ||| one q) (g+1) && credit f (permute qs ρ (bits ||| one q)) (g+1))

private theorem row_ok (f : Label) (L : ℤ) (m : Mask d) (g : ℤ) (a : MaskCert.Action d)
    (h : row (queries d) f L (code m) g a = true) :
    (IsPositive m → g ≤ L ∧ ∃ r, Exit (fun u => f (code u)) m g r) ∧
    (¬IsPositive m → g < L ∧ ∃ q ρ, ZeroMove (fun u => f (code u)) m g q ρ) := by
  cases a with
  | positive r =>
    simp only [row, Bool.and_eq_true, decide_eq_true_eq, isPos_code] at h
    constructor
    · intro hp
      refine ⟨h.1.2, r, ?_⟩
      intro i
      apply credit_ok
      rw [code_erase _ _ (hp i)]
      exact List.all_eq_true.mp h.2 _ (by simp)
    · intro hn
      exact (hn h.1.1).elim
  | zero q ρ =>
    simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
    have hn : ¬IsPositive m := by
      intro hp
      have hpos := (isPos_code m).mpr hp
      simp [hpos] at h
    constructor
    · intro hp
      exact (hn hp).elim
    · intro _
      have hq : q ∉ m := by
        intro hq
        have he := (testBit_code m q).mpr hq
        simp [he] at h
      have hknown := respects_code m ρ h.1.2.1.2
      refine ⟨h.1.1.2, q, ρ, hq, hknown, h.1.2.2, ?_, ?_⟩
      · apply credit_ok
        rw [code_insert]
        exact h.2.1
      · apply credit_ok
        rw [← permute_code, code_insert]
        exact h.2.2

private def posCode (k n : ℕ) (i : Fin k) : Fin k :=
  ⟨((n >>> (3*i.val)) % 8) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def perm (k f g : ℕ) : Option (Order k) :=
  if h : (∀ i, posCode k g (posCode k f i) = i) ∧ (∀ i, posCode k f (posCode k g i) = i) then
    some (MaskCert.permOf (posCode k f) (posCode k g) h.1 h.2)
  else none

private def action (d tag f g : ℕ) : Option (MaskCert.Action d) := do
  if tag = 0 then return .positive (← perm d f g)
  else
    let x := (tag-1)/(d+1)
    let y := (tag-1)%(d+1)
    if h : x < y ∧ y < d+1 then
      return .zero ⟨(⟨x,h.1.trans h.2⟩,⟨y,h.2⟩),h.1⟩ (← perm (d+1) f g)
    else none

-- All three action fields fit in one 54-bit key.
private def auxKey (a : ByteArray) (i : ℕ) : ℕ := num a (21*i+12) 9

private def makeIndices (d : ℕ) (a : ByteArray) : Std.HashMap ℕ ℕ × Std.HashMap ℕ (MaskCert.Action d) := Id.run do
  let mut idx := Std.HashMap.emptyWithCapacity (size a)
  let mut acts := Std.HashMap.emptyWithCapacity 512
  for i in [0:size a] do
    idx := idx.insert (raw a i) i
    let k := auxKey a i
    if !(acts.contains k) then
      let tag := k % 64
      let f := (k >>> 6) % 16777216
      let g := k >>> 30
      if let some ac := action d tag f g then
        acts := acts.insert k ac
  return (idx,acts)

private def label (a : ByteArray) (index : Std.HashMap ℕ ℕ) (m : ℕ) : Option ℤ := do
  let i ← index[m]?
  if i < size a && raw a i == m then some (storedValue a i) else none

private theorem label_witness (a : ByteArray) (idx : Std.HashMap ℕ ℕ) (m : ℕ) (g : ℤ)
    (h : label a idx m = some g) : ∃ i, i < size a ∧ raw a i = m ∧ storedValue a i = g := by
  unfold label at h
  cases hi : idx[m]? with
  | none => simp [hi] at h
  | some i =>
    simp only [hi] at h
    change (if i < size a && raw a i == m then some (storedValue a i) else none) = some g at h
    split at h
    · rename_i hh
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
      exact ⟨i, hh.1, hh.2, Option.some.inj h⟩
    · simp at h

private def allIndices (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => if p n then allIndices p n else false

private theorem allIndices_get {p : ℕ → Bool} {n : ℕ} (h : allIndices p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold allIndices at h
    split at h
    · rename_i hh
      by_cases he : i = n
      · simpa [he] using hh
      · exact ih h (by omega)
    · simp at h

private def rowAt (a : ByteArray) (qs : List (Pair d)) (f : Label)
    (acts : Std.HashMap ℕ (MaskCert.Action d)) (L : ℤ) (i : ℕ) : Bool :=
  match acts[auxKey a i]? with
  | none => false
  | some ac => row qs f L (raw a i) (storedValue a i) ac

/-- Validate each row without reenacting the symbolic tree or decoding its mask. -/
def check (d : ℕ) (a : ByteArray) (L : ℤ) : Bool :=
  let ix := makeIndices d a
  let f := label a ix.1
  (decide (a.size % 21 = 0) && credit f 0 0) &&
    allIndices (rowAt a (queries d) f ix.2 L) (size a)

private theorem rules_ok {a : ByteArray} {L : ℤ} (h : check d a L = true) : Nonempty (Rules d L) := by
  let ix := makeIndices d a
  let f := label a ix.1
  have hr : (decide (a.size % 21 = 0) = true ∧ credit f 0 0 = true) ∧
      allIndices (rowAt a (queries d) f ix.2 L) (size a) = true := by
    simpa only [check, Bool.and_eq_true] using h
  have hinit := credit_ok (d := d) f ∅ 0 (by simpa [MaskBits.code] using hr.1.2)
  have hc (m : Mask d) (g : ℤ) (hg : f (code m) = some g) :
      (IsPositive m → g ≤ L ∧ ∃ r, Exit (fun u => f (code u)) m g r) ∧
      (¬IsPositive m → g < L ∧ ∃ q ρ, ZeroMove (fun u => f (code u)) m g q ρ) := by
    obtain ⟨i, hi, hm, hv⟩ := label_witness a ix.1 (code m) g hg
    have hh := allIndices_get hr.2 hi
    cases ha : ix.2[auxKey a i]? with
    | none => simp [rowAt, ha] at hh
    | some ac =>
      exact row_ok f L m g ac (by simpa only [rowAt, ha, hm, hv] using hh)
  exact ⟨⟨fun u => f (code u), hinit, fun m g hg hp => (hc m g hg).1 hp,
    fun m g hg hz => (hc m g hg).2 hz⟩⟩

/-- The fast bitwise checker implies the same all-budget sorting upper bound. -/
theorem sound (hd : 0 < d) {a : ByteArray} {s : ℕ} (h : check d a s = true) (e : ℕ) :
    N (d+1) e ≤ (d+1)*e+s := by
  obtain ⟨r⟩ := rules_ok h
  exact MaskStrategy.upper hd s r e

end MM33LC.FastPacked
