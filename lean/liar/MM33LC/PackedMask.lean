import MM33LC.MaskBits
import Std.Data.HashMap.Lemmas

/-! Streaming certificate format: 21 printable base-64 digits per row. The index is
only an accelerator. Every value returned by the lookup is range-checked against a
row in the input and matched against its decoded mask. -/
namespace MM33LC.PackedMask

open Margins MaskStrategy MaskCert
variable {d : ℕ}

def num (a : ByteArray) (start width : ℕ) : ℕ := Id.run do
  let mut n := 0
  for j in [0:width] do
    n := n + ((a[start+j]!.toNat - 48) <<< (6*j))
  return n

def size (a : ByteArray) : ℕ := a.size / 21

def raw (a : ByteArray) (i : ℕ) : ℕ := num a (21*i) 11

def storedValue (a : ByteArray) (i : ℕ) : ℤ := (num a (21*i+11) 1 : ℤ) - 32

def rawMask (d : ℕ) (a : ByteArray) (i : ℕ) : Mask d := maskOf d (raw a i)

def maskKey (m : Mask d) : ℕ := MaskBits.code m

private def makeIndex (a : ByteArray) : Std.HashMap ℕ ℕ := Id.run do
  let mut m := Std.HashMap.emptyWithCapacity (size a)
  for i in [0:size a] do
    m := m.insert (raw a i) i
  return m

private def label (a : ByteArray) (index : Std.HashMap ℕ ℕ) (m : Mask d) : Option ℤ := do
  let i ← index[maskKey m]?
  if i < size a && raw a i == maskKey m then some (storedValue a i) else none

private theorem label_witness (a : ByteArray) (idx : Std.HashMap ℕ ℕ) (m : Mask d) (g : ℤ)
    (h : label a idx m = some g) : ∃ i, i < size a ∧ rawMask d a i = m ∧ storedValue a i = g := by
  unfold label at h
  cases hi : idx[maskKey m]? with
  | none => simp [hi] at h
  | some i =>
    simp only [hi] at h
    change (if i < size a && raw a i == maskKey m then some (storedValue a i) else none) = some g at h
    split at h
    · rename_i hh
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
      refine ⟨i, hh.1, ?_, Option.some.inj h⟩
      rw [rawMask, hh.2, maskKey, MaskBits.decode_code]
    · simp at h

-- A total decoder for the nibble arrays. The inverse checks below validate the permutation.
private def posCode (k n : ℕ) (i : Fin k) : Fin k :=
  ⟨((n >>> (3*i.val)) % 8) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def perm (k f g : ℕ) : Option (Order k) :=
  if h : (∀ i, posCode k g (posCode k f i) = i) ∧ (∀ i, posCode k f (posCode k g i) = i) then
    some (permOf (posCode k f) (posCode k g) h.1 h.2)
  else none

private def action (d : ℕ) (a : ByteArray) (i : ℕ) : Option (Action d) := do
  let tag := num a (21*i+12) 1
  let f := num a (21*i+13) 4
  let g := num a (21*i+17) 4
  if tag = 0 then return .positive (← perm d f g)
  else
    let x := (tag-1)/(d+1)
    let y := (tag-1)%(d+1)
    if h : x < y ∧ y < d+1 then
      return .zero ⟨(⟨x,h.1.trans h.2⟩,⟨y,h.2⟩),h.1⟩ (← perm (d+1) f g)
    else none

private def fromLabel (f : Mask d → Option ℤ) : Lookup d := fun m =>
  (f m).map fun g => ⟨g,.positive (Equiv.refl _)⟩

private theorem valueAt_fromLabel (f : Mask d → Option ℤ) : valueAt (fromLabel f) = f := by
  funext m
  cases h : f m <;> simp [valueAt, fromLabel, h]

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

private def rowValid (d : ℕ) (a : ByteArray) (idx : Std.HashMap ℕ ℕ) (L : ℤ) (i : ℕ) : Bool :=
  match action d a i with
  | none => false
  | some ac => checkRow (fromLabel (label a idx)) L (rawMask d a i) ⟨storedValue a i, ac⟩

/-- Stream all rows and validate both successors of every zero rule and every positive exit. -/
def check (d : ℕ) (a : ByteArray) (L : ℤ) : Bool :=
  let idx := makeIndex a
  decide (a.size % 21 = 0) && credit (fromLabel (label (d := d) a idx)) ∅ 0 &&
    allIndices (rowValid d a idx L) (size a)

private theorem rules_ok {a : ByteArray} {L : ℤ} (h : check d a L = true) : Nonempty (Rules d L) := by
  let idx := makeIndex a
  let f : Mask d → Option ℤ := label a idx
  have hr : (decide (a.size % 21 = 0) = true ∧ credit (fromLabel f) ∅ 0 = true) ∧
      allIndices (rowValid d a idx L) (size a) = true := by
    simpa only [check, Bool.and_eq_true] using h
  have hinit := MaskCert.credit_sound hr.1.2
  rw [valueAt_fromLabel] at hinit
  have hc (m : Mask d) (g : ℤ) (hg : f m = some g) :
      (IsPositive m → g ≤ L ∧ ∃ rank, Exit f m g rank) ∧
      (¬IsPositive m → g < L ∧ ∃ q ρ, ZeroMove f m g q ρ) := by
    obtain ⟨i, hi, hm, hv⟩ := label_witness a idx m g hg
    have hh := allIndices_get hr.2 hi
    cases hac : action d a i with
    | none => simp [rowValid, hac] at hh
    | some ac =>
      have hok : checkRow (fromLabel f) L m ⟨g, ac⟩ = true := by
        simpa only [rowValid, hac, hm, hv] using hh
      simpa only [valueAt_fromLabel, Row.value] using checkRow_contract hok
  exact ⟨⟨f,hinit,fun m g hg hp => (hc m g hg).1 hp, fun m g hg hz => (hc m g hg).2 hz⟩⟩

/-- The indexed packed representation is sound on every input. -/
theorem sound (hd : 0 < d) {a : ByteArray} {s : ℕ} (h : check d a s = true) (e : ℕ) :
    N (d+1) e ≤ (d+1)*e+s := by
  obtain ⟨r⟩ := rules_ok h
  exact MaskStrategy.upper hd s r e

end MM33LC.PackedMask
