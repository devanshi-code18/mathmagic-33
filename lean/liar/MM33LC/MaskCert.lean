import MM33LC.MaskStrategy

/-! Executable checker for the compact local form of T3's mask certificate. -/
namespace MM33LC.MaskCert

open Margins MaskStrategy
variable {d : ℕ}

inductive Action (d : ℕ) where
  | positive (rank : Positive.Priority d)
  | zero (q : Pair d) (reorder : Order (d+1))

structure Row (d : ℕ) where
  value : ℤ
  action : Action d

abbrev Rows (d : ℕ) := List (Mask d × Row d)
abbrev Lookup (d : ℕ) := Mask d → Option (Row d)

def valueAt (lookup : Lookup d) (m : Mask d) : Option ℤ := (lookup m).map Row.value

def credit (lookup : Lookup d) (m : Mask d) (n : ℤ) : Bool :=
  match lookup m with
  | none => false
  | some row => decide (n ≤ row.value)

theorem credit_sound {lookup : Lookup d} {m : Mask d} {n : ℤ}
    (h : credit lookup m n = true) : HasCredit (valueAt lookup) m n := by
  cases hc : lookup m with
  | none => simp [credit, hc] at h
  | some r =>
    exact ⟨r.value, by simp [valueAt, hc], of_decide_eq_true (by simpa only [credit, hc] using h)⟩

def checkPos (lookup : Lookup d) (m : Mask d) (g : ℤ) (rank : Positive.Priority d) : Bool :=
  (List.finRange d).all fun i => credit lookup (m.erase (normAdj i)) (g + (rank i).val - d)

def checkZero (lookup : Lookup d) (m : Mask d) (g : ℤ) (q : Pair d) (ρ : Order (d+1)) : Bool :=
  decide (q ∉ m ∧ (∀ p : Pair d, p ∈ m → ρ.symm p.val.1 < ρ.symm p.val.2) ∧
    ρ.symm q.val.2 < ρ.symm q.val.1) &&
  credit lookup (insert q m) (g+1) && credit lookup (orient ρ (insert q m)) (g+1)

def checkRow (lookup : Lookup d) (limit : ℤ) (m : Mask d) (r : Row d) : Bool :=
  match r.action with
  | .positive rank => decide (IsPositive m ∧ r.value ≤ limit) && checkPos lookup m r.value rank
  | .zero q ρ => decide (¬IsPositive m ∧ r.value < limit) && checkZero lookup m r.value q ρ

/-- Check the start row and every row that the supplied lookup could return. -/
def checkWith (xs : Rows d) (lookup : Lookup d) (limit : ℤ) : Bool :=
  credit lookup ∅ 0 && xs.all (fun (m,r) => checkRow lookup limit m r)

theorem checkRow_contract {lookup : Lookup d} {L : ℤ} {m : Mask d} {r : Row d}
    (h : checkRow lookup L m r = true) :
    (IsPositive m → r.value ≤ L ∧ ∃ rank, Exit (valueAt lookup) m r.value rank) ∧
    (¬IsPositive m → r.value < L ∧ ∃ q ρ, ZeroMove (valueAt lookup) m r.value q ρ) := by
  obtain ⟨g,a⟩ := r
  cases a with
  | positive rank =>
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
    constructor
    · intro _
      refine ⟨h.1.2, rank, ?_⟩
      intro i
      apply credit_sound
      exact List.all_eq_true.mp h.2 _ (by simp)
    · intro hn
      exact (hn h.1.1).elim
  | zero q ρ =>
    simp only [checkRow, checkZero, Bool.and_eq_true, decide_eq_true_eq] at h
    constructor
    · intro hp
      exact (h.1.1 hp).elim
    · intro _
      exact ⟨h.1.2, q, ρ, h.2.1.1.1, h.2.1.1.2.1, h.2.1.1.2.2,
        credit_sound h.2.1.2, credit_sound h.2.2⟩

/-- Generic checker soundness, independent of the finite table's lookup representation. -/
def rulesOf {xs : Rows d} {lookup : Lookup d} {L : ℤ}
    (lookup_mem : ∀ m r, lookup m = some r → (m,r) ∈ xs)
    (h : checkWith xs lookup L = true) : Rules d L := by
  have hc : credit lookup ∅ 0 = true ∧
      xs.all (fun (m,r) => checkRow lookup L m r) = true := by
    simpa only [checkWith, Bool.and_eq_true] using h
  have get (m : Mask d) (g : ℤ) (hv : valueAt lookup m = some g) :
      (IsPositive m → g ≤ L ∧ ∃ rank, Exit (valueAt lookup) m g rank) ∧
      (¬IsPositive m → g < L ∧ ∃ q ρ, ZeroMove (valueAt lookup) m g q ρ) := by
    cases hr : lookup m with
    | none => simp [valueAt, hr] at hv
    | some r =>
      have hg : r.value = g := by simpa [valueAt, hr] using hv
      rw [← hg]
      exact checkRow_contract (List.all_eq_true.mp hc.2 (m,r) (lookup_mem _ _ hr))
  exact ⟨valueAt lookup, credit_sound hc.1,
    fun m g h hm => (get m g h).1 hm, fun m g h hm => (get m g h).2 hm⟩

/-- Simple finite lookup; larger certificates can use a verified indexed lookup. -/
def lookupList (xs : Rows d) (m : Mask d) : Option (Row d) :=
  (xs.find? fun x => decide (x.1 = m)).map Prod.snd

theorem lookupList_mem (xs : Rows d) (m : Mask d) (r : Row d) (h : lookupList xs m = some r) :
    (m,r) ∈ xs := by
  induction xs with
  | nil => simp [lookupList] at h
  | cons x xs ih =>
    obtain ⟨key, val⟩ := x
    by_cases he : key = m
    · subst key
      have hv : val = r := by simpa [lookupList] using h
      simp [hv]
    · have hh : lookupList xs m = some r := by simpa [lookupList, List.find?, he] using h
      exact List.mem_cons_of_mem _ (ih hh)

def check (xs : Rows d) (L : ℤ) : Bool := checkWith xs (lookupList xs) L

/-- Successful checks of the table imply the all-budget noisy sorting upper bound. -/
theorem sound (hd : 0 < d) {xs : Rows d} {s : ℕ} (h : check xs s = true) (e : ℕ) :
    N (d+1) e ≤ (d+1)*e+s := by
  exact MaskStrategy.upper hd s (rulesOf (lookupList_mem xs) h) e

/-- For generated certificates, encode a pair by `lo*K+hi` and use the corresponding bit. -/
def maskOf (d : ℕ) (bits : ℕ) : Mask d := Finset.univ.filter (fun q => bits.testBit (q.val.1.val * (d+1) + q.val.2.val))

/-- Construct a checked permutation from its maps in both directions. -/
def permOf {k : ℕ} (f g : Fin k → Fin k) (l : Function.LeftInverse g f)
    (r : Function.RightInverse g f) : Order k := ⟨f, g, l, r⟩

end MM33LC.MaskCert
