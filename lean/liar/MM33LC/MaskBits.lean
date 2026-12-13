import MM33LC.MaskCert

/-! Bit-packing lemma for large-mask indexed lookup. -/
namespace MM33LC.MaskBits

open Margins MaskCert
variable {d : ℕ}

def index (q : Pair d) : ℕ := q.val.1.val * (d+1) + q.val.2.val

private theorem index_div (q : Pair d) : index q / (d+1) = q.val.1.val := by
  unfold index
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt q.val.2.isLt,
    Nat.zero_add]

theorem index_injective : Function.Injective (@index d) := by
  intro q r h
  have hl : q.val.1.val = r.val.1.val := by rw [← index_div q, ← index_div r, h]
  have hh : q.val.2.val = r.val.2.val := by simpa only [index, hl, Nat.add_left_cancel_iff] using h
  exact Subtype.ext (Prod.ext (Fin.ext hl) (Fin.ext hh))

local instance : Std.Commutative Nat.lor := ⟨Nat.or_comm⟩
local instance : Std.Associative Nat.lor := ⟨Nat.or_assoc⟩

/-- Only genuine comparison bits are ever set. -/
def code (m : Mask d) : ℕ := Finset.fold Nat.lor 0 (fun q => 1 <<< index q) m

theorem testBit_code (m : Mask d) (q : Pair d) : (code m).testBit (index q) = true ↔ q ∈ m := by
  induction m using Finset.induction_on with
  | empty => simp [code]
  | insert a s ha hs =>
    rw [code, Finset.fold_insert ha]
    change ((1 <<< index a) ||| code s).testBit (index q) = true ↔ q ∈ insert a s
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, index_injective.eq_iff, hs, Finset.mem_insert]
    rw [eq_comm (a := a) (b := q)]

/-- Correctness of round-trip packing, so no large decode is needed to check a lookup hit. -/
theorem decode_code (m : Mask d) : maskOf d (code m) = m := by
  ext q
  simp only [maskOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact testBit_code m q

end MM33LC.MaskBits
