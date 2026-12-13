import MM33LD.Sym

/-!
# K = 3: arithmetic facts about margins on sorted states

All statements here are linear-arithmetic facts about a sorted nonnegative state
`(x, y, z)`, `x ≥ y ≥ z ≥ 0`, with all coordinates of the same parity. Each proof splits
into the 27 regions `x - y ∈ {0, 2, ≥ 4}`, `y - z ∈ {0, 2, ≥ 4}`, `z ∈ {0, 1, ≥ 2}`, in which
every `max`/`min` is decided, and closes the goal with `omega`.
-/

namespace MM33K3

macro "regions3" x:ident y:ident z:ident : tactic => `(tactic| (
  rcases (by omega : $x = $y ∨ $x = $y + 2 ∨ $x ≥ $y + 4) with hr1 | hr1 | hr1 <;>
  rcases (by omega : $y = $z ∨ $y = $z + 2 ∨ $y ≥ $z + 4) with hr2 | hr2 | hr2 <;>
  rcases (by omega : $z = 0 ∨ $z = 1 ∨ $z ≥ 2) with hr3 | hr3 | hr3))

macro "unf" : tactic => `(tactic| (
  simp only [margin, top, mid, Par, Sg.v, sgn, iabs, max3, min3, V3.add_a, V3.add_b, V3.add_c,
    V3.sub_a, V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true, one_mul, neg_mul,
    neg_neg] at *))

macro "dec" : tactic => `(tactic| (
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, true_and,
    and_true, true_or, or_true, implies_true, and_self, le_refl, imp_self, true_implies]))

macro "dec_at" h:ident : tactic => `(tactic| (
  simp (disch := ((try clear $h:ident); omega)) only [max_eq_left, max_eq_right, min_eq_left,
    min_eq_right] at $h:ident))

macro "dec_cl" h:ident : tactic => `(tactic| (
  simp (disch := ((try clear $h:ident); omega)) only [max_eq_left, max_eq_right, min_eq_left,
    min_eq_right, true_and, and_true, true_or, or_true, implies_true, and_self, le_refl, imp_self,
    true_implies]))

/-- unfold, decide every `max`/`min` (first in the hypothesis, then in the goal), `omega` -/
macro "kill" : tactic => `(tactic| (unf <;> (try dec) <;> omega))
macro "kill_at" h:ident : tactic => `(tactic| (unf <;> (try dec_at $h) <;> (try dec_cl $h) <;> omega))

/-- the hypotheses on a sorted state -/
def Srt (x y z : ℤ) : Prop := x ≥ y ∧ y ≥ z ∧ z ≥ 0 ∧ Par ⟨x, y, z⟩

-- the four splits with first sign `+`
def sA : Sg := (true, true, true)
def sB : Sg := (true, true, false)
def sC : Sg := (true, false, true)
def sD : Sg := (true, false, false)

/-- `m` keeps margin `≤ top - mid` (i.e. stays a minimum-margin split) in both children of
`m'` at the state `w` -/
def KeepsMin (w : V3) (m m' : Sg) : Prop :=
  margin (w + m'.v) m.v ≤ top (w + m'.v) - mid (w + m'.v) ∧
  margin (w - m'.v) m.v ≤ top (w - m'.v) - mid (w - m'.v)

set_option maxHeartbeats 2000000

theorem key_AB (x y z : ℤ) (hs : Srt x y z)
    (hm : margin ⟨x, y, z⟩ sA.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sA sB ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD] at hm ⊢
  regions3 x y z <;> kill_at hm
theorem key_AC (x y z : ℤ) (hs : Srt x y z)
    (hm : margin ⟨x, y, z⟩ sA.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sA sC ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD] at hm ⊢
  regions3 x y z <;> kill_at hm
theorem key_AD (x y z : ℤ) (hs : Srt x y z)
    (hm : margin ⟨x, y, z⟩ sA.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sA sD ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD] at hm ⊢
  regions3 x y z <;> kill_at hm
theorem key_BA (x y z : ℤ) (hs : Srt x y z)
    (hm : margin ⟨x, y, z⟩ sB.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sB sA ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD] at hm ⊢
  regions3 x y z <;> kill_at hm
theorem key_BC (x y z : ℤ) (hs : Srt x y z)
    (hm : margin ⟨x, y, z⟩ sB.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sB sC ∨ y = z := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD] at hm ⊢
  regions3 x y z <;> kill_at hm
theorem key_BD (x y z : ℤ) (hs : Srt x y z)
    (hm : margin ⟨x, y, z⟩ sB.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sB sD ∨ (x = y ∧ y = z) ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD] at hm ⊢
  regions3 x y z <;> kill_at hm
theorem key_CA (x y z : ℤ) (hs : Srt x y z)
    (_hm : margin ⟨x, y, z⟩ sC.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sC sA ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD]
  regions3 x y z <;> kill
theorem key_CB (x y z : ℤ) (hs : Srt x y z)
    (_hm : margin ⟨x, y, z⟩ sC.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sC sB ∨ y = z := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD]
  regions3 x y z <;> kill
theorem key_CD (x y z : ℤ) (hs : Srt x y z)
    (_hm : margin ⟨x, y, z⟩ sC.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sC sD ∨ x = y ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD]
  regions3 x y z <;> kill
theorem key_DA (x y z : ℤ) (hs : Srt x y z)
    (_hm : margin ⟨x, y, z⟩ sD.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sD sA ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD]
  regions3 x y z <;> kill
theorem key_DB (x y z : ℤ) (hs : Srt x y z)
    (_hm : margin ⟨x, y, z⟩ sD.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sD sB ∨ (x = y ∧ y = z) ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD]
  regions3 x y z <;> kill
theorem key_DC (x y z : ℤ) (hs : Srt x y z)
    (_hm : margin ⟨x, y, z⟩ sD.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩) :
    KeepsMin ⟨x, y, z⟩ sD sC ∨ x = y ∨ (y = 0 ∧ z = 0) := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [KeepsMin, sA, sB, sC, sD]
  regions3 x y z <;> kill

/-! ### facts for the base case and for the margin lower bound -/

theorem margin_ge_sorted : ∀ x y z, Srt x y z → ∀ m : Sg,
    top ⟨x, y, z⟩ - mid ⟨x, y, z⟩ ≤ margin ⟨x, y, z⟩ m.v := by
  rintro x y z ⟨hs1, hs2, hs3, hp⟩ ⟨_ | _, _ | _, _ | _⟩ <;> simp only [Par] at hp <;> regions3 x y z <;> kill

theorem margin_C_sorted : ∀ x y z, Srt x y z →
    margin ⟨x, y, z⟩ sC.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩ := by
  rintro x y z ⟨hs1, hs2, hs3, hp⟩; simp only [Par] at hp; simp only [sC]; regions3 x y z <;> kill

theorem margin_D_sorted : ∀ x y z, Srt x y z →
    margin ⟨x, y, z⟩ sD.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩ := by
  rintro x y z ⟨hs1, hs2, hs3, hp⟩; simp only [Par] at hp; simp only [sD]; regions3 x y z <;> kill

/-- children's `top` under any split: at most `top + 1`; and if `mid < top`, one child has
`top + 1` and the other `top - 1` -/
theorem top_children_sorted : ∀ x y z, Srt x y z → ∀ m : Sg,
    top (⟨x, y, z⟩ + m.v) ≤ top ⟨x, y, z⟩ + 1 ∧ top (⟨x, y, z⟩ - m.v) ≤ top ⟨x, y, z⟩ + 1 ∧
    (mid ⟨x, y, z⟩ < top ⟨x, y, z⟩ →
      (top (⟨x, y, z⟩ + m.v) = top ⟨x, y, z⟩ + 1 ∧ top (⟨x, y, z⟩ - m.v) = top ⟨x, y, z⟩ - 1) ∨
      (top (⟨x, y, z⟩ + m.v) = top ⟨x, y, z⟩ - 1 ∧ top (⟨x, y, z⟩ - m.v) = top ⟨x, y, z⟩ + 1)) := by
  rintro x y z ⟨hs1, hs2, hs3, hp⟩ ⟨_ | _, _ | _, _ | _⟩ <;> simp only [Par] at hp <;> regions3 x y z <;> kill

/-- a margin-0 split raises `top` in both children -/
theorem top_children_tie_sorted : ∀ x y z, Srt x y z → ∀ m : Sg,
    margin ⟨x, y, z⟩ m.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩ → mid ⟨x, y, z⟩ = top ⟨x, y, z⟩ →
    top (⟨x, y, z⟩ + m.v) = top ⟨x, y, z⟩ + 1 ∧ top (⟨x, y, z⟩ - m.v) = top ⟨x, y, z⟩ + 1 := by
  rintro x y z ⟨hs1, hs2, hs3, hp⟩ ⟨_ | _, _ | _, _ | _⟩ <;> simp only [Par] at hp <;> regions3 x y z <;> kill

/-- at a sorted state some split other than `±m` is also of minimum margin -/
theorem two_good_sorted : ∀ x y z, Srt x y z → ∀ m : Sg,
    ∃ m' : Sg, m' ≠ m ∧ m' ≠ m.neg ∧ margin ⟨x, y, z⟩ m'.v ≤ top ⟨x, y, z⟩ - mid ⟨x, y, z⟩ := by
  rintro x y z hs ⟨_ | _, _ | _, _ | _⟩
  all_goals first
    | exact ⟨sC, by decide, by decide, margin_C_sorted x y z hs⟩
    | exact ⟨sD, by decide, by decide, margin_D_sorted x y z hs⟩

end MM33K3
