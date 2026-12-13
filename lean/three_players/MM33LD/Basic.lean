import Mathlib

/-!
# K = 3 ranking: coordinates

States are `V3` vectors `w = (w₁, w₂, w₃)`: `wₖ = S` of the reference order `oₖ`
(`o₁ = ABC`, `o₂ = ACB`, `o₃ = BAC`), where `S` of an order is the sum over its pairs
`(i above j)` of the net wins `d_ij`; the reversed orders have `S = -wₖ`.
A game moves every `wₖ` by `±1`; a "split" is a sign vector `m ∈ {±1}³` and its two outcomes
are `w + m` and `w - m`.
-/

namespace MM33K3

@[ext] structure V3 where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace V3

instance : Add V3 := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c⟩⟩
instance : Sub V3 := ⟨fun u v => ⟨u.a - v.a, u.b - v.b, u.c - v.c⟩⟩
instance : Neg V3 := ⟨fun u => ⟨-u.a, -u.b, -u.c⟩⟩
instance : Zero V3 := ⟨⟨0, 0, 0⟩⟩

@[simp] lemma add_a (u v : V3) : (u + v).a = u.a + v.a := rfl
@[simp] lemma add_b (u v : V3) : (u + v).b = u.b + v.b := rfl
@[simp] lemma add_c (u v : V3) : (u + v).c = u.c + v.c := rfl
@[simp] lemma sub_a (u v : V3) : (u - v).a = u.a - v.a := rfl
@[simp] lemma sub_b (u v : V3) : (u - v).b = u.b - v.b := rfl
@[simp] lemma sub_c (u v : V3) : (u - v).c = u.c - v.c := rfl
@[simp] lemma neg_a (u : V3) : (-u).a = -u.a := rfl
@[simp] lemma neg_b (u : V3) : (-u).b = -u.b := rfl
@[simp] lemma neg_c (u : V3) : (-u).c = -u.c := rfl
@[simp] lemma zero_a : (0 : V3).a = 0 := rfl
@[simp] lemma zero_b : (0 : V3).b = 0 := rfl
@[simp] lemma zero_c : (0 : V3).c = 0 := rfl

end V3

/-- absolute value, written with `max` so that `omega` can use it -/
def iabs (t : ℤ) : ℤ := max t (-t)
def max3 (x y z : ℤ) : ℤ := max (max x y) z
def min3 (x y z : ℤ) : ℤ := min (min x y) z

/-- `S* = max_k |w_k|`: the largest `S` over the six orders. -/
def top (w : V3) : ℤ := max3 (iabs w.a) (iabs w.b) (iabs w.c)

/-- second largest of `|w_k|` -/
def mid (w : V3) : ℤ :=
  max (min (iabs w.a) (iabs w.b)) (min (max (iabs w.a) (iabs w.b)) (iabs w.c))

/-- Margin of the split with sign vector `m` at state `w`: with `v = m ⊙ w`, the two sides of
the split contain the orders with `S`-values `v` and `-v`; the margin is the difference of the
best `S` on the two sides, `|max v - max (-v)| = |max v + min v|`. It is `0` iff two
maximum-likelihood orders lie on different sides, and otherwise it is `S*` minus the best `S`
on the side without the leading order (twice the upset gap between the leading order and the
best order across the game). -/
def margin (w m : V3) : ℤ :=
  iabs (max3 (m.a * w.a) (m.b * w.b) (m.c * w.c) + min3 (m.a * w.a) (m.b * w.b) (m.c * w.c))

/-- all three coordinates have the same parity (true for every vector of net wins) -/
def Par (w : V3) : Prop := w.a % 2 = w.b % 2 ∧ w.b % 2 = w.c % 2

/-- signs -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- splits of the relaxed model: all eight sign vectors -/
abbrev Sg := Bool × Bool × Bool

def Sg.v (m : Sg) : V3 := ⟨sgn m.1, sgn m.2.1, sgn m.2.2⟩

def Sg.neg (m : Sg) : Sg := (!m.1, !m.2.1, !m.2.2)

@[simp] lemma Sg.neg_v (m : Sg) : m.neg.v = -m.v := by
  rcases m with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

lemma par_add_sg {w : V3} (h : Par w) (m : Sg) : Par (w + m.v) := by
  rcases m with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp only [Par, Sg.v, sgn, V3.add_a, V3.add_b, V3.add_c] at h ⊢ <;> simp <;> omega

lemma par_sub_sg {w : V3} (h : Par w) (m : Sg) : Par (w - m.v) := by
  rcases m with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp only [Par, Sg.v, sgn, V3.sub_a, V3.sub_b, V3.sub_c] at h ⊢ <;> simp <;> omega

/-- `m` is a minimum-margin split at `w` (relaxed model: all eight sign vectors) -/
def GoodR (w : V3) (m : Sg) : Prop := ∀ m' : Sg, margin w m.v ≤ margin w m'.v

end MM33K3
