import MM33Q3.Sandwich

/-!
# Q3 Part 2: the runner-up path sum and the D-process children

`A n s` sums, over the `2^n` D-paths of length `n` from `s`, the product of the step weights
`p` (mid goes up) / `1 - p` (mid goes down). `E_y = A N 0`.
-/

namespace MM33Q3

open MM33K3

/-- the two D-children -/
def c1 (s : V3) : V3 := cn (s + sD.v)
def c2 (s : V3) : V3 := cn (s - sD.v)

/-- step weight: `p` if `mid` goes up, `1 - p` otherwise -/
noncomputable def wgt (p : ℝ) (s c : V3) : ℝ := if c.b = s.b + 1 then p else 1 - p

/-- runner-up path sum -/
noncomputable def A (p : ℝ) : ℕ → V3 → ℝ
  | 0, _ => 1
  | n + 1, s => wgt p s (c1 s) * A p n (c1 s) + wgt p s (c2 s) * A p n (c2 s)

lemma cn_eq (w : V3) (x y z : ℤ) (h1 : top w = x) (h2 : mid w = y) (h3 : low w = z) :
    cn w = ⟨x, y, z⟩ := by
  simp only [cn, h1, h2, h3]

/-- `mid` moves by exactly one at each D-step -/
lemma mid_step (s : V3) (hs : SrtV s) :
    ((c1 s).b = s.b + 1 ∨ (c1 s).b = s.b - 1) ∧ ((c2 s).b = s.b + 1 ∨ (c2 s).b = s.b - 1) := by
  obtain ⟨x, y, z⟩ := s
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  dsimp only [Par] at hp hs1 hs2 hs3 ⊢
  simp only [c1, c2, cn, mid, iabs, sD, Sg.v, sgn, V3.add_a, V3.add_b, V3.add_c, V3.sub_a,
    V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true]
  regions3 x y z <;>
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right] <;> omega

lemma top_c (s : V3) (hs : SrtV s) : (c1 s).a ≤ s.a + 1 ∧ (c2 s).a ≤ s.a + 1 := by
  obtain ⟨h1, h2, -⟩ := top_children s hs.2.2.2 sD
  rw [top_srtV hs] at h1 h2
  exact ⟨h1, h2⟩

lemma srt_c (s : V3) (hs : SrtV s) : SrtV (c1 s) ∧ SrtV (c2 s) :=
  ⟨srtV_cn _ (par_add_sg hs.2.2.2 sD), srtV_cn _ (par_sub_sg hs.2.2.2 sD)⟩

lemma ψN_child (p : ℝ) (hp : p ≠ 0) (m : ℕ) (s c : V3) (hsm : s.b ≤ m)
    (hc : c.b = s.b + 1 ∨ c.b = s.b - 1) :
    ψN p (m + 1) c.b = wgt p s c * ψN p m s.b := by
  unfold wgt
  rcases hc with h | h
  · rw [if_pos h, h, ψN_up]
  · have hne : ¬ c.b = s.b + 1 := by omega
    rw [if_neg hne, h, ψN_down p hp m s.b hsm]

/-- the leaf sum of `ψ(mid)` factors through the path sum -/
theorem leafsum_eq (p : ℝ) (hp : p ≠ 0) :
    ∀ (n : ℕ) (s : V3) (m : ℕ), SrtV s → s.a ≤ m →
      ((DLeaves n s).map (fun l => ψN p (m + n) l.b)).sum = A p n s * ψN p m s.b := by
  intro n
  induction n with
  | zero => intro s m _ _; simp [DLeaves, A]
  | succ n ih =>
    intro s m hs hsm
    have hb : s.b ≤ m := by have := hs.1; omega
    obtain ⟨hs1, hs2⟩ := srt_c s hs
    obtain ⟨ht1, ht2⟩ := top_c s hs
    obtain ⟨hm1, hm2⟩ := mid_step s hs
    simp only [DLeaves, List.map_append, List.sum_append]
    rw [show m + (n + 1) = (m + 1) + n by ring]
    have i1 := ih (c1 s) (m + 1) hs1 (by push_cast; omega)
    have i2 := ih (c2 s) (m + 1) hs2 (by push_cast; omega)
    change ((DLeaves n (c1 s)).map _).sum + ((DLeaves n (c2 s)).map _).sum = _
    rw [i1, i2]
    simp only [A]
    rw [ψN_child p hp m s (c1 s) hb hm1, ψN_child p hp m s (c2 s) hb hm2]
    ring

theorem Ey_eq_A (p : ℝ) (hp : p ≠ 0) (N : ℕ) : Ey p N = A p N 0 := by
  have h := leafsum_eq p hp N 0 0 srtV_zero (by simp)
  simp only [zero_add] at h
  rw [Ey, h]
  simp [ψN]

/-! ### the reachable states: `mid - low ≤ 2` -/

/-- reachable sorted states -/
def Reach (s : V3) : Prop := SrtV s ∧ s.b - s.c ≤ 2 ∧ 1 ≤ s.a

lemma reach_c (s : V3) (hs : Reach s) : Reach (c1 s) ∧ Reach (c2 s) := by
  obtain ⟨hsr, hd, ha⟩ := hs
  obtain ⟨hs1, hs2⟩ := srt_c s hsr
  refine ⟨⟨hs1, ?_, ?_⟩, ⟨hs2, ?_, ?_⟩⟩ <;>
  · obtain ⟨x, y, z⟩ := s
    obtain ⟨h1, h2, h3, hp⟩ := hsr
    dsimp only [Par] at hp h1 h2 h3 hd ha ⊢
    simp only [c1, c2, cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.add_a, V3.add_b,
      V3.add_c, V3.sub_a, V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true]
    regions3 x y z <;>
    simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right] <;> omega

/-- the children of the root `0` are both `(1,1,1)` -/
lemma c_zero : c1 0 = ⟨1, 1, 1⟩ ∧ c2 0 = ⟨1, 1, 1⟩ := by
  constructor <;> decide

lemma reach_111 : Reach ⟨1, 1, 1⟩ := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ⟨rfl, rfl⟩⟩, by norm_num, by norm_num⟩

theorem A_root (p : ℝ) (N : ℕ) : A p (N + 1) 0 = 2 * p * A p N ⟨1, 1, 1⟩ := by
  simp only [A, c_zero.1, c_zero.2, wgt]
  norm_num
  ring

end MM33Q3
