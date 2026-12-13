import MM33LD.DProcess

/-!
# K = 3: the zero-loss threshold

`c_N(j) = cK N j` (coefficient of `p^(N-j) q^j` in `6·P*_R(3, N)`) satisfies
`c_N(j) ≤ 6·C(N, j)` for all `j`, with equality iff `3j + 3 ≤ N` (for `j ≤ N`).

* Counting: the six signed coordinates of a state are the `S`-values of the six orders; along the
  D-process each performs a `±1` walk, so `Σ_leaves #{orders with S = N - 2j} = 6·C(N, j)`
  (`Dsum_sv6`, `walk0_choose`); `c_N(j)` counts only the leading order.
* "if": the potential `Φ = x + 2y - 4 + 2[y = z] + 2[y = 0]` rises by at most 1 per D-step, so
  every leaf has `3·mid ≤ N + 4` (`mid_bound`), and no non-leading order reaches `S = N - 2j`.
* "only if": an explicit path reaches `mid = N - 2⌊N/3⌋` (`adv`), and `mid` can be lowered by one
  per step, so some leaf has `mid = N - 2j` (`exists_leaf_mid`).
-/

namespace MM33K3

open Finset

/-- indicator -/
def ind (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

/-! ### the potential -/

def Phi (s : V3) : ℤ :=
  s.a + 2 * s.b - 4 + 2 * (if s.b = s.c then 1 else 0) + 2 * (if s.b = 0 then 1 else 0)

set_option maxHeartbeats 2000000 in
theorem Phi_step (x y z : ℤ) (hs : Srt x y z) :
    Phi (cn (⟨x, y, z⟩ + sD.v)) ≤ Phi ⟨x, y, z⟩ + 1 ∧
    Phi (cn (⟨x, y, z⟩ - sD.v)) ≤ Phi ⟨x, y, z⟩ + 1 := by
  obtain ⟨hs1, hs2, hs3, hp⟩ := hs
  simp only [Par] at hp
  simp only [Phi, cn, top, mid, low, sD, Sg.v, sgn, iabs, max3, min3, V3.add_a, V3.add_b,
    V3.add_c, V3.sub_a, V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true]
  regions3 x y z <;>
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right] <;>
  split_ifs <;> omega

theorem Phi_leaves : ∀ (r : ℕ) (s : V3), SrtV s → ∀ l ∈ DLeaves r s, Phi l ≤ Phi s + r := by
  intro r
  induction r with
  | zero => intro s _ l hl; simp [DLeaves] at hl; subst hl; simp
  | succ r ih =>
    intro s hs l hl
    have hp : Par s := hs.2.2.2
    obtain ⟨st1, st2⟩ := Phi_step s.a s.b s.c hs
    simp only [DLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · have := ih _ (srtV_cn _ (par_add_sg hp sD)) l hl; push_cast; linarith
    · have := ih _ (srtV_cn _ (par_sub_sg hp sD)) l hl; push_cast; linarith

/-- every leaf of the `N`-step D-process has `3·mid ≤ N + 4` -/
theorem mid_bound (N : ℕ) : ∀ l ∈ DLeaves N 0, 3 * l.b ≤ N + 4 := by
  intro l hl
  have h1 := Phi_leaves N 0 srtV_zero l hl
  have h2 := (DLeaves_inv N 0 srtV_zero l hl).1
  obtain ⟨a1, a2, a3, -⟩ := h2
  have h0 : Phi 0 = 0 := by simp [Phi]
  rw [h0] at h1
  simp only [Phi] at h1
  split_ifs at h1 <;> omega

/-! ### signed coordinates and walks -/

/-- `f` summed over the six signed coordinates (= the `S`-values of the six orders) -/
def sv6 (w : V3) (f : ℤ → ℕ) : ℕ := f w.a + f w.b + f w.c + f (-w.a) + f (-w.b) + f (-w.c)

lemma sv6_act (g : Gen) (w : V3) (f : ℤ → ℕ) : sv6 (act g w) f = sv6 w f := by
  cases g <;> simp only [sv6, act, neg_neg] <;> ring

lemma sv6_cn (w : V3) (f : ℤ → ℕ) : sv6 (cn w) f = sv6 w f := by
  refine reduce_sorted (fun w => sv6 (cn w) f = sv6 w f) ?_ ?_ w
  · intro g w h; rwa [cn_act, sv6_act] at h
  · intro x y z h1 h2 h3; rw [cn_sorted x y z h1 h2 h3]

/-- `walk f r d`: sum of `f` over the endpoints of the `2^r` walks of `r` steps `±1` from `d` -/
def walk (f : ℤ → ℕ) : ℕ → ℤ → ℕ
  | 0, d => f d
  | r + 1, d => walk f r (d - 1) + walk f r (d + 1)

lemma sv6_step (s : V3) (f : ℤ → ℕ) (r : ℕ) :
    sv6 (s + sD.v) (walk f r) + sv6 (s - sD.v) (walk f r) = sv6 s (walk f (r + 1)) := by
  simp only [sv6, walk, sD, Sg.v, sgn, V3.add_a, V3.add_b, V3.add_c, V3.sub_a, V3.sub_b,
    V3.sub_c, ite_true, ite_false, Bool.false_eq_true]
  ring_nf

/-- along the D-process each signed coordinate performs a `±1` walk -/
theorem Dsum_sv6 (f : ℤ → ℕ) : ∀ (r : ℕ) (s : V3),
    ((DLeaves r s).map (fun l => sv6 l f)).sum = sv6 s (walk f r) := by
  intro r
  induction r with
  | zero => intro s; simp [DLeaves]; rfl
  | succ r ih =>
    intro s
    simp only [DLeaves, List.map_append, List.sum_append, ih, sv6_cn]
    exact sv6_step s f r

lemma walk_shift (v : ℤ) : ∀ (r : ℕ) (d : ℤ),
    walk (fun u => ind (u = v)) r d = walk (fun u => ind (u = 0)) r (d - v) := by
  intro r
  induction r with
  | zero => intro d; simp only [walk, ind]; congr 1; apply propext; omega
  | succ r ih =>
    intro d; simp only [walk, ih]; congr 2 <;> ring

lemma walk0_out : ∀ (r : ℕ) (d : ℤ), ((r : ℤ) < d ∨ d < -(r : ℤ)) →
    walk (fun u => ind (u = 0)) r d = 0 := by
  intro r
  induction r with
  | zero =>
    intro d hd
    have : d ≠ 0 := by omega
    simp [walk, ind, this]
  | succ r ih =>
    intro d hd
    simp only [walk]
    rw [ih _ (by push_cast at hd; omega), ih _ (by push_cast at hd; omega)]

lemma walk0_choose : ∀ (r j : ℕ), walk (fun u => ind (u = 0)) r ((r : ℤ) - 2 * j) = r.choose j := by
  intro r
  induction r with
  | zero => intro j; cases j <;> simp [walk, ind] <;> omega
  | succ r ih =>
    intro j
    simp only [walk]
    cases j with
    | zero =>
      have e1 : ((r + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) - 1 = (r : ℤ) - 2 * (0 : ℕ) := by push_cast; ring
      rw [e1, ih 0, walk0_out r _ (by push_cast; omega)]
      simp
    | succ j =>
      have e1 : ((r + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) - 1 = (r : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have e2 : ((r + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ) + 1 = (r : ℤ) - 2 * (j : ℕ) := by
        push_cast; ring
      rw [e1, e2, ih, ih, Nat.choose_succ_succ]; ring

/-- `Σ_leaves #{orders with S = N - 2j} = 6·C(N, j)` -/
theorem Dsum_exact (N j : ℕ) :
    ((DLeaves N 0).map (fun l => sv6 l (fun u => ind (u = (N : ℤ) - 2 * j)))).sum =
      6 * N.choose j := by
  rw [Dsum_sv6]
  simp only [sv6, V3.zero_a, V3.zero_b, V3.zero_c, neg_zero]
  rw [walk_shift]
  have key : walk (fun u => ind (u = 0)) N (0 - ((N : ℤ) - 2 * j)) = N.choose j := by
    rcases le_or_gt j N with h | h
    · have e : (0 : ℤ) - ((N : ℤ) - 2 * j) = (N : ℤ) - 2 * ((N - j : ℕ) : ℤ) := by
        push_cast [h]; ring
      rw [e, walk0_choose, Nat.choose_symm h]
    · rw [walk0_out N _ (by omega), Nat.choose_eq_zero_of_lt h]
  rw [key]; ring

lemma countP_eq_sum {β : Type*} (L : List β) (P : β → Prop) [DecidablePred P] :
    L.countP (fun l => decide (P l)) = (L.map (fun l => ind (P l))).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.countP_cons, ih, List.map_cons, List.sum_cons, ind]; split_ifs <;> simp_all <;> ring

lemma cK_eq_sum (N j : ℕ) : cK N j = ((DLeaves N 0).map (fun l => ind (l.a = (N : ℤ) - 2 * j))).sum :=
  countP_eq_sum _ (fun l : V3 => l.a = (N : ℤ) - 2 * j)

/-- the non-leading signed coordinates equal to `v` -/
def exv (v : ℤ) (l : V3) : ℕ :=
  ind (l.b = v) + ind (l.c = v) + ind (-l.a = v) + ind (-l.b = v) + ind (-l.c = v)

lemma sv6_split (v : ℤ) (l : V3) : sv6 l (fun u => ind (u = v)) = ind (l.a = v) + exv v l := by
  simp only [sv6, exv]; ring

lemma sum_split (N j : ℕ) :
    6 * N.choose j = cK N j + ((DLeaves N 0).map (fun l => exv ((N : ℤ) - 2 * j) l)).sum := by
  rw [← Dsum_exact, cK_eq_sum, ← List.sum_map_add]
  congr 1; apply List.map_congr_left; intro l _; exact sv6_split _ _

/-- `c_N(j) ≤ 6·C(N, j)` -/
theorem cK_le (N j : ℕ) : cK N j ≤ 6 * N.choose j := by
  rw [sum_split N j]; omega

/-! ### the explicit path that maximizes `mid` -/

/-- the path `adv`: always the leader loses (child `cn (s - D)`) -/
def adv : ℕ → V3
  | 0 => 0
  | N + 1 => cn (adv N - sD.v)

lemma adv_closed : ∀ q : ℕ,
    adv (3 * q + 1) = ⟨q + 1, q + 1, q + 1⟩ ∧ adv (3 * q + 2) = ⟨q + 2, q + 2, q⟩ ∧
    adv (3 * q + 3) = ⟨q + 3, q + 1, q + 1⟩ := by
  intro q
  induction q with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> decide
  | succ q ih =>
    obtain ⟨_, _, h3⟩ := ih
    have e1 : adv (3 * (q + 1) + 1) = ⟨(q + 1 : ℕ) + 1, (q + 1 : ℕ) + 1, (q + 1 : ℕ) + 1⟩ := by
      rw [show 3 * (q + 1) + 1 = (3 * q + 3) + 1 by ring, adv, h3]
      ext <;> simp only [cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.sub_a, V3.sub_b,
        V3.sub_c, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> omega
    have e2 : adv (3 * (q + 1) + 2) = ⟨(q + 1 : ℕ) + 2, (q + 1 : ℕ) + 2, (q + 1 : ℕ)⟩ := by
      rw [show 3 * (q + 1) + 2 = (3 * (q + 1) + 1) + 1 by ring, adv, e1]
      ext <;> simp only [cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.sub_a, V3.sub_b,
        V3.sub_c, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> omega
    have e3 : adv (3 * (q + 1) + 3) = ⟨(q + 1 : ℕ) + 3, (q + 1 : ℕ) + 1, (q + 1 : ℕ) + 1⟩ := by
      rw [show 3 * (q + 1) + 3 = (3 * (q + 1) + 2) + 1 by ring, adv, e2]
      ext <;> simp only [cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.sub_a, V3.sub_b,
        V3.sub_c, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> omega
    exact ⟨e1, e2, e3⟩

lemma adv_mid (N : ℕ) : (adv N).b = (N : ℤ) - 2 * (N / 3 : ℕ) := by
  obtain ⟨q, hq⟩ : ∃ q, N = 3 * q ∨ N = 3 * q + 1 ∨ N = 3 * q + 2 := ⟨N / 3, by omega⟩
  rcases hq with rfl | rfl | rfl
  · rcases q with _ | q
    · rfl
    · rw [show 3 * (q + 1) = 3 * q + 3 by ring, (adv_closed q).2.2]; simp; omega
  · rw [(adv_closed q).1]; simp; omega
  · rw [(adv_closed q).2.1]; simp; omega

lemma mem_DLeaves_succ (r : ℕ) (s l : V3) (hl : l ∈ DLeaves r s) :
    cn (l + sD.v) ∈ DLeaves (r + 1) s ∧ cn (l - sD.v) ∈ DLeaves (r + 1) s := by
  rw [DLeaves_succ']
  exact ⟨List.mem_flatMap.2 ⟨l, hl, by simp⟩, List.mem_flatMap.2 ⟨l, hl, by simp⟩⟩

lemma adv_mem : ∀ N : ℕ, adv N ∈ DLeaves N 0 := by
  intro N
  induction N with
  | zero => simp [adv, DLeaves]
  | succ N ih => exact (mem_DLeaves_succ N 0 _ ih).2

/-- a win for the leader lowers `mid` by one -/
lemma mid_lower (l : V3) (hl : SrtV l) (h1 : l.b ≥ 1) : (cn (l + sD.v)).b = l.b - 1 := by
  obtain ⟨x, y, z⟩ := l
  obtain ⟨hs1, hs2, hs3, hp⟩ := hl
  dsimp only [Par] at hp hs1 hs2 hs3 h1 ⊢
  simp only [cn, mid, iabs, sD, Sg.v, sgn, V3.add_a, V3.add_b, V3.add_c, ite_true, ite_false,
    Bool.false_eq_true]
  regions3 x y z <;>
  simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right] <;> omega

/-- every value `v ≤ N - 2⌊N/3⌋` of the right parity is the `mid` of some leaf -/
theorem exists_leaf_mid : ∀ (N : ℕ) (v : ℤ), 0 ≤ v → v ≤ (N : ℤ) - 2 * (N / 3 : ℕ) →
    (v - N) % 2 = 0 → ∃ l ∈ DLeaves N 0, l.b = v := by
  intro N
  induction N with
  | zero => intro v h0 h1 _; refine ⟨0, by simp [DLeaves], ?_⟩; simp at h1 ⊢; omega
  | succ N ih =>
    intro v h0 h1 h2
    by_cases hv : v = ((N + 1 : ℕ) : ℤ) - 2 * ((N + 1) / 3 : ℕ)
    · exact ⟨adv (N + 1), adv_mem _, by rw [adv_mid, hv]⟩
    · have hle : v + 1 ≤ (N : ℤ) - 2 * (N / 3 : ℕ) := by push_cast at h1 hv ⊢; omega
      obtain ⟨l, hl, hb⟩ := ih (v + 1) (by omega) hle (by push_cast at h2; omega)
      have hs := (DLeaves_inv N 0 srtV_zero l hl).1
      refine ⟨cn (l + sD.v), (mem_DLeaves_succ N 0 l hl).1, ?_⟩
      rw [mid_lower l hs (by omega), hb]; ring

/-! ### the threshold -/

/-- **Zero-loss threshold (K = 3).** For `j ≤ N`: `c_N(j) = 6·C(N, j)` iff `j ≤ (N - 3)/3`,
i.e. iff `3j + 3 ≤ N`. (`6·C(N,j)` is the number of (order, result sequence) pairs with `j` upsets
of that order; equality means every such pair is decoded correctly by the optimal strategy.) -/
theorem k3_zero_loss_iff (N j : ℕ) (hj : j ≤ N) : cK N j = 6 * N.choose j ↔ 3 * j + 3 ≤ N := by
  have hsplit := sum_split N j
  constructor
  · intro heq
    by_contra hlt
    push_neg at hlt
    -- some leaf has positive excess
    have hpos : 0 < ((DLeaves N 0).map (fun l => exv ((N : ℤ) - 2 * j) l)).sum := by
      rcases le_or_gt (2 * j) N with h2 | h2
      · obtain ⟨l, hl, hb⟩ := exists_leaf_mid N ((N : ℤ) - 2 * j) (by omega) (by omega) (by omega)
        have : 1 ≤ exv ((N : ℤ) - 2 * j) l := by unfold exv ind; rw [if_pos hb]; omega
        exact lt_of_lt_of_le this (List.le_sum_of_mem (List.mem_map.2 ⟨l, hl, rfl⟩))
      · -- then `N - 2j < 0 ≤ l.a`: no leaf counts in `c_N(j)`, but `C(N, j) > 0`
        have hc : cK N j = 0 := by
          rw [cK, List.countP_eq_zero]
          intro l hl
          have := (DLeaves_inv N 0 srtV_zero l hl).1.2.2.1
          have := (DLeaves_inv N 0 srtV_zero l hl).1.2.1
          have := (DLeaves_inv N 0 srtV_zero l hl).1.1
          simp only [decide_eq_true_eq]; omega
        have := Nat.choose_pos hj
        omega
    omega
  · intro hle
    have hz : ((DLeaves N 0).map (fun l => exv ((N : ℤ) - 2 * j) l)).sum = 0 := by
      rw [List.sum_eq_zero]
      intro x hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      have hm := mid_bound N l hl
      obtain ⟨a1, a2, a3, -⟩ := (DLeaves_inv N 0 srtV_zero l hl).1
      simp only [exv, ind]
      split_ifs <;> omega
    omega

end MM33K3
