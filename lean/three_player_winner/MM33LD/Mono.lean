import MM33LD.Threshold

/-!
# K = 3: the optimum is strictly increasing in the horizon

`P*_R(3, N + 1) > P*_R(3, N)` for every `N` and every `p ∈ (1/2, 1)`. Extending each leaf of the
D-process by one more step: a leaf with a unique leader keeps its weight (`p + q = 1`), a leaf
whose two leading orders tie gains the factor `2p > 1`, and at every depth some leaf ties
(`(0,0,0)`, then `(1,1,1)` at odd depths and `(2,2,0)` at even depths).
-/

namespace MM33K3

open Finset NoisyTournament

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma mid_srtV {s : V3} (h : SrtV s) : mid s = s.b := by
  obtain ⟨h1, h2, h3, -⟩ := h
  simp only [mid, iabs]; omega

lemma list_sum_lt' {β : Type*} (L : List β) (f g : β → F) (hle : ∀ l ∈ L, f l ≤ g l)
    (hlt : ∃ l ∈ L, f l < g l) : (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => obtain ⟨l, hl, _⟩ := hlt; simp at hl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have hL : ∀ l ∈ L, f l ≤ g l := fun l hl => hle l (List.mem_cons_of_mem a hl)
    by_cases ha : f a < g a
    · exact add_lt_add_of_lt_of_le ha (List.sum_le_sum hL)
    · obtain ⟨l, hl, hfl⟩ := hlt
      rcases List.mem_cons.1 hl with rfl | hl'
      · exact absurd hfl ha
      · exact add_lt_add_of_le_of_lt (hle a (List.mem_cons_self)) (ih hL ⟨l, hl', hfl⟩)

/-- a tie leaf at every depth -/
lemma tie_leaf : ∀ N : ℕ, ∃ l ∈ DLeaves N 0, l.a = l.b := by
  have odd : ∀ m : ℕ, (⟨1, 1, 1⟩ : V3) ∈ DLeaves (2 * m + 1) 0 := by
    intro m
    induction m with
    | zero => simp only [DLeaves]; decide
    | succ m ih =>
      have h1 := (mem_DLeaves_succ _ 0 _ ih).1
      have e1 : cn ((⟨1, 1, 1⟩ : V3) + sD.v) = ⟨2, 0, 0⟩ := by decide
      rw [e1] at h1
      have h2 := (mem_DLeaves_succ _ 0 _ h1).2
      have e2 : cn ((⟨2, 0, 0⟩ : V3) - sD.v) = ⟨1, 1, 1⟩ := by decide
      rw [e2] at h2
      rwa [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring]
  intro N
  obtain ⟨m, rfl | rfl⟩ : ∃ m, N = 2 * m ∨ N = 2 * m + 1 := ⟨N / 2, by omega⟩
  · rcases m with _ | m
    · exact ⟨0, by simp [DLeaves], rfl⟩
    · have h := (mem_DLeaves_succ _ 0 _ (odd m)).2
      have e : cn ((⟨1, 1, 1⟩ : V3) - sD.v) = ⟨2, 2, 0⟩ := by decide
      rw [e] at h
      exact ⟨⟨2, 2, 0⟩, by rwa [show 2 * (m + 1) = 2 * m + 1 + 1 by ring], rfl⟩
  · exact ⟨⟨1, 1, 1⟩, odd m, rfl⟩

/-- one more D-step at a leaf: weight kept, or multiplied by `2p` at a tie -/
lemma leaf_extend (p : F) (hp : 1 / 2 < p) (N : ℕ) (l : V3) (hl : SrtV l) (hN : l.a ≤ N)
    (hpar : (l.a - N) % 2 = 0) :
    ψN p (N + 1) (top (l + sD.v)) + ψN p (N + 1) (top (l - sD.v)) =
      if l.a = l.b then 2 * p * ψN p N l.a else ψN p N l.a := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  have hpar' : Par l := hl.2.2.2
  have ht := top_srtV hl
  have hm := mid_srtV hl
  have e1 : ψN p (N + 1) (l.a + 1) = p * ψN p N l.a := by
    simp only [ψN]
    rw [show ((N + 1 : ℕ) : ℤ) - (l.a + 1) = (N : ℤ) - l.a by push_cast; ring, pow_succ]; ring
  have e2 : ψN p (N + 1) (l.a - 1) = (1 - p) * ψN p N l.a := by
    simp only [ψN]
    have : (((N + 1 : ℕ) : ℤ) - (l.a - 1)) / 2 = ((N : ℤ) - l.a) / 2 + 1 := by push_cast; omega
    have h2 : (((N : ℤ) - l.a) / 2 + 1).toNat = (((N : ℤ) - l.a) / 2).toNat + 1 := by omega
    rw [this, h2, pow_succ, pow_succ]
    field_simp
  obtain ⟨_, _, h3⟩ := top_children l hpar' sD
  split_ifs with htie
  · have hmarg : margin l sD.v ≤ top l - mid l := margin_D_sorted l.a l.b l.c hl
    obtain ⟨c1, c2⟩ := top_children_tie l hpar' sD hmarg (by rw [ht, hm, htie])
    rw [c1, c2, ht, e1]; ring
  · have hlt : mid l < top l := by rw [ht, hm]; have := hl.1; omega
    rcases h3 hlt with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rw [c1, c2, ht, e1, e2]; ring
    · rw [c1, c2, ht, e1, e2]; ring

lemma ψN_pos (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) (T : ℤ) : 0 < ψN p N T := by
  have hp0 : 0 < p := by linarith
  unfold ψN
  exact mul_pos (pow_pos hp0 _) (pow_pos (div_pos (by linarith) hp0) _)

/-- **Strict monotonicity.** For every `p ∈ (1/2, 1)` and every `N`, the optimal K = 3 ranking
success probability with `N + 1` games is strictly larger than with `N` games. -/
theorem optR3_strictMono (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) :
    optR3 p N < optR3 p (N + 1) := by
  rw [optR3_eq_Dsum p hp hp1 N, optR3_eq_Dsum p hp hp1 (N + 1), DLeaves_succ',
    sum_flatMap_pair]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  have hext : ∀ l ∈ DLeaves N 0, ψN p (N + 1) (cn (l + sD.v)).a + ψN p (N + 1) (cn (l - sD.v)).a
      = if l.a = l.b then 2 * p * ψN p N l.a else ψN p N l.a := by
    intro l hl
    obtain ⟨h1, h2, h3⟩ := DLeaves_inv N 0 srtV_zero l hl
    simp only [V3.zero_a, zero_add] at h2 h3
    exact leaf_extend p hp N l h1 h2 (by omega)
  apply list_sum_lt'
  · intro l hl
    rw [hext l hl]
    have := ψN_pos p hp hp1 N l.a
    split_ifs
    · nlinarith
    · exact le_rfl
  · obtain ⟨l, hl, htie⟩ := tie_leaf N
    refine ⟨l, hl, ?_⟩
    rw [hext l hl, if_pos htie]
    have := ψN_pos p hp hp1 N l.a
    nlinarith

/-- the same statement against the shared model: if `v` and `v'` are the optima with `N` and
`N + 1` games, then `v < v'` -/
theorem k3_optimum_strictMono (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) (v v' : F)
    (hv : IsOptimalR p 3 N v) (hv' : IsOptimalR p 3 (N + 1) v') : v < v' := by
  have e1 : v = optR3 p N := by
    obtain ⟨h1, t, ht⟩ := hv
    exact le_antisymm (by rw [← ht]; exact successR_le_optR3 p hp hp1 N t)
      (by obtain ⟨-, t', ht'⟩ := k3_isOptimalR p hp hp1 N; rw [← ht']; exact h1 t')
  have e2 : v' = optR3 p (N + 1) := by
    obtain ⟨h1, t, ht⟩ := hv'
    exact le_antisymm (by rw [← ht]; exact successR_le_optR3 p hp hp1 (N + 1) t)
      (by obtain ⟨-, t', ht'⟩ := k3_isOptimalR p hp hp1 (N + 1); rw [← ht']; exact h1 t')
  rw [e1, e2]; exact optR3_strictMono p hp hp1 N

end MM33K3
