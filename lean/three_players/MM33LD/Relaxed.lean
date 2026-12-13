import MM33LD.KeyArith

/-!
# Theorem 6' (relaxed four-split model): every minimum-margin split is optimal

`VR ψ r w`: best total leaf payoff over `r` more splits from state `w`, leaf payoff
`ψ (top w)`, where a split is any of the 8 sign vectors (4 splits, each listed with both
orientations). Proof: induction on `r` with the interchange argument; the key lemma
(Lemmas A and B) is proved on sorted states (`KeyArith`) and transported by the symmetries.
-/

namespace MM33K3

open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- relaxed model value function -/
def VR (ψ : ℤ → F) : ℕ → V3 → F
  | 0, w => ψ (top w)
  | r + 1, w => univ.sup' univ_nonempty (fun m : Sg => VR ψ r (w + m.v) + VR ψ r (w - m.v))

/-- value of playing split `m` first, then optimally -/
def QR (ψ : ℤ → F) (r : ℕ) (w : V3) (m : Sg) : F := VR ψ r (w + m.v) + VR ψ r (w - m.v)

lemma VR_zero (ψ : ℤ → F) (w : V3) : VR ψ 0 w = ψ (top w) := rfl

lemma VR_succ (ψ : ℤ → F) (r : ℕ) (w : V3) :
    VR ψ (r + 1) w = univ.sup' univ_nonempty (QR ψ r w) := rfl

lemma QR_le_VR (ψ : ℤ → F) (r : ℕ) (w : V3) (m : Sg) : QR ψ r w m ≤ VR ψ (r + 1) w := by
  rw [VR_succ]; exact le_sup' (QR ψ r w) (mem_univ m)

lemma VR_exists (ψ : ℤ → F) (r : ℕ) (w : V3) : ∃ m, VR ψ (r + 1) w = QR ψ r w m := by
  obtain ⟨m, -, hm⟩ := exists_mem_eq_sup' univ_nonempty (QR ψ r w)
  exact ⟨m, by rw [VR_succ, hm]⟩

lemma VR_eq_of_max {ψ : ℤ → F} {r : ℕ} {w : V3} {m : Sg} (h : ∀ m', QR ψ r w m' ≤ QR ψ r w m) :
    VR ψ (r + 1) w = QR ψ r w m :=
  le_antisymm (by rw [VR_succ]; exact sup'_le _ _ (fun m' _ => h m')) (QR_le_VR ψ r w m)

/-! ### symmetry invariance -/

theorem VR_act (ψ : ℤ → F) (r : ℕ) : ∀ (g : Gen) (w : V3), VR ψ r (act g w) = VR ψ r w := by
  induction r with
  | zero => intro g w; simp only [VR_zero, top_act]
  | succ r ih =>
    intro g w
    have hQ : ∀ m, QR ψ r (act g w) (actS g m) = QR ψ r w m := by
      intro m; simp only [QR, actS_v, ← act_add, ← act_sub, ih]
    apply le_antisymm
    · rw [VR_succ]; refine sup'_le _ _ (fun m _ => ?_)
      rw [← actS_actS g m, hQ]; exact QR_le_VR ψ r w _
    · rw [VR_succ]; refine sup'_le _ _ (fun m _ => ?_)
      rw [← hQ]; exact QR_le_VR ψ r _ _

theorem QR_act (ψ : ℤ → F) (r : ℕ) (g : Gen) (w : V3) (m : Sg) :
    QR ψ r (act g w) (actS g m) = QR ψ r w m := by
  simp only [QR, actS_v, ← act_add, ← act_sub, VR_act]

theorem QR_sym (ψ : ℤ → F) (r : ℕ) (g : Gen) {w : V3} (hw : act g w = w) (m : Sg) :
    QR ψ r w (actS g m) = QR ψ r w m := by
  have := QR_act ψ r g w m; rwa [hw] at this

lemma v3_add_neg (w u : V3) : w + -u = w - u := by ext <;> simp <;> ring
lemma v3_sub_neg (w u : V3) : w - -u = w + u := by ext <;> simp

theorem QR_neg (ψ : ℤ → F) (r : ℕ) (w : V3) (m : Sg) : QR ψ r w m.neg = QR ψ r w m := by
  simp only [QR, Sg.neg_v, v3_add_neg, v3_sub_neg]; exact add_comm _ _

/-! ### margins: lower bound `top - mid`, attained -/

theorem margin_ge (w : V3) (hw : Par w) (m : Sg) : top w - mid w ≤ margin w m.v := by
  revert hw m
  refine reduce_sorted (fun w => Par w → ∀ m : Sg, top w - mid w ≤ margin w m.v) ?_ ?_ w
  · intro g w h hw m
    have := h ((par_act g w).2 hw) (actS g m)
    rwa [top_act, mid_act, actS_v, margin_act] at this
  · intro x y z h1 h2 h3 hp m
    exact margin_ge_sorted x y z ⟨h1, h2, h3, hp⟩ m

theorem exists_min (w : V3) (hw : Par w) : ∃ m : Sg, margin w m.v ≤ top w - mid w := by
  revert hw
  refine reduce_sorted (fun w => Par w → ∃ m : Sg, margin w m.v ≤ top w - mid w) ?_ ?_ w
  · intro g w h hw
    obtain ⟨m, hm⟩ := h ((par_act g w).2 hw)
    refine ⟨actS g m, ?_⟩
    rw [top_act, mid_act] at hm
    calc margin w (actS g m).v = margin (act g w) (act g (actS g m).v) := (margin_act _ _ _).symm
      _ = margin (act g w) m.v := by rw [actS_v, act_act]
      _ ≤ _ := hm
  · intro x y z h1 h2 h3 hp
    exact ⟨sC, margin_C_sorted x y z ⟨h1, h2, h3, hp⟩⟩

/-- minimum margin = `top - mid` -/
theorem goodR_iff (w : V3) (hw : Par w) (m : Sg) :
    GoodR w m ↔ margin w m.v ≤ top w - mid w := by
  constructor
  · intro h
    obtain ⟨m0, hm0⟩ := exists_min w hw
    exact (h m0).trans hm0
  · intro h m'
    exact h.trans (margin_ge w hw m')

/-! ### the key lemma (Lemmas A and B) -/

/-- Key property at `w`: a minimum-margin split `m` stays minimum-margin in both children of
any split `m'`, unless a symmetry fixing `w` maps `m'` to `±m` (then their values agree). -/
def KP (ψ : ℤ → F) (w : V3) : Prop :=
  ∀ m m' : Sg, GoodR w m →
    (GoodR (w + m'.v) m ∧ GoodR (w - m'.v) m) ∨ ∀ r, QR ψ r w m' = QR ψ r w m

lemma keepsMin_good {w : V3} (hw : Par w) {m m' : Sg} (h : KeepsMin w m m') :
    GoodR (w + m'.v) m ∧ GoodR (w - m'.v) m :=
  ⟨(goodR_iff _ (par_add_sg hw m') m).2 h.1, (goodR_iff _ (par_sub_sg hw m') m).2 h.2⟩

section sortedSym

variable (ψ : ℤ → F) (x y z : ℤ)

lemma sym_yz (h : y = z) (r : ℕ) : QR ψ r ⟨x, y, z⟩ sC = QR ψ r ⟨x, y, z⟩ sB := by
  have hw : act .s12 ⟨x, y, z⟩ = ⟨x, y, z⟩ := by simp [act, h]
  exact QR_sym ψ r .s12 hw sB

lemma sym_xy (h : x = y) (r : ℕ) : QR ψ r ⟨x, y, z⟩ sD = QR ψ r ⟨x, y, z⟩ sC := by
  have hw : act .s01 ⟨x, y, z⟩ = ⟨x, y, z⟩ := by simp [act, h]
  have := QR_sym ψ r .s01 hw sC
  rw [show actS .s01 sC = sD.neg from rfl, QR_neg] at this
  exact this

lemma sym_xyz (h1 : x = y) (h2 : y = z) (r : ℕ) : QR ψ r ⟨x, y, z⟩ sD = QR ψ r ⟨x, y, z⟩ sB := by
  have hw : act .s02 ⟨x, y, z⟩ = ⟨x, y, z⟩ := by simp [act, h1, h2]
  have := QR_sym ψ r .s02 hw sB
  rw [show actS .s02 sB = sD.neg from rfl, QR_neg] at this
  exact this

lemma sym_y0z0 (h1 : y = 0) (h2 : z = 0) (r : ℕ) :
    QR ψ r ⟨x, y, z⟩ sB = QR ψ r ⟨x, y, z⟩ sA ∧ QR ψ r ⟨x, y, z⟩ sC = QR ψ r ⟨x, y, z⟩ sA ∧
    QR ψ r ⟨x, y, z⟩ sD = QR ψ r ⟨x, y, z⟩ sA := by
  have hw1 : act .f1 ⟨x, y, z⟩ = ⟨x, y, z⟩ := by simp [act, h1]
  have hw2 : act .f2 ⟨x, y, z⟩ = ⟨x, y, z⟩ := by simp [act, h2]
  have eB : QR ψ r ⟨x, y, z⟩ sB = QR ψ r ⟨x, y, z⟩ sA := QR_sym ψ r .f2 hw2 sA
  have eC : QR ψ r ⟨x, y, z⟩ sC = QR ψ r ⟨x, y, z⟩ sA := QR_sym ψ r .f1 hw1 sA
  have eD : QR ψ r ⟨x, y, z⟩ sD = QR ψ r ⟨x, y, z⟩ sB := QR_sym ψ r .f1 hw1 sB
  exact ⟨eB, eC, eD.trans eB⟩

end sortedSym

/-- the key property for the four splits with first sign `+`, at a sorted state -/
theorem keyS_tt (ψ : ℤ → F) (x y z : ℤ) (hs : Srt x y z) (m m' : Sg)
    (hm4 : m = sA ∨ m = sB ∨ m = sC ∨ m = sD) (hm'4 : m' = sA ∨ m' = sB ∨ m' = sC ∨ m' = sD)
    (hm : GoodR ⟨x, y, z⟩ m) :
    (GoodR (⟨x, y, z⟩ + m'.v) m ∧ GoodR (⟨x, y, z⟩ - m'.v) m) ∨
      ∀ r, QR ψ r ⟨x, y, z⟩ m' = QR ψ r ⟨x, y, z⟩ m := by
  have hp : Par ⟨x, y, z⟩ := hs.2.2.2
  rw [goodR_iff _ hp] at hm
  have S := sym_y0z0 ψ x y z
  rcases hm4 with rfl | rfl | rfl | rfl <;> rcases hm'4 with rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inr (fun r => rfl)
    | skip
  -- m = A
  · rcases key_AB x y z hs hm with h | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (S h1 h2 r).1)
  · rcases key_AC x y z hs hm with h | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (S h1 h2 r).2.1)
  · rcases key_AD x y z hs hm with h | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (S h1 h2 r).2.2)
  -- m = B
  · rcases key_BA x y z hs hm with h | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (S h1 h2 r).1.symm)
  · rcases key_BC x y z hs hm with h | h
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => sym_yz ψ x y z h r)
  · rcases key_BD x y z hs hm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => sym_xyz ψ x y z h1 h2 r)
    · exact Or.inr (fun r => (S h1 h2 r).2.2.trans (S h1 h2 r).1.symm)
  -- m = C
  · rcases key_CA x y z hs hm with h | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (S h1 h2 r).2.1.symm)
  · rcases key_CB x y z hs hm with h | h
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (sym_yz ψ x y z h r).symm)
  · rcases key_CD x y z hs hm with h | h | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => sym_xy ψ x y z h r)
    · exact Or.inr (fun r => (S h1 h2 r).2.2.trans (S h1 h2 r).2.1.symm)
  -- m = D
  · rcases key_DA x y z hs hm with h | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (S h1 h2 r).2.2.symm)
  · rcases key_DB x y z hs hm with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (sym_xyz ψ x y z h1 h2 r).symm)
    · exact Or.inr (fun r => (S h1 h2 r).1.trans (S h1 h2 r).2.2.symm)
  · rcases key_DC x y z hs hm with h | h | ⟨h1, h2⟩
    · exact Or.inl (keepsMin_good hp h)
    · exact Or.inr (fun r => (sym_xy ψ x y z h r).symm)
    · exact Or.inr (fun r => (S h1 h2 r).2.1.trans (S h1 h2 r).2.2.symm)

lemma sg_rep (m : Sg) : ∃ n : Sg, (n = sA ∨ n = sB ∨ n = sC ∨ n = sD) ∧ (m = n ∨ m = n.neg) := by
  rcases m with ⟨_ | _, _ | _, _ | _⟩
  · exact ⟨sA, by decide, by decide⟩
  · exact ⟨sB, by decide, by decide⟩
  · exact ⟨sC, by decide, by decide⟩
  · exact ⟨sD, by decide, by decide⟩
  · exact ⟨sD, by decide, by decide⟩
  · exact ⟨sC, by decide, by decide⟩
  · exact ⟨sB, by decide, by decide⟩
  · exact ⟨sA, by decide, by decide⟩

theorem keyS (ψ : ℤ → F) (x y z : ℤ) (hs : Srt x y z) : KP ψ ⟨x, y, z⟩ := by
  intro m m' hm
  obtain ⟨n, hn4, hn⟩ := sg_rep m
  obtain ⟨n', hn'4, hn'⟩ := sg_rep m'
  have hgn : GoodR ⟨x, y, z⟩ n := by
    rcases hn with rfl | rfl
    · exact hm
    · exact (goodR_neg _ _).1 hm
  have K := keyS_tt ψ x y z hs n n' hn4 hn'4 hgn
  -- transfer from (n, n') to (m, m')
  have hG : ∀ c, GoodR c n → GoodR c m := by
    intro c hc; rcases hn with rfl | rfl
    · exact hc
    · exact (goodR_neg _ _).2 hc
  have hQ : ∀ r, QR ψ r ⟨x, y, z⟩ m = QR ψ r ⟨x, y, z⟩ n := by
    intro r; rcases hn with rfl | rfl
    · rfl
    · exact QR_neg _ _ _ _
  have hQ' : ∀ r, QR ψ r ⟨x, y, z⟩ m' = QR ψ r ⟨x, y, z⟩ n' := by
    intro r; rcases hn' with rfl | rfl
    · rfl
    · exact QR_neg _ _ _ _
  rcases K with ⟨h1, h2⟩ | h
  · left
    rcases hn' with rfl | rfl
    · exact ⟨hG _ h1, hG _ h2⟩
    · rw [Sg.neg_v, v3_add_neg, v3_sub_neg]; exact ⟨hG _ h2, hG _ h1⟩
  · right; intro r; rw [hQ, hQ', h r]

/-- the key lemma at every state -/
theorem key (ψ : ℤ → F) (w : V3) (hw : Par w) : KP ψ w := by
  revert hw
  refine reduce_sorted (fun w => Par w → KP ψ w) ?_ ?_ w
  · intro g w h hw m m' hm
    have hg := h ((par_act g w).2 hw) (actS g m) (actS g m') ((goodR_act g w m).2 hm)
    rcases hg with ⟨h1, h2⟩ | h3
    · left
      rw [actS_v, ← act_add, goodR_act] at h1
      rw [actS_v, ← act_sub, goodR_act] at h2
      exact ⟨h1, h2⟩
    · right; intro r; have := h3 r; rwa [QR_act, QR_act] at this
  · intro x y z h1 h2 h3 hp
    exact keyS ψ x y z ⟨h1, h2, h3, hp⟩

/-! ### base case -/

theorem mid_le_top (w : V3) : mid w ≤ top w := by
  simp only [mid, top, max3, iabs]; omega

theorem top_children (w : V3) (hw : Par w) (m : Sg) :
    top (w + m.v) ≤ top w + 1 ∧ top (w - m.v) ≤ top w + 1 ∧
    (mid w < top w →
      (top (w + m.v) = top w + 1 ∧ top (w - m.v) = top w - 1) ∨
      (top (w + m.v) = top w - 1 ∧ top (w - m.v) = top w + 1)) := by
  revert hw m
  refine reduce_sorted (fun w => Par w → ∀ m : Sg, top (w + m.v) ≤ top w + 1 ∧
    top (w - m.v) ≤ top w + 1 ∧ (mid w < top w →
      (top (w + m.v) = top w + 1 ∧ top (w - m.v) = top w - 1) ∨
      (top (w + m.v) = top w - 1 ∧ top (w - m.v) = top w + 1))) ?_ ?_ w
  · intro g w h hw m
    have := h ((par_act g w).2 hw) (actS g m)
    simpa only [actS_v, ← act_add, ← act_sub, top_act, mid_act] using this
  · intro x y z h1 h2 h3 hp
    exact top_children_sorted x y z ⟨h1, h2, h3, hp⟩

theorem top_children_tie (w : V3) (hw : Par w) (m : Sg) :
    margin w m.v ≤ top w - mid w → mid w = top w →
    top (w + m.v) = top w + 1 ∧ top (w - m.v) = top w + 1 := by
  revert hw m
  refine reduce_sorted (fun w => Par w → ∀ m : Sg, margin w m.v ≤ top w - mid w →
    mid w = top w → top (w + m.v) = top w + 1 ∧ top (w - m.v) = top w + 1) ?_ ?_ w
  · intro g w h hw m
    have := h ((par_act g w).2 hw) (actS g m)
    simpa only [actS_v, ← act_add, ← act_sub, top_act, mid_act, margin_act] using this
  · intro x y z h1 h2 h3 hp
    exact top_children_tie_sorted x y z ⟨h1, h2, h3, hp⟩

theorem base (ψ : ℤ → F) (hψ : Monotone ψ) (w : V3) (hw : Par w) (m m' : Sg)
    (hm : GoodR w m) : QR ψ 0 w m' ≤ QR ψ 0 w m := by
  simp only [QR, VR_zero]
  rw [goodR_iff w hw] at hm
  obtain ⟨a1, a2, a3⟩ := top_children w hw m'
  obtain ⟨b1, b2, b3⟩ := top_children w hw m
  rcases eq_or_lt_of_le (mid_le_top w) with ht | ht
  · obtain ⟨c1, c2⟩ := top_children_tie w hw m hm ht
    rw [c1, c2]; exact add_le_add (hψ a1) (hψ a2)
  · rcases a3 ht with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rcases b3 ht with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rw [d1, d2, e1, e2] <;> simp [add_comm]

/-! ### Theorem 6' -/

lemma v3_aa (w a b : V3) : w + a + b = w + b + a := by ext <;> simp <;> ring
lemma v3_as (w a b : V3) : w + a - b = w - b + a := by ext <;> simp <;> ring
lemma v3_sa (w a b : V3) : w - a + b = w + b - a := by ext <;> simp <;> ring
lemma v3_ss (w a b : V3) : w - a - b = w - b - a := by ext <;> simp <;> ring

/-- **Theorem 6'** (relaxed model). For every nondecreasing leaf payoff `ψ` of `S*`, every
number `r` of games left and every state `w` (any vector of net wins), every minimum-margin
split is an optimal next split. -/
theorem relaxed_opt (ψ : ℤ → F) (hψ : Monotone ψ) :
    ∀ (r : ℕ) (w : V3), Par w → ∀ m : Sg, GoodR w m → ∀ m' : Sg, QR ψ r w m' ≤ QR ψ r w m := by
  intro r
  induction r with
  | zero => intro w hw m hm m'; exact base ψ hψ w hw m m' hm
  | succ r ih =>
    intro w hw m hm m'
    rcases key ψ w hw m m' hm with ⟨h1, h2⟩ | h
    · have e1 : VR ψ (r + 1) (w + m'.v) = QR ψ r (w + m'.v) m :=
        VR_eq_of_max (ih _ (par_add_sg hw m') m h1)
      have e2 : VR ψ (r + 1) (w - m'.v) = QR ψ r (w - m'.v) m :=
        VR_eq_of_max (ih _ (par_sub_sg hw m') m h2)
      calc QR ψ (r + 1) w m' = VR ψ (r + 1) (w + m'.v) + VR ψ (r + 1) (w - m'.v) := rfl
        _ = QR ψ r (w + m'.v) m + QR ψ r (w - m'.v) m := by rw [e1, e2]
        _ = QR ψ r (w + m.v) m' + QR ψ r (w - m.v) m' := by
          simp only [QR]
          rw [v3_aa w m'.v m.v, v3_as w m'.v m.v, v3_sa w m'.v m.v, v3_ss w m'.v m.v]
          ring
        _ ≤ VR ψ (r + 1) (w + m.v) + VR ψ (r + 1) (w - m.v) :=
          add_le_add (QR_le_VR ψ r _ m') (QR_le_VR ψ r _ m')
        _ = QR ψ (r + 1) w m := rfl
    · exact le_of_eq (h (r + 1))

/-- the value after a minimum-margin split equals the optimum -/
theorem VR_eq_QR_good (ψ : ℤ → F) (hψ : Monotone ψ) (r : ℕ) (w : V3) (hw : Par w) (m : Sg)
    (hm : GoodR w m) : VR ψ (r + 1) w = QR ψ r w m :=
  VR_eq_of_max (relaxed_opt ψ hψ r w hw m hm)

end MM33K3
