import MM33LD.Relaxed

/-!
# Theorem 6 (true model, coordinates): every minimum-margin game is optimal

The three real games are three of the four splits: game `A–C` is `sA = (+,+,+)`,
game `A–B` is `sB = (+,+,-)`, game `B–C` is `sC = (+,-,+)`; the fourth split
`sD = (+,-,-)` (the cyclic orders against their reverses) is not a game.
-/

namespace MM33K3

open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- the three games as splits: `0 = A–C`, `1 = A–B`, `2 = B–C` -/
def tg : Fin 3 → Sg
  | 0 => sA
  | 1 => sB
  | 2 => sC

/-- true-model value: best total leaf payoff over `r` more games -/
def VT (ψ : ℤ → F) : ℕ → V3 → F
  | 0, w => ψ (top w)
  | r + 1, w => univ.sup' univ_nonempty
      (fun k : Fin 3 => VT ψ r (w + (tg k).v) + VT ψ r (w - (tg k).v))

/-- value of playing game `k` first, then optimally -/
def QT (ψ : ℤ → F) (r : ℕ) (w : V3) (k : Fin 3) : F :=
  VT ψ r (w + (tg k).v) + VT ψ r (w - (tg k).v)

/-- `k` has minimum margin among the three games -/
def GoodT (w : V3) (k : Fin 3) : Prop := ∀ k' : Fin 3, margin w (tg k).v ≤ margin w (tg k').v

instance (w : V3) (k : Fin 3) : Decidable (GoodT w k) := by unfold GoodT; infer_instance

lemma VT_zero (ψ : ℤ → F) (w : V3) : VT ψ 0 w = ψ (top w) := rfl

lemma VT_succ (ψ : ℤ → F) (r : ℕ) (w : V3) :
    VT ψ (r + 1) w = univ.sup' univ_nonempty (QT ψ r w) := rfl

lemma QT_le_VT (ψ : ℤ → F) (r : ℕ) (w : V3) (k : Fin 3) : QT ψ r w k ≤ VT ψ (r + 1) w := by
  rw [VT_succ]; exact le_sup' (QT ψ r w) (mem_univ k)

lemma VT_eq_of_max {ψ : ℤ → F} {r : ℕ} {w : V3} {k : Fin 3} (h : ∀ k', QT ψ r w k' ≤ QT ψ r w k) :
    VT ψ (r + 1) w = QT ψ r w k :=
  le_antisymm (by rw [VT_succ]; exact sup'_le _ _ (fun k' _ => h k')) (QT_le_VT ψ r w k)

/-- some other split is also of minimum margin -/
theorem two_good (w : V3) (hw : Par w) (m : Sg) (hm : GoodR w m) :
    ∃ m' : Sg, m' ≠ m ∧ m' ≠ m.neg ∧ GoodR w m' := by
  revert hw m
  refine reduce_sorted (fun w => Par w → ∀ m : Sg, GoodR w m →
    ∃ m' : Sg, m' ≠ m ∧ m' ≠ m.neg ∧ GoodR w m') ?_ ?_ w
  · intro g w h hw m hm
    obtain ⟨m', h1, h2, h3⟩ := h ((par_act g w).2 hw) (actS g m) ((goodR_act g w m).2 hm)
    refine ⟨actS g m', ?_, ?_, ?_⟩
    · intro e; apply h1; rw [← e, actS_actS]
    · intro e; apply h2; rw [← actS_neg, ← e, actS_actS]
    · rw [← goodR_act g, actS_actS]; exact h3
  · intro x y z h1 h2 h3 hp m _
    obtain ⟨m', a, b, c⟩ := two_good_sorted x y z ⟨h1, h2, h3, hp⟩ m
    exact ⟨m', a, b, (goodR_iff _ hp m').2 c⟩

/-- at every state some real game is a minimum-margin split of the relaxed model -/
theorem exists_goodR_game (w : V3) (hw : Par w) : ∃ k : Fin 3, GoodR w (tg k) := by
  obtain ⟨m, hm⟩ := exists_min w hw
  have hm : GoodR w m := (goodR_iff w hw m).2 hm
  have games : ∀ n : Sg, (n = sA ∨ n = sB ∨ n = sC ∨ n = sD) → n ≠ sD → GoodR w n →
      ∃ k : Fin 3, GoodR w (tg k) := by
    intro n hn hnD hg
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨0, hg⟩
    · exact ⟨1, hg⟩
    · exact ⟨2, hg⟩
    · exact absurd rfl hnD
  obtain ⟨n, hn4, hn⟩ := sg_rep m
  have hgn : GoodR w n := by
    rcases hn with rfl | rfl
    · exact hm
    · exact (goodR_neg _ _).1 hm
  by_cases hnD : n = sD
  · subst hnD
    obtain ⟨m', h1, h2, h3⟩ := two_good w hw sD hgn
    obtain ⟨n', hn'4, hn'⟩ := sg_rep m'
    have hgn' : GoodR w n' := by
      rcases hn' with rfl | rfl
      · exact h3
      · exact (goodR_neg _ _).1 h3
    refine games n' hn'4 ?_ hgn'
    rintro rfl
    rcases hn' with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
  · exact games n hn4 hnD hgn

/-- the true-model value equals the relaxed-model value -/
theorem VT_eq_VR (ψ : ℤ → F) (hψ : Monotone ψ) :
    ∀ (r : ℕ) (w : V3), Par w → VT ψ r w = VR ψ r w := by
  intro r
  induction r with
  | zero => intro w _; rfl
  | succ r ih =>
    intro w hw
    have hQ : ∀ k, QT ψ r w k = QR ψ r w (tg k) := by
      intro k; simp only [QT, QR, ih _ (par_add_sg hw _), ih _ (par_sub_sg hw _)]
    apply le_antisymm
    · rw [VT_succ]; refine sup'_le _ _ (fun k _ => ?_)
      rw [hQ]; exact QR_le_VR ψ r w _
    · obtain ⟨k, hk⟩ := exists_goodR_game w hw
      rw [VR_eq_QR_good ψ hψ r w hw _ hk, ← hQ]
      exact QT_le_VT ψ r w k

/-- a game of minimum margin among the three games is a minimum-margin split -/
theorem goodR_of_goodT (w : V3) (hw : Par w) (k : Fin 3) (hk : GoodT w k) : GoodR w (tg k) := by
  obtain ⟨k0, hk0⟩ := exists_goodR_game w hw
  intro m'
  exact (hk k0).trans (hk0 m')

/-- **Theorem 6 (coordinates).** For every nondecreasing leaf payoff `ψ` of `S*`, every number
`r` of games left and every state `w` (any vector of net wins), every game of minimum margin
is an optimal next game. -/
theorem true_opt (ψ : ℤ → F) (hψ : Monotone ψ) (r : ℕ) (w : V3) (hw : Par w) (k : Fin 3)
    (hk : GoodT w k) (k' : Fin 3) : QT ψ r w k' ≤ QT ψ r w k := by
  have hQ : ∀ k, QT ψ r w k = QR ψ r w (tg k) := by
    intro k; simp only [QT, QR, VT_eq_VR ψ hψ r _ (par_add_sg hw _),
      VT_eq_VR ψ hψ r _ (par_sub_sg hw _)]
  rw [hQ, hQ]
  exact relaxed_opt ψ hψ r w hw (tg k) (goodR_of_goodT w hw k hk) (tg k')

theorem VT_eq_QT_good (ψ : ℤ → F) (hψ : Monotone ψ) (r : ℕ) (w : V3) (hw : Par w) (k : Fin 3)
    (hk : GoodT w k) : VT ψ (r + 1) w = QT ψ r w k :=
  VT_eq_of_max (true_opt ψ hψ r w hw k hk)

/-- a minimum-margin game exists (the first one in the order `A–C`, `A–B`, `B–C`) -/
theorem exists_goodT (w : V3) : ∃ k : Fin 3, GoodT w k := by
  have h := Finset.exists_min_image (univ : Finset (Fin 3)) (fun k => margin w (tg k).v)
    univ_nonempty
  obtain ⟨k, -, hk⟩ := h
  exact ⟨k, fun k' => hk k' (mem_univ k')⟩

end MM33K3
