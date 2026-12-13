import MM33Q3.Theta

/-!
# Q3 Part 10: LE's minimum-adjacent-margin ranking rule is optimal for three players

A port of LE's rule (`LE.Ranking.tree`, `lean/exponents/LE/Ranking.lean`) to the shared model:
keep an order `o` (player ↦ rank) and the net score of each pair; play an adjacent pair of `o`
of minimum `|score|`; when its score is `0` and the lower-ranked player wins, swap the two.
Guess `o`. Every pair's score stays `o`-consistent (LE's `Consistent`), so `o` is always a
maximum-likelihood order and, for three players, the chosen pair is always a minimum-margin game
in LD's sense. By LD's Theorem 6 the rule is optimal, for every tie-breaking.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace MM33Q3

open MM33K3 NoisyTournament

/-- pairs `(i, j)` with `i < j` (LE's `Pair 3`) -/
abbrev Pair3 := {e : Fin 3 × Fin 3 // e.1 < e.2}

def p01 : Pair3 := ⟨(0, 1), by decide⟩
def p02 : Pair3 := ⟨(0, 2), by decide⟩
def p12 : Pair3 := ⟨(1, 2), by decide⟩

lemma pair_cases : ∀ e : Pair3, e = p01 ∨ e = p02 ∨ e = p12 := by decide

/-- LE's state: an order (player ↦ rank) and the net score of `e.1` over `e.2` for each pair -/
structure LState where
  order : Ord3
  score : Pair3 → ℤ

def LState.initial : LState := ⟨Equiv.refl _, fun _ => 0⟩

/-- `o` ranks `e.1` above `e.2` -/
def honest (o : Ord3) (e : Pair3) : Bool := decide (o e.val.1 < o e.val.2)

def Adjacent (o : Ord3) (e : Pair3) : Prop :=
  (o e.val.1).val + 1 = (o e.val.2).val ∨ (o e.val.2).val + 1 = (o e.val.1).val

instance (o : Ord3) (e : Pair3) : Decidable (Adjacent o e) :=
  inferInstanceAs (Decidable (_ + 1 = _ ∨ _ + 1 = _))

def swapPair (o : Ord3) (e : Pair3) : Ord3 := o.trans (Equiv.swap (o e.val.1) (o e.val.2))

/-- LE's update: `z = true` means `e.1` wins -/
def lnext (s : LState) (e : Pair3) (z : Bool) : LState where
  order := if s.score e = 0 ∧ z ≠ honest s.order e then swapPair s.order e else s.order
  score f := s.score f + if e = f then (if z then 1 else -1) else 0

/-- every pair's score agrees in sign with the order (LE's `Consistent`) -/
def Consistent (s : LState) : Prop :=
  ∀ e, if honest s.order e then 0 ≤ s.score e else s.score e ≤ 0

/-- a valid choice: an adjacent pair of minimum `|score|` -/
def ValidSel (sel : LState → Pair3) : Prop :=
  ∀ s, Adjacent s.order (sel s) ∧ ∀ f, Adjacent s.order f → (s.score (sel s)).natAbs ≤ (s.score f).natAbs

lemma exists_min_adjacent (s : LState) : ∃ e, Adjacent s.order e ∧
    ∀ f, Adjacent s.order f → (s.score e).natAbs ≤ (s.score f).natAbs := by
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (Adjacent s.order))
    (fun q => (s.score q).natAbs) (by
      have : ∃ e, Adjacent s.order e := by
        have h := (by decide : ∀ o : Ord3, ∃ e : Pair3, Adjacent o e)
        exact h s.order
      obtain ⟨e, he⟩ := this
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
  exact ⟨e, (Finset.mem_filter.mp he).2,
    fun f hf => hmin f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)⟩

/-- LE's choice (`LE.Ranking.query`): a state-only choice of a minimum adjacent pair -/
noncomputable def leQuery (s : LState) : Pair3 := Classical.choose (exists_min_adjacent s)

lemma leQuery_valid : ValidSel leQuery := fun s => Classical.choose_spec (exists_min_adjacent s)

/-- LE's rule as a shared-model strategy (`LE.toShared ∘ LE.Ranking.tree`): the first subtree
is the outcome "`e.1` wins" -/
def leTree (sel : LState → Pair3) : (n : ℕ) → LState → Strategy 3 Ord3 n
  | 0, s => .leaf s.order
  | n + 1, s => .game (sel s).val.1 (sel s).val.2 (sel s).prop.ne
      (leTree sel n (lnext s (sel s) true)) (leTree sel n (lnext s (sel s) false))

/-- LE's minimum-adjacent-margin ranking rule for three players -/
noncomputable def leRanking (N : ℕ) : Strategy 3 Ord3 N := leTree leQuery N LState.initial

/-! ### invariants -/

lemma honest_swap : ∀ (o : Ord3) (e f : Pair3), Adjacent o e →
    honest (swapPair o e) f = if e = f then !honest o f else honest o f := by decide

lemma consistent_initial : Consistent LState.initial := by
  intro e; simp [LState.initial]

lemma consistent_next (s : LState) (hc : Consistent s) (e : Pair3) (ha : Adjacent s.order e)
    (z : Bool) : Consistent (lnext s e z) := by
  intro f
  have h := hc f
  have hs := honest_swap s.order e f ha
  unfold lnext
  dsimp only
  by_cases he : e = f
  · subst f
    cases hn : honest s.order e <;> cases z <;>
      simp [hn] at h <;> simp [hn] <;> (try split_ifs) <;> simp_all <;> omega
  · split
    · simpa [he, hs] using h
    · simpa [he] using h

/-- the LD state of an LE state -/
def wOf (s : LState) : V3 := W (s.score p01) (s.score p02) (s.score p12)

lemma W_add (a b c a' b' c' : ℤ) : W a b c + W a' b' c' = W (a + a') (b + b') (c + c') := by
  ext <;> simp [W] <;> ring

lemma wOf_next (s : LState) (e : Pair3) :
    wOf (lnext s e true) = wOf s + res e.val.1 e.val.2 ∧
      wOf (lnext s e false) = wOf s + res e.val.2 e.val.1 := by
  obtain ⟨r01, r02, r12, r10, r20, r21⟩ := res_W
  rcases pair_cases e with rfl | rfl | rfl <;>
    simp only [wOf, lnext, p01, p02, p12] <;>
    refine ⟨?_, ?_⟩ <;>
    simp only [r01, r02, r12, r10, r20, r21, W_add] <;>
    congr 1 <;> simp <;> decide

/-! ### the order cases -/

lemma ord_cases : ∀ o : Ord3, o = o1 ∨ o = o2 ∨ o = o3 ∨ o = r1 ∨ o = r2 ∨ o = r3 := by decide

/-- the three sign conditions of `Consistent` -/
lemma cons3 (s : LState) (hc : Consistent s) :
    (if honest s.order p01 then 0 ≤ s.score p01 else s.score p01 ≤ 0) ∧
    (if honest s.order p02 then 0 ≤ s.score p02 else s.score p02 ≤ 0) ∧
    (if honest s.order p12 then 0 ≤ s.score p12 else s.score p12 ≤ 0) :=
  ⟨hc p01, hc p02, hc p12⟩

lemma honest_vals :
    (honest o1 p01, honest o1 p02, honest o1 p12) = (true, true, true) ∧
    (honest o2 p01, honest o2 p02, honest o2 p12) = (true, true, false) ∧
    (honest o3 p01, honest o3 p02, honest o3 p12) = (false, true, true) ∧
    (honest r1 p01, honest r1 p02, honest r1 p12) = (false, false, false) ∧
    (honest r2 p01, honest r2 p02, honest r2 p12) = (false, false, true) ∧
    (honest r3 p01, honest r3 p02, honest r3 p12) = (true, false, false) := by decide

/-- **MLE.** A consistent order is a maximum-likelihood order. -/
theorem mle_of_consistent (s : LState) (hc : Consistent s) :
    ∀ σ : Ord3, Sv σ (wOf s) ≤ Sv s.order (wOf s) := by
  intro σ
  obtain ⟨c1, c2, c3⟩ := cons3 s hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := honest_vals
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := Sv_o (wOf s)
  simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6
  have hσ : Sv σ (wOf s) ≤ max (max |(wOf s).a| |(wOf s).b|) |(wOf s).c| := by
    have := Sv_le_top σ (wOf s)
    simp only [top, max3, iabs] at this
    simpa [abs_eq_max_neg] using this
  rcases ord_cases s.order with ho | ho | ho | ho | ho | ho <;> rw [ho] at c1 c2 c3 ⊢ <;>
    simp only [h1, h2, h3, h4, h5, h6, ite_true, Bool.false_eq_true, ite_false] at c1 c2 c3 <;>
    simp only [v1, v2, v3, v4, v5, v6] <;>
    simp only [wOf, W] at hσ ⊢ <;>
    rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at hσ <;> omega

/-! ### minimum margin -/

lemma res_vals : res 0 1 = ⟨1, 1, -1⟩ ∧ res 0 2 = ⟨1, 1, 1⟩ ∧ res 1 2 = ⟨1, -1, 1⟩ ∧
    res 1 0 = ⟨-1, -1, 1⟩ ∧ res 2 0 = ⟨-1, -1, -1⟩ ∧ res 2 1 = ⟨-1, 1, -1⟩ := by decide

lemma adj_vals :
    (Adjacent o1 p01 ∧ ¬Adjacent o1 p02 ∧ Adjacent o1 p12) ∧
    (¬Adjacent o2 p01 ∧ Adjacent o2 p02 ∧ Adjacent o2 p12) ∧
    (Adjacent o3 p01 ∧ Adjacent o3 p02 ∧ ¬Adjacent o3 p12) ∧
    (Adjacent r1 p01 ∧ ¬Adjacent r1 p02 ∧ Adjacent r1 p12) ∧
    (¬Adjacent r2 p01 ∧ Adjacent r2 p02 ∧ Adjacent r2 p12) ∧
    (Adjacent r3 p01 ∧ Adjacent r3 p02 ∧ ¬Adjacent r3 p12) := by decide

lemma marginO_symm (w : V3) (i j : Fin 3) : marginO w j i = marginO w i j := by
  unfold marginO iabs; omega

lemma marg_formulas (w : V3) :
    marginO w 0 1 = iabs (max3 w.a w.b (-w.c) - max3 (-w.a) (-w.b) w.c) ∧
    marginO w 0 2 = iabs (max3 w.a w.b w.c - max3 (-w.a) (-w.b) (-w.c)) ∧
    marginO w 1 2 = iabs (max3 w.a (-w.b) w.c - max3 (-w.a) w.b (-w.c)) := by
  obtain ⟨R01, R02, R12, R10, R20, R21⟩ := res_vals
  refine ⟨?_, ?_, ?_⟩ <;> simp only [marginO, sideTop, R01, R02, R12, R10, R20, R21] <;> ring_nf

lemma marg_o1 (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    marginO (W a b c) 0 1 = 2 * a ∧ marginO (W a b c) 0 2 = 2 * min a c + 2 * b ∧
      marginO (W a b c) 1 2 = 2 * c := by
  obtain ⟨F01, F02, F12⟩ := marg_formulas (W a b c)
  refine ⟨?_, ?_, ?_⟩
  · rw [F01]; simp only [W, max3, iabs]; omega
  · rw [F02]; simp only [W, max3, iabs]; omega
  · rw [F12]; simp only [W, max3, iabs]; omega

lemma marg_o2 (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 0) :
    marginO (W a b c) 0 1 = 2 * min b (-c) + 2 * a ∧ marginO (W a b c) 0 2 = 2 * b ∧
      marginO (W a b c) 1 2 = -2 * c := by
  obtain ⟨F01, F02, F12⟩ := marg_formulas (W a b c)
  refine ⟨?_, ?_, ?_⟩
  · rw [F01]; simp only [W, max3, iabs]; omega
  · rw [F02]; simp only [W, max3, iabs]; omega
  · rw [F12]; simp only [W, max3, iabs]; omega

lemma marg_o3 (a b c : ℤ) (ha : a ≤ 0) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    marginO (W a b c) 0 1 = -2 * a ∧ marginO (W a b c) 0 2 = 2 * b ∧
      marginO (W a b c) 1 2 = 2 * min (-a) b + 2 * c := by
  obtain ⟨F01, F02, F12⟩ := marg_formulas (W a b c)
  refine ⟨?_, ?_, ?_⟩
  · rw [F01]; simp only [W, max3, iabs]; omega
  · rw [F02]; simp only [W, max3, iabs]; omega
  · rw [F12]; simp only [W, max3, iabs]; omega

lemma marg_r1 (a b c : ℤ) (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0) :
    marginO (W a b c) 0 1 = -2 * a ∧ marginO (W a b c) 0 2 = 2 * min (-c) (-a) - 2 * b ∧
      marginO (W a b c) 1 2 = -2 * c := by
  obtain ⟨F01, F02, F12⟩ := marg_formulas (W a b c)
  refine ⟨?_, ?_, ?_⟩
  · rw [F01]; simp only [W, max3, iabs]; omega
  · rw [F02]; simp only [W, max3, iabs]; omega
  · rw [F12]; simp only [W, max3, iabs]; omega

lemma marg_r2 (a b c : ℤ) (ha : a ≤ 0) (hb : b ≤ 0) (hc : 0 ≤ c) :
    marginO (W a b c) 0 1 = 2 * min c (-b) - 2 * a ∧ marginO (W a b c) 0 2 = -2 * b ∧
      marginO (W a b c) 1 2 = 2 * c := by
  obtain ⟨F01, F02, F12⟩ := marg_formulas (W a b c)
  refine ⟨?_, ?_, ?_⟩
  · rw [F01]; simp only [W, max3, iabs]; omega
  · rw [F02]; simp only [W, max3, iabs]; omega
  · rw [F12]; simp only [W, max3, iabs]; omega

lemma marg_r3 (a b c : ℤ) (ha : 0 ≤ a) (hb : b ≤ 0) (hc : c ≤ 0) :
    marginO (W a b c) 0 1 = 2 * a ∧ marginO (W a b c) 0 2 = -2 * b ∧
      marginO (W a b c) 1 2 = 2 * min (-b) a - 2 * c := by
  obtain ⟨F01, F02, F12⟩ := marg_formulas (W a b c)
  refine ⟨?_, ?_, ?_⟩
  · rw [F01]; simp only [W, max3, iabs]; omega
  · rw [F02]; simp only [W, max3, iabs]; omega
  · rw [F12]; simp only [W, max3, iabs]; omega

/-- **Minimum margin.** For a consistent state, an adjacent pair of minimum `|score|` is a
minimum-margin game. -/
theorem mm_of_consistent (s : LState) (hc : Consistent s) (e : Pair3) (ha : Adjacent s.order e)
    (hmin : ∀ f, Adjacent s.order f → (s.score e).natAbs ≤ (s.score f).natAbs) :
    ∀ i' j' : Fin 3, i' ≠ j' → marginO (wOf s) e.val.1 e.val.2 ≤ marginO (wOf s) i' j' := by
  suffices hM : marginO (wOf s) e.val.1 e.val.2 ≤ marginO (wOf s) 0 1 ∧
      marginO (wOf s) e.val.1 e.val.2 ≤ marginO (wOf s) 0 2 ∧
      marginO (wOf s) e.val.1 e.val.2 ≤ marginO (wOf s) 1 2 by
    intro i' j' hij
    have hcase : ∀ i j : Fin 3, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by decide
    rcases hcase i' j' hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact hM.1
    · exact hM.2.1
    · rw [marginO_symm (wOf s) 0 1]; exact hM.1
    · exact hM.2.2
    · rw [marginO_symm (wOf s) 0 2]; exact hM.2.1
    · rw [marginO_symm (wOf s) 1 2]; exact hM.2.2
  obtain ⟨c1, c2, c3⟩ := cons3 s hc
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := honest_vals
  simp only [Prod.mk.injEq] at h1 h2 h3 h4 h5 h6
  have m01 := hmin p01; have m02 := hmin p02; have m12 := hmin p12
  have hw : wOf s = W (s.score p01) (s.score p02) (s.score p12) := rfl
  rw [hw]
  have q01 : p01.val.1 = 0 ∧ p01.val.2 = 1 := ⟨rfl, rfl⟩
  have q02 : p02.val.1 = 0 ∧ p02.val.2 = 2 := ⟨rfl, rfl⟩
  have q12 : p12.val.1 = 1 ∧ p12.val.2 = 2 := ⟨rfl, rfl⟩
  have Ad := (by decide : (Adjacent o1 p01 ∧ ¬Adjacent o1 p02 ∧ Adjacent o1 p12) ∧
    (¬Adjacent o2 p01 ∧ Adjacent o2 p02 ∧ Adjacent o2 p12) ∧
    (Adjacent o3 p01 ∧ Adjacent o3 p02 ∧ ¬Adjacent o3 p12) ∧
    (Adjacent r1 p01 ∧ ¬Adjacent r1 p02 ∧ Adjacent r1 p12) ∧
    (¬Adjacent r2 p01 ∧ Adjacent r2 p02 ∧ Adjacent r2 p12) ∧
    (Adjacent r3 p01 ∧ Adjacent r3 p02 ∧ ¬Adjacent r3 p12))
  obtain ⟨⟨a11, a12, a13⟩, ⟨a21, a22, a23⟩, ⟨a31, a32, a33⟩, ⟨a41, a42, a43⟩, ⟨a51, a52, a53⟩,
    ⟨a61, a62, a63⟩⟩ := Ad
  rcases ord_cases s.order with ho | ho | ho | ho | ho | ho <;> rw [ho] at c1 c2 c3 ha m01 m02 m12 <;>
    simp only [h1, h2, h3, h4, h5, h6, ite_true, Bool.false_eq_true, ite_false] at c1 c2 c3
  · obtain ⟨M1, M2, M3⟩ := marg_o1 _ _ _ c1 c2 c3
    rw [M1, M2, M3]
    have k1 := m01 a11; have k3 := m12 a13
    rcases pair_cases e with rfl | rfl | rfl
    · rw [q01.1, q01.2, M1]; omega
    · exact absurd ha a12
    · rw [q12.1, q12.2, M3]; omega
  · obtain ⟨M1, M2, M3⟩ := marg_o2 _ _ _ c1 c2 c3
    rw [M1, M2, M3]
    have k2 := m02 a22; have k3 := m12 a23
    rcases pair_cases e with rfl | rfl | rfl
    · exact absurd ha a21
    · rw [q02.1, q02.2, M2]; omega
    · rw [q12.1, q12.2, M3]; omega
  · obtain ⟨M1, M2, M3⟩ := marg_o3 _ _ _ c1 c2 c3
    rw [M1, M2, M3]
    have k1 := m01 a31; have k2 := m02 a32
    rcases pair_cases e with rfl | rfl | rfl
    · rw [q01.1, q01.2, M1]; omega
    · rw [q02.1, q02.2, M2]; omega
    · exact absurd ha a33
  · obtain ⟨M1, M2, M3⟩ := marg_r1 _ _ _ c1 c2 c3
    rw [M1, M2, M3]
    have k1 := m01 a41; have k3 := m12 a43
    rcases pair_cases e with rfl | rfl | rfl
    · rw [q01.1, q01.2, M1]; omega
    · exact absurd ha a42
    · rw [q12.1, q12.2, M3]; omega
  · obtain ⟨M1, M2, M3⟩ := marg_r2 _ _ _ c1 c2 c3
    rw [M1, M2, M3]
    have k2 := m02 a52; have k3 := m12 a53
    rcases pair_cases e with rfl | rfl | rfl
    · exact absurd ha a51
    · rw [q02.1, q02.2, M2]; omega
    · rw [q12.1, q12.2, M3]; omega
  · obtain ⟨M1, M2, M3⟩ := marg_r3 _ _ _ c1 c2 c3
    rw [M1, M2, M3]
    have k1 := m01 a61; have k2 := m02 a62
    rcases pair_cases e with rfl | rfl | rfl
    · rw [q01.1, q01.2, M1]; omega
    · rw [q02.1, q02.2, M2]; omega
    · exact absurd ha a63

/-! ### LE's rule is a minimum-margin MLE tree -/

theorem leTree_mm_mle (sel : LState → Pair3) (hsel : ValidSel sel) :
    ∀ (n : ℕ) (s : LState), Consistent s →
      IsMM (wOf s) (leTree sel n s) ∧ IsMLE (wOf s) (leTree sel n s) := by
  intro n
  induction n with
  | zero =>
    intro s hc
    exact ⟨trivial, mle_of_consistent s hc⟩
  | succ n ih =>
    intro s hc
    obtain ⟨ha, hmin⟩ := hsel s
    obtain ⟨wt, wf⟩ := wOf_next s (sel s)
    have ct := consistent_next s hc (sel s) ha true
    have cf := consistent_next s hc (sel s) ha false
    obtain ⟨mt, lt⟩ := ih _ ct
    obtain ⟨mf, lf⟩ := ih _ cf
    rw [wt] at mt lt
    rw [wf] at mf lf
    exact ⟨⟨mm_of_consistent s hc (sel s) ha hmin, mt, mf⟩, lt, lf⟩

lemma wOf_initial : wOf LState.initial = 0 := by
  ext <;> simp [wOf, W, LState.initial]

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **LE's rule is optimal for three players (every tie-breaking).** For `1/2 < p < 1` and every
horizon `N`, the minimum-adjacent-margin rule with any valid choice of the minimum pair attains
the optimal ranking success probability `P*_R(3,N)`. -/
theorem leTree_optimal (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) (sel : LState → Pair3)
    (hsel : ValidSel sel) : successR p (leTree sel N LState.initial) = optR3 p N := by
  obtain ⟨hm, hl⟩ := leTree_mm_mle sel hsel N LState.initial consistent_initial
  rw [wOf_initial] at hm hl
  exact successR_eq_optR3 p hp hp1 N _ hm hl

/-- **LE's rule (LE's own tie-breaking) attains `P*_R(3,N)`.** -/
theorem leRanking_optimal (p : F) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) :
    successR p (leRanking N) = optR3 p N ∧ IsOptimalR p 3 N (successR p (leRanking N)) := by
  refine ⟨leTree_optimal p hp hp1 N leQuery leQuery_valid, ?_⟩
  obtain ⟨hm, hl⟩ := leTree_mm_mle leQuery leQuery_valid N LState.initial consistent_initial
  rw [wOf_initial] at hm hl
  exact k3_minMargin_optimal p hp hp1 N _ hm hl

/-- **The error of LE's rule is `Θ(N·F^N)`.** For `1/2 < p < 1` there are `c > 0`, `C` and `N₀`
with `c·N·F^N ≤ 1 - P_LE(3,N) ≤ C·N·F^N` for all `N ≥ N₀`. -/
theorem leRanking_error_Theta (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) :
    ∃ c C : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * N * Fexp p ^ N ≤ 1 - successR p (leRanking N) ∧
        1 - successR p (leRanking N) ≤ C * N * Fexp p ^ N := by
  obtain ⟨c, C, hc, N₀, h⟩ := k3_error_Theta p hp hp1
  exact ⟨c, C, hc, N₀, fun N hN => h N hN _ (leRanking_optimal p hp hp1 N).2⟩

end MM33Q3
