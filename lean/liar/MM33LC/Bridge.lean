import MM33LC.Optima
import NoisyTournaments.Defs

/-! Proved equivalence to the shared exact-horizon, player-to-rank model. -/
namespace MM33LC.Bridge

open NoisyTournament
variable {k n : ℕ}
abbrev Shared (k n : ℕ) := NoisyTournament.Strategy k (Order k) n

private theorem cost_true (q : Query k) (s : Order k) :
    (if true = q.answer s then 0 else 1) =
    (if Better s.symm q.val.1 q.val.2 then 0 else 1) := by
  by_cases h : s.symm q.val.1 < s.symm q.val.2 <;> simp [Query.answer, Better, h]

private theorem cost_false (q : Query k) (s : Order k) :
    (if false = q.answer s then 0 else 1) =
    (if Better s.symm q.val.2 q.val.1 then 0 else 1) := by
  have hne : s.symm q.val.1 ≠ s.symm q.val.2 := fun h => (ne_of_lt q.property) (s.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · have hn := not_lt_of_gt h
    simp [Query.answer, Better, h, hn]
  · have hn := not_lt_of_gt h
    simp [Query.answer, Better, h, hn]

/-- Invert rankings to orders and normalize the pair orientation. -/
def forget : {n : ℕ} → Shared k n → SortTree k
  | _, .leaf g => .leaf g.symm
  | _, .game i j h y z =>
    let q := Query.mkPair i j h
    if i < j then .ask q (forget y) (forget z) else .ask q (forget z) (forget y)

theorem forget_height (t : Shared k n) : (forget t).height = n := by
  induction t with
  | leaf => rfl
  | game i j h y z hy hz =>
    by_cases hlt : i < j <;> simp [forget, Tree.height, hlt, hy, hz]

private theorem forget_eval (t : Shared k n) (s : Order k) (a : Oracle k) :
    ∃ w : Fin n → Bool, (forget t).eval a |>.2.symm = t.leafGuess w ∧
      lies s ((forget t).eval a).1 = t.upsets s.symm w := by
  induction t generalizing a with
  | leaf g => exact ⟨Fin.elim0, rfl, rfl⟩
  | @game n i j h y z hy hz =>
    let q := Query.mkPair i j h
    let a' : Oracle k := fun r p => a (r+1) p
    by_cases ht : i < j
    · have q1 : q.val.1 = i := by simp [q, Query.mkPair, ht]
      have q2 : q.val.2 = j := by simp [q, Query.mkPair, ht]
      have hq : forget (.game i j h y z) = .ask q (forget y) (forget z) := by
        simp only [forget, ite_eq_left ht, q]
      rw [hq]
      cases hb : a 0 q
      · obtain ⟨w, hw, hc⟩ := hz a'
        refine ⟨Fin.cons false w, ?_, ?_⟩
        · simp only [Tree.eval, hb, Bool.false_eq_true, ite_false,
            Strategy.leafGuess, Fin.cons_zero, Fin.tail_cons]
          exact hw
        · simp only [Tree.eval, hb, Bool.false_eq_true, ite_false, lies_cons, Strategy.upsets,
            Fin.cons_zero, Fin.tail_cons, cost_false, q1, q2]
          change lies s ((forget z).eval a').1 + _ = _
          rw [hc, Nat.add_comm]
      · obtain ⟨w, hw, hc⟩ := hy a'
        refine ⟨Fin.cons true w, ?_, ?_⟩
        · simp only [Tree.eval, hb, ite_true, Strategy.leafGuess, Fin.cons_zero, Fin.tail_cons]
          exact hw
        · simp only [Tree.eval, hb, ite_true, lies_cons, Strategy.upsets, Fin.cons_zero,
            Fin.tail_cons, cost_true, q1, q2]
          change lies s ((forget y).eval a').1 + _ = _
          rw [hc, Nat.add_comm]
    · have q1 : q.val.1 = j := by simp [q, Query.mkPair, ht]
      have q2 : q.val.2 = i := by simp [q, Query.mkPair, ht]
      have hq : forget (.game i j h y z) = .ask q (forget z) (forget y) := by
        simp only [forget, ite_eq_right ht, q]
      rw [hq]
      cases hb : a 0 q
      · obtain ⟨w, hw, hc⟩ := hy a'
        refine ⟨Fin.cons true w, ?_, ?_⟩
        · simp only [Tree.eval, hb, Bool.false_eq_true, ite_false, ite_true,
            Strategy.leafGuess, Fin.cons_zero, Fin.tail_cons]
          exact hw
        · simp only [Tree.eval, hb, Bool.false_eq_true, ite_false, ite_true, lies_cons,
            Strategy.upsets, Fin.cons_zero, Fin.tail_cons, cost_false, q1, q2]
          change lies s ((forget y).eval a').1 + _ = _
          rw [hc, Nat.add_comm]
      · obtain ⟨w, hw, hc⟩ := hz a'
        refine ⟨Fin.cons false w, ?_, ?_⟩
        · simp only [Tree.eval, hb, Bool.false_eq_true, ite_false, ite_true,
            Strategy.leafGuess, Fin.cons_zero, Fin.tail_cons]
          exact hw
        · simp only [Tree.eval, hb, Bool.false_eq_true, ite_false, ite_true, lies_cons,
            Strategy.upsets, Fin.cons_zero, Fin.tail_cons, cost_true, q1, q2]
          change lies s ((forget z).eval a').1 + _ = _
          rw [hc, Nat.add_comm]

/-- A leaf padded with comparisons whose answers do not affect its output. -/
def repeatLeaf (q : Query k) (g : Order k) : (n : ℕ) → Shared k n
  | 0 => .leaf g
  | n+1 => .game q.val.1 q.val.2 (ne_of_lt q.property) (repeatLeaf q g n) (repeatLeaf q g n)

private theorem repeatLeaf_guess (q : Query k) (g : Order k) (w : Fin n → Bool) :
    (repeatLeaf q g n).leafGuess w = g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [repeatLeaf, Strategy.leafGuess, ih]

/-- Translations into the shared model pad each branch to exactly the supplied horizon. -/
def encode (filler : Query k) : (t : SortTree k) → (d : ℕ) → t.height ≤ d → Shared k d
  | .leaf s, d, _ => repeatLeaf filler s.symm d
  | .ask q y z, 0, h => False.elim (by simp [Tree.height] at h)
  | .ask q y z, d+1, h =>
    .game q.val.1 q.val.2 (ne_of_lt q.property)
      (encode filler y d (by simp only [Tree.height] at h; omega))
      (encode filler z d (by simp only [Tree.height] at h; omega))

private def oracleOf (w : Fin n → Bool) : Oracle k := fun r _ =>
  if h : r < n then w ⟨r, h⟩ else false

private theorem oracleOf_first (w : Fin (n+1) → Bool) (q : Query k) :
    oracleOf w 0 q = w 0 := by simp [oracleOf]

private theorem oracleOf_tail (w : Fin (n+1) → Bool) :
    (fun r p => oracleOf (k := k) w (r+1) p) = oracleOf (Fin.tail w) := by
  funext r q
  have he : r+1 < n+1 ↔ r < n := Nat.succ_lt_succ_iff
  by_cases h : r < n
  · simp [oracleOf, h, he.mpr h, Fin.tail]
  · simp [oracleOf, h, mt he.mp h]

private theorem encode_eval (filler : Query k) (t : SortTree k) (s : Order k)
    (h : t.height ≤ n) (w : Fin n → Bool) :
    ((t.eval (oracleOf w)).2).symm = (encode filler t n h).leafGuess w ∧
    lies s (t.eval (oracleOf w)).1 ≤ (encode filler t n h).upsets s.symm w := by
  induction t generalizing n with
  | leaf g => simp [Tree.eval, encode, repeatLeaf_guess]
  | ask q y z hy hz =>
    cases n with
    | zero => simp [Tree.height] at h
    | succ d =>
      have hy' : y.height ≤ d := by simp only [Tree.height] at h; omega
      have hz' : z.height ≤ d := by simp only [Tree.height] at h; omega
      cases hw : w 0
      · have ih := hz hz' (Fin.tail w)
        simp only [encode, Tree.eval, oracleOf_first, oracleOf_tail, hw, Bool.false_eq_true, ite_false,
          lies_cons, Strategy.leafGuess, Strategy.upsets, cost_false]
        exact ⟨ih.1, by have := ih.2; omega⟩
      · have ih := hy hy' (Fin.tail w)
        simp only [encode, Tree.eval, oracleOf_first, oracleOf_tail, hw, ite_true,
          lies_cons, Strategy.leafGuess, Strategy.upsets, cost_true]
        exact ⟨ih.1, by have := ih.2; omega⟩

private theorem query_exists (hk : 2 ≤ k) : Nonempty (Query k) :=
  ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; decide⟩⟩

/-- Exact horizon is equivalent to the at-most budget for two or more players. -/
theorem shared_sortable_iff (hk : 2 ≤ k) (e n : ℕ) : LiarSortable k e n ↔
    ∃ t : SortTree k, t.height ≤ n ∧ Guarantees t e := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨forget t, (forget_height t).le, ?_⟩
    intro s a hs
    obtain ⟨w, hw, hc⟩ := forget_eval t s a
    have hh := ht s.symm w (hc ▸ hs)
    exact congrArg Equiv.symm (hw.trans hh)
  · rintro ⟨t, hn, ht⟩
    obtain ⟨filler⟩ := query_exists hk
    refine ⟨encode filler t n hn, ?_⟩
    intro σ w hσ
    have h := encode_eval filler t σ.symm hn w
    have hh := ht σ.symm (oracleOf w) (h.2.trans (by simpa using hσ))
    rw [hh] at h
    exact h.1.symm

theorem shared_liarNumber_eq (hk : 2 ≤ k) (e : ℕ) : liarNumber k e = N k e := by
  unfold liarNumber N
  congr 1
  ext n
  exact shared_sortable_iff hk e n

private theorem true_output_of_zero_lies (t : SortTree k) (s : Order k) (a : Oracle k)
    (h : lies s (t.eval a).1 = 0) : (t.eval a).2 = t.truthfulOutput s := by
  induction t generalizing a with
  | leaf => rfl
  | ask q y z hy hz =>
    let a' : Oracle k := fun i p => a (i+1) p
    cases ha : a 0 q
    · have hh : lies s (z.eval a').1 + (if false = q.answer s then 0 else 1) = 0 := by
        simpa [Tree.eval, ha, a'] using h
      have ht : q.answer s = false := by cases he : q.answer s <;> simp_all
      have hl : lies s (z.eval a').1 = 0 := by simp [ht] at hh; exact hh
      simp only [Tree.eval, Tree.truthfulOutput, Tree.truthful, ha, ht, Bool.false_eq_true, ite_false]
      exact hz a' hl
    · have hh : lies s (y.eval a').1 + (if true = q.answer s then 0 else 1) = 0 := by
        simpa [Tree.eval, ha, a'] using h
      have ht : q.answer s = true := by cases he : q.answer s <;> simp_all
      have hl : lies s (y.eval a').1 = 0 := by simp [ht] at hh; exact hh
      simp only [Tree.eval, Tree.truthfulOutput, Tree.truthful, ha, ht, ite_true]
      exact hy a' hl

/-- Zero lies is the noiseless comparison decision-tree problem. -/
theorem zero_lies_iff (t : SortTree k) : Guarantees t 0 ↔ Noiseless t := by
  refine ⟨noiseless_of_guarantees, ?_⟩
  intro h s a ha
  exact (true_output_of_zero_lies t s a (Nat.eq_zero_of_le_zero ha)).trans (h s)

theorem shared_sortingNumber_eq (hk : 2 ≤ k) : sortingNumber k = S k := by
  rw [sortingNumber, shared_liarNumber_eq hk]
  unfold N S
  congr 1
  ext d
  exact ⟨fun ⟨t, ht, hs⟩ => ⟨t, ht, (zero_lies_iff t).mp hs⟩,
         fun ⟨t, ht, hs⟩ => ⟨t, ht, (zero_lies_iff t).mpr hs⟩⟩

/-- The universal additive bound stated using the shared exact-horizon definitions. -/
theorem liar_lower (k e : ℕ) (hk : 2 ≤ k) :
    k * e + sortingNumber k ≤ liarNumber k e := by
  rw [shared_sortingNumber_eq hk, shared_liarNumber_eq hk]
  exact MM33LC.liar_lower k e hk

end MM33LC.Bridge
