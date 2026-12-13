import MM33LC.LiarOneStream

/-! # Several lies: lazy strategy trees checked against every set of lie positions

Generalizes `LiarOne`: any oracle with at most `e` lies on the realized path agrees there with
`flipS σ ps`, truthful for `σ` except at the rounds in `ps` (strictly increasing, length ≤ e,
below the tree height). `checkPrefixE` streams the rank vectors with a fixed prefix and runs every
such position set; `liar_of_prefix2_checksE` turns the chunks into `liarNumber K e ≤ f`. -/
namespace MM33LC.LiarOne

variable {k : ℕ}

def flipS (σ : Order k) (ps : List ℕ) : Oracle k :=
  fun i q => if i ∈ ps then !(q.answer σ) else q.answer σ

theorem shift_flipS_succ (σ : Order k) (ps : List ℕ) :
    shift (flipS σ (ps.map Nat.succ)) = flipS σ ps := by
  funext i q
  simp [shift, flipS]

theorem shift_flipS_zero (σ : Order k) (ps : List ℕ) :
    shift (flipS σ (0 :: ps.map Nat.succ)) = flipS σ ps := by
  funext i q
  simp [shift, flipS]

theorem exists_flipS {α : Type} (σ : Order k) (t : Tree k α) :
    ∀ (e : ℕ) (a : Oracle k), lies σ (t.eval a).1 ≤ e →
      ∃ ps : List ℕ, ps.length ≤ e ∧ ps.Pairwise (· < ·) ∧ (∀ x ∈ ps, x < t.height) ∧
        t.eval a = t.eval (flipS σ ps) := by
  induction t with
  | leaf x => intro e a _; exact ⟨[], by simp, List.Pairwise.nil, by simp, rfl⟩
  | ask q y z hy hz =>
    intro e a h
    rw [eval_ask, lies_cons] at h
    by_cases hb : a 0 q = q.answer σ
    · rw [if_pos hb] at h
      have key : ∀ (t' : Tree k α), t'.height ≤ max y.height z.height →
          (∀ e' a', lies σ (t'.eval a').1 ≤ e' → ∃ ps : List ℕ, ps.length ≤ e' ∧
            ps.Pairwise (· < ·) ∧ (∀ x ∈ ps, x < t'.height) ∧ t'.eval a' = t'.eval (flipS σ ps)) →
          (if a 0 q then y else z) = t' → lies σ (t'.eval (shift a)).1 ≤ e →
          ∃ ps : List ℕ, ps.length ≤ e ∧ ps.Pairwise (· < ·) ∧
            (∀ x ∈ ps, x < (Tree.ask q y z).height) ∧
            (Tree.ask q y z).eval a = (Tree.ask q y z).eval (flipS σ ps) := by
        intro t' hht ih ht hl
        obtain ⟨ps, hlen, hsort, hlt, he⟩ := ih e (shift a) hl
        refine ⟨ps.map Nat.succ, by simpa using hlen, ?_, ?_, ?_⟩
        · exact List.pairwise_map.mpr (hsort.imp (fun h => Nat.succ_lt_succ h))
        · intro x hx
          rw [List.mem_map] at hx
          obtain ⟨y', hy', rfl⟩ := hx
          have := hlt y' hy'
          simp only [Tree.height]
          omega
        · have h0 : flipS σ (ps.map Nat.succ) 0 q = q.answer σ := by simp [flipS]
          rw [eval_ask, eval_ask, h0, shift_flipS_succ, ← hb, ht, he]
      cases hq : a 0 q
      · simp only [hq, Bool.false_eq_true, ite_false] at h
        exact key z (le_max_right _ _) hz (by simp [hq]) h
      · simp only [hq, ite_true] at h
        exact key y (le_max_left _ _) hy (by simp [hq]) h
    · rw [if_neg hb] at h
      have he1 : 1 ≤ e := by omega
      have key : ∀ (t' : Tree k α), t'.height ≤ max y.height z.height →
          (∀ e' a', lies σ (t'.eval a').1 ≤ e' → ∃ ps : List ℕ, ps.length ≤ e' ∧
            ps.Pairwise (· < ·) ∧ (∀ x ∈ ps, x < t'.height) ∧ t'.eval a' = t'.eval (flipS σ ps)) →
          (if a 0 q then y else z) = t' → lies σ (t'.eval (shift a)).1 ≤ e - 1 →
          ∃ ps : List ℕ, ps.length ≤ e ∧ ps.Pairwise (· < ·) ∧
            (∀ x ∈ ps, x < (Tree.ask q y z).height) ∧
            (Tree.ask q y z).eval a = (Tree.ask q y z).eval (flipS σ ps) := by
        intro t' hht ih ht hl
        obtain ⟨ps, hlen, hsort, hlt, he⟩ := ih (e - 1) (shift a) hl
        refine ⟨0 :: ps.map Nat.succ, by simp; omega, ?_, ?_, ?_⟩
        · refine List.Pairwise.cons ?_ (List.pairwise_map.mpr (hsort.imp (fun h => Nat.succ_lt_succ h)))
          intro x hx
          rw [List.mem_map] at hx
          obtain ⟨y', _, rfl⟩ := hx
          exact Nat.succ_pos _
        · intro x hx
          simp only [List.mem_cons, List.mem_map] at hx
          rcases hx with rfl | ⟨y', hy', rfl⟩
          · simp [Tree.height]
          · have := hlt y' hy'
            simp only [Tree.height]
            omega
        · have h0 : flipS σ (0 :: ps.map Nat.succ) 0 q = a 0 q := by
            simp only [flipS, List.mem_cons, true_or, if_true]
            cases ha : a 0 q <;> cases hq : q.answer σ <;> simp_all
          rw [eval_ask, eval_ask, h0, shift_flipS_zero, ht, he]
      cases hq : a 0 q
      · simp only [hq, Bool.false_eq_true, ite_false] at h
        exact key z (le_max_right _ _) hz (by simp [hq]) (by omega)
      · simp only [hq, ite_true] at h
        exact key y (le_max_left _ _) hy (by simp [hq]) (by omega)

/-! ## Position sets and the check -/

/-- All strictly increasing lists of length ≤ e with entries in [lo, f). -/
def posSets : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | e+1, lo, f => [] :: ((List.range (f - lo)).flatMap fun d => (posSets e (lo + d + 1) f).map ((lo + d) :: ·))

theorem mem_posSets : ∀ (e lo f : ℕ) (ps : List ℕ), ps.length ≤ e → ps.Pairwise (· < ·) →
    (∀ x ∈ ps, lo ≤ x ∧ x < f) → ps ∈ posSets e lo f
  | 0, lo, f, ps, hl, _, _ => by
    have : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [posSets, this]
  | e+1, lo, f, [], _, _, _ => by simp [posSets]
  | e+1, lo, f, x :: ps, hl, hs, hb => by
    simp only [posSets, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
    right
    have hx := hb x (by simp)
    refine ⟨x - lo, by omega, ps, ?_, by congr 1; omega⟩
    apply mem_posSets e (lo + (x - lo) + 1) f ps (by simp at hl; omega) (List.pairwise_cons.mp hs).2
    intro y hy
    have h1 := (List.pairwise_cons.mp hs).1 y hy
    have h2 := hb y (by simp [hy])
    omega

def flipRS (r : List ℕ) (ps : List ℕ) : Oracle k :=
  fun i q => if i ∈ ps then !(SortCert.value q r) else SortCert.value q r

theorem flipRS_rankCode (σ : Order k) (ps : List ℕ) :
    flipRS (SortCert.rankCode σ) ps = flipS σ ps := by
  funext i q
  simp [flipRS, flipS, value_rankCode]

/-- Every rank vector with the given prefix, every lie set of size ≤ e within f rounds. -/
def checkPrefixE (e f : ℕ) (t : LTree k) (pre : List ℕ) : Bool :=
  allArr (fun r => (posSets e 0 f).all fun ps => run f t (flipRS r ps) == some r) k
    ((List.range k).filter (· ∉ pre)) pre

theorem guarantees_of_runsE {e f : ℕ} {t : LTree k}
    (h : ∀ σ : Order k, ∀ ps ∈ posSets e 0 f,
      run f t (flipRS (SortCert.rankCode σ) ps) = some (SortCert.rankCode σ)) :
    Guarantees (trunc f t) e := by
  intro σ a hl
  obtain ⟨ps, hlen, hsort, hlt, he⟩ := exists_flipS σ (trunc f t) e a hl
  rw [he]
  have hmem : ps ∈ posSets e 0 f := by
    apply mem_posSets e 0 f ps hlen hsort
    intro x hx
    have := hlt x hx
    have := trunc_height f t
    omega
  have hr := h σ ps hmem
  rw [flipRS_rankCode] at hr
  rw [run_trunc f t (flipS σ ps) _ hr, decode_rankCode]

/-- Checks split by the ranks of players 0 and 1 bound the e-lie liar number. -/
theorem liar_of_prefix2_checksE {n e f : ℕ} {t : LTree (n+2)}
    (hc : ∀ a < n+2, ∀ b < n+2, a ≠ b → checkPrefixE e f t [a, b] = true) :
    NoisyTournament.liarNumber (n+2) e ≤ f := by
  rw [Bridge.shared_liarNumber_eq (by omega)]
  refine N_le (trunc_height f t) (guarantees_of_runsE ?_)
  intro σ ps hp
  have hmem := rankCode_mem σ
  rw [SortCert.allRanks, List.mem_permutations'] at hmem
  obtain ⟨a, b, l, hal⟩ : ∃ a b l, SortCert.rankCode σ = a :: b :: l := by
    have hlen := hmem.length_eq
    simp only [List.length_range] at hlen
    match h : SortCert.rankCode σ with
    | [] => rw [h] at hlen; simp at hlen
    | [_] => rw [h] at hlen; simp at hlen
    | a :: b :: l => exact ⟨a, b, l, rfl⟩
  rw [hal] at hmem ⊢
  have ha : a < n+2 := by simpa using hmem.subset (List.mem_cons_self)
  have hb : b < n+2 := by simpa using hmem.subset (by simp : b ∈ a :: b :: l)
  have hab : a ≠ b := by
    have hnd := hmem.nodup_iff.mpr List.nodup_range
    intro h
    subst h
    simp at hnd
  have hperm : l.Perm ((List.range (n+2)).filter (· ∉ [a, b])) :=
    perm_rest (pre := [a, b]) (by simpa using hmem)
  have hlen : ((List.range (n+2)).filter (· ∉ [a, b])).length ≤ n+2 :=
    (List.length_filter_le _ _).trans (by simp)
  have h1 := allArr_sound _ (n+2) l _ [a, b] hperm hlen (hc a ha b hb hab)
  simp only [List.cons_append, List.nil_append, List.all_eq_true] at h1
  have := h1 ps hp
  simpa using this

end MM33LC.LiarOne
