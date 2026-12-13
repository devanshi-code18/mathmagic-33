import MM33LC.SortCert
import MM33LC.Bridge
import Std.Data.HashMap

/-! # One lie: lazy strategy trees checked on every true order and every lie position

`LTree` is a comparison tree whose subtrees are produced on demand, so a single path can be
evaluated without building the whole tree. `trunc f t` is the ordinary `SortTree` of height
at most `f` that it denotes. `check f t` runs `t` against every rank vector `r` with at most
one flipped answer (at any of the first `f` rounds) and asks for output `r` within `f` rounds.
`liar_one_of_check` turns a successful check into `liarNumber K 1 ≤ f`.

The executable strategy (Ford-Johnson, then re-query the adjacent pairs in decreasing order of
their deletion depth, then an optimal noiseless sort of the remaining extensions, read off a
table of Ferrers-board decision trees) is untrusted: only `check` is evaluated. -/
namespace MM33LC.LiarOne

variable {k : ℕ}

/-- A strategy tree whose subtrees are computed on demand; leaves carry rank vectors. -/
inductive LTree (k : ℕ) where
  | leaf : List ℕ → LTree k
  | ask : Query k → (Unit → LTree k) → (Unit → LTree k) → LTree k

def shift (a : Oracle k) : Oracle k := fun i q => a (i+1) q

/-- Follow the path selected by `a`; `none` if it needs more than `f` rounds. -/
def run : ℕ → LTree k → Oracle k → Option (List ℕ)
  | _, .leaf x, _ => some x
  | 0, .ask _ _ _, _ => none
  | f+1, .ask q y z, a => if a 0 q then run f (y ()) (shift a) else run f (z ()) (shift a)

noncomputable def decode (r : List ℕ) : Order k := pickOrder fun s => SortCert.rankCode s = r

/-- The ordinary tree denoted by a lazy tree, cut at depth `f`. -/
noncomputable def trunc : ℕ → LTree k → SortTree k
  | _, .leaf x => .leaf (decode x)
  | 0, .ask _ _ _ => .leaf (Equiv.refl _)
  | f+1, .ask q y z => .ask q (trunc f (y ())) (trunc f (z ()))

theorem trunc_height : ∀ (f : ℕ) (t : LTree k), (trunc f t).height ≤ f
  | _, .leaf x => by simp [trunc, Tree.height]
  | 0, .ask _ _ _ => by simp [trunc, Tree.height]
  | f+1, .ask q y z => by
    have h1 := trunc_height f (y ())
    have h2 := trunc_height f (z ())
    simp only [trunc, Tree.height]
    omega

theorem eval_ask {α : Type} (q : Query k) (y z : Tree k α) (a : Oracle k) :
    (Tree.ask q y z).eval a =
      ((q, a 0 q) :: ((if a 0 q then y else z).eval (shift a)).1,
        ((if a 0 q then y else z).eval (shift a)).2) := by
  simp only [Tree.eval]
  cases a 0 q <;> rfl

theorem run_trunc : ∀ (f : ℕ) (t : LTree k) (a : Oracle k) (x : List ℕ),
    run f t a = some x → ((trunc f t).eval a).2 = decode x
  | _, .leaf x', a, x, h => by
    simp only [run, Option.some.injEq] at h
    subst h
    simp [trunc, Tree.eval]
  | 0, .ask _ _ _, _, _, h => by simp [run] at h
  | f+1, .ask q y z, a, x, h => by
    simp only [run] at h
    simp only [trunc]
    rw [eval_ask]
    cases hb : a 0 q
    · simp only [hb, Bool.false_eq_true, ite_false] at h ⊢
      exact run_trunc f (z ()) (shift a) x h
    · simp only [hb, ite_true] at h ⊢
      exact run_trunc f (y ()) (shift a) x h

/-! ## Single-lie oracles -/

/-- Truthful for `σ`, except that the answer in round `p` (if any) is flipped. -/
def flipO (σ : Order k) (p : Option ℕ) : Oracle k :=
  fun i q => if p = some i then !(q.answer σ) else q.answer σ

def opred : Option ℕ → Option ℕ
  | none => none
  | some 0 => none
  | some (j+1) => some j

theorem shift_flipO (σ : Order k) (p : Option ℕ) : shift (flipO σ p) = flipO σ (opred p) := by
  funext i q
  rcases p with _ | _ | j <;> simp [shift, flipO, opred]

theorem eval_of_no_lies {α : Type} (σ : Order k) (t : Tree k α) :
    ∀ a : Oracle k, lies σ (t.eval a).1 = 0 → t.eval a = t.eval (flipO σ none) := by
  induction t with
  | leaf x => intro a _; rfl
  | ask q y z hy hz =>
    intro a h
    rw [eval_ask, lies_cons] at h
    rw [eval_ask, eval_ask]
    have hb : a 0 q = q.answer σ := by
      by_contra hne
      rw [if_neg hne] at h
      omega
    rw [if_pos hb] at h
    have h0 : flipO σ none 0 q = q.answer σ := by simp [flipO]
    have hs : shift (flipO σ none) = flipO σ none := by rw [shift_flipO]; rfl
    rw [h0, hs, hb]
    rw [hb] at h
    cases hq : q.answer σ
    · simp only [hq, Bool.false_eq_true, ite_false] at h ⊢
      rw [hz (shift a) h]
    · simp only [hq, ite_true] at h ⊢
      rw [hy (shift a) h]

/-- Any oracle with at most one lie on the realized path agrees there with a single-lie oracle
whose lie (if any) falls within the tree height. -/
theorem exists_flip {α : Type} (σ : Order k) (t : Tree k α) :
    ∀ a : Oracle k, lies σ (t.eval a).1 ≤ 1 →
      ∃ p, (p = none ∨ ∃ j, p = some j ∧ j < t.height) ∧ t.eval a = t.eval (flipO σ p) := by
  induction t with
  | leaf x => intro a _; exact ⟨none, Or.inl rfl, rfl⟩
  | ask q y z hy hz =>
    intro a h
    rw [eval_ask, lies_cons] at h
    by_cases hb : a 0 q = q.answer σ
    · rw [if_pos hb] at h
      -- truthful first answer: recurse with the lie position shifted by one
      have key : ∀ (t' : Tree k α), t'.height ≤ max y.height z.height →
          (∀ a', lies σ (t'.eval a').1 ≤ 1 → ∃ p, (p = none ∨ ∃ j, p = some j ∧ j < t'.height) ∧
            t'.eval a' = t'.eval (flipO σ p)) →
          (if a 0 q then y else z) = t' → lies σ (t'.eval (shift a)).1 ≤ 1 →
          ∃ p, (p = none ∨ ∃ j, p = some j ∧ j < (Tree.ask q y z).height) ∧
            (Tree.ask q y z).eval a = (Tree.ask q y z).eval (flipO σ p) := by
        intro t' hht ih ht hl
        obtain ⟨p', hp', he⟩ := ih (shift a) hl
        refine ⟨p'.map Nat.succ, ?_, ?_⟩
        · rcases hp' with rfl | ⟨j, rfl, hj⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨j+1, rfl, ?_⟩
            simp only [Tree.height]
            omega
        · have h0 : flipO σ (p'.map Nat.succ) 0 q = q.answer σ := by
            rcases p' with _ | j <;> simp [flipO]
          have hs : shift (flipO σ (p'.map Nat.succ)) = flipO σ p' := by
            rw [shift_flipO]
            rcases p' with _ | j <;> rfl
          rw [eval_ask, eval_ask, h0, hs, ← hb, ht, he]
      cases hq : a 0 q
      · simp only [hq, Bool.false_eq_true, ite_false] at h
        exact key z (le_max_right _ _) hz (by simp [hq]) h
      · simp only [hq, ite_true] at h
        exact key y (le_max_left _ _) hy (by simp [hq]) h
    · rw [if_neg hb] at h
      -- the first answer is the lie: the rest is truthful
      have hl : lies σ ((if a 0 q then y else z).eval (shift a)).1 = 0 := by omega
      refine ⟨some 0, Or.inr ⟨0, rfl, by simp [Tree.height]⟩, ?_⟩
      have h0 : flipO σ (some 0) 0 q = a 0 q := by
        simp only [flipO, if_true]
        cases ha : a 0 q <;> cases hq : q.answer σ <;> simp_all
      have hs : shift (flipO σ (some 0)) = flipO σ none := by rw [shift_flipO]; rfl
      rw [eval_ask, eval_ask, h0, hs]
      cases ha : a 0 q
      · simp only [ha, Bool.false_eq_true, ite_false] at hl ⊢
        rw [eval_of_no_lies σ z (shift a) hl]
      · simp only [ha, ite_true] at hl ⊢
        rw [eval_of_no_lies σ y (shift a) hl]

/-! ## Rank vectors (restated: the `SortCert` versions are private) -/

theorem rankCode_injective : Function.Injective (@SortCert.rankCode k) := by
  intro s u h
  have hh : s.symm = u.symm := by
    apply Equiv.ext
    intro p
    apply Fin.ext
    have hp := congrArg (fun r : List ℕ => r[p.val]?) h
    simpa [SortCert.rankCode, p.isLt] using hp
  exact congrArg Equiv.symm hh

theorem rankCode_mem (s : Order k) : SortCert.rankCode s ∈ SortCert.allRanks k := by
  rw [SortCert.allRanks, List.mem_permutations']
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_range)).mpr
  · intro a
    simp only [SortCert.rankCode, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact (s.symm p).isLt
    · intro h
      exact ⟨s ⟨a,h⟩, by simp⟩
  · rw [SortCert.rankCode, List.nodup_ofFn]
    exact fun a b h => s.symm.injective (Fin.ext h)

theorem value_rankCode (q : Query k) (s : Order k) :
    SortCert.value q (SortCert.rankCode s) = q.answer s := by
  unfold SortCert.value SortCert.rankCode Query.answer
  have ha := q.val.1.isLt
  have hb := q.val.2.isLt
  simp [List.getD, Fin.lt_def, ha, hb, -Fin.val_fin_lt]

theorem decode_rankCode (σ : Order k) : decode (SortCert.rankCode σ) = σ :=
  rankCode_injective (pickOrder_mem (c := fun s => SortCert.rankCode s = SortCert.rankCode σ) ⟨σ, rfl⟩)

/-! ## The finite check and its soundness -/

/-- Executable single-lie oracle on a rank vector. -/
def flipR (r : List ℕ) (p : Option ℕ) : Oracle k :=
  fun i q => if p = some i then !(SortCert.value q r) else SortCert.value q r

theorem flipR_rankCode (σ : Order k) (p : Option ℕ) :
    flipR (SortCert.rankCode σ) p = flipO σ p := by
  funext i q
  simp [flipR, flipO, value_rankCode]

def options (f : ℕ) : List (Option ℕ) := none :: (List.range f).map some

/-- Every rank vector in `rs`, every lie position: output that vector within `f` rounds. -/
def checkOn (f : ℕ) (t : LTree k) (rs : List (List ℕ)) : Bool :=
  rs.all fun r => (options f).all fun p => run f t (flipR r p) == some r

def check (f : ℕ) (t : LTree k) : Bool := checkOn f t (SortCert.allRanks k)

theorem guarantees_of_check {f : ℕ} {t : LTree k} (hc : check f t = true) :
    Guarantees (trunc f t) 1 := by
  intro σ a h
  obtain ⟨p, hp, he⟩ := exists_flip σ (trunc f t) a h
  rw [he]
  have hmem : p ∈ options f := by
    rcases hp with rfl | ⟨j, rfl, hj⟩
    · simp [options]
    · have := trunc_height f t
      simp [options]
      omega
  have hr := (List.all_eq_true.mp ((List.all_eq_true.mp hc) _ (rankCode_mem σ))) p hmem
  rw [flipR_rankCode, beq_iff_eq] at hr
  rw [run_trunc f t (flipO σ p) _ hr, decode_rankCode]

/-- A successful check bounds the one-lie liar number. -/
theorem liar_one_of_check {n f : ℕ} {t : LTree (n+2)} (hc : check f t = true) :
    NoisyTournament.liarNumber (n+2) 1 ≤ f := by
  rw [Bridge.shared_liarNumber_eq (by omega)]
  exact N_le (trunc_height f t) (guarantees_of_check hc)

/-- Splitting the rank vectors by the rank of player 0 (for parallel evaluation). -/
def chunk (k i : ℕ) : List (List ℕ) := (SortCert.allRanks k).filter fun r => r.head? == some i

theorem check_of_chunks {f : ℕ} {t : LTree k} (hk : 0 < k)
    (h : ∀ i < k, checkOn f t (chunk k i) = true) : check f t = true := by
  unfold check checkOn
  rw [List.all_eq_true]
  intro r hr
  have hl : r.length = k := by
    rw [SortCert.allRanks, List.mem_permutations'] at hr
    simpa using hr.length_eq
  have hmem : ∀ x ∈ r, x < k := by
    intro x hx
    rw [SortCert.allRanks, List.mem_permutations'] at hr
    simpa using hr.mem_iff.mp hx
  cases r with
  | nil =>
    simp at hl
    omega
  | cons x rest =>
    have hx : x < k := hmem x (by simp)
    have hc := h x hx
    unfold checkOn chunk at hc
    rw [List.all_eq_true] at hc
    exact hc (x :: rest) (List.mem_filter.mpr ⟨hr, by simp⟩)

end MM33LC.LiarOne
