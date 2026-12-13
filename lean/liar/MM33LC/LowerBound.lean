import MM33LC.Compression

namespace MM33LC

namespace Tree
variable {k : ℕ} {α : Type}

theorem eval_length_le (t : Tree k α) (a : Oracle k) : (t.eval a).1.length ≤ t.height := by
  induction t generalizing a with
  | leaf => simp [eval, height]
  | ask q y z ihy ihz =>
    cases h : a 0 q
    · have hz := ihz (fun i p => a (i+1) p)
      simpa [eval, height, h] using Or.inr (a := (z.eval (fun i p => a (i+1) p)).1.length ≤ y.height) hz
    · have hy := ihy (fun i p => a (i+1) p)
      simpa [eval, height, h] using Or.inl (b := (y.eval (fun i p => a (i+1) p)).1.length ≤ z.height) hy

def mixed (s u : Order k) : ℕ → Oracle k
  | 0 => truthful u
  | n + 1 => fun r q => match r with
    | 0 => q.answer s
    | r + 1 => mixed s u n r q

theorem eval_mixed_ask (s u : Order k) (n : ℕ) (q : Query k) (y z : Tree k α) :
    (Tree.ask q y z).eval (mixed s u (n+1)) =
      let b := q.answer s
      let res := (if b then y else z).eval (mixed s u n)
      ((q, b) :: res.1, res.2) := by
  cases h : q.answer s <;> simp [eval, mixed, h]

end Tree

variable {k : ℕ}

@[simp] theorem lies_nil (s : Order k) : lies s [] = 0 := rfl

@[simp] theorem lies_cons (s : Order k) (q : Query k) (b : Bool) (r : List (Reply k)) :
    lies s ((q,b) :: r) = lies s r + (if b = q.answer s then 0 else 1) := by
  by_cases hb : b = q.answer s <;> simp [lies, hb, Nat.add_comm]

theorem lies_le_length (s : Order k) (r : List (Reply k)) : lies s r ≤ r.length := by
  induction r with
  | nil => simp
  | cons a r ih =>
    obtain ⟨q,b⟩ := a
    rw [lies_cons, List.length_cons]
    split <;> omega

theorem lies_truthful {α : Type} (s : Order k) (t : Tree k α) :
    lies s (t.eval (Tree.truthful s)).1 = 0 := by
  induction t with
  | leaf => simp [Tree.eval]
  | ask q y z ihy ihz =>
    cases h : q.answer s
    · simp [Tree.eval, Tree.truthful, h]
      exact ihz
    · simp [Tree.eval, Tree.truthful, h]
      exact ihy

theorem lies_mixed {α : Type} (s u : Order k) (n : ℕ) (t : Tree k α) :
    lies s (t.eval (Tree.mixed s u n)).1 ≤ t.height - n ∧
    lies u (t.eval (Tree.mixed s u n)).1 =
      (Tree.prefixQueries s n t).countP (fun q => q.answer s != q.answer u) := by
  induction n generalizing t with
  | zero =>
    refine ⟨?_, ?_⟩
    · simpa [Tree.mixed] using
        (lies_le_length s (t.eval (Tree.truthful u)).1).trans (t.eval_length_le _)
    · simp [Tree.mixed, Tree.prefixQueries, lies_truthful]
  | succ n ih =>
    cases t with
    | leaf => simp [Tree.eval, Tree.height, Tree.prefixQueries]
    | ask q y z =>
      let child := if q.answer s then y else z
      have hc : child.height ≤ max y.height z.height := by
        dsimp [child]
        split
        · exact le_max_left _ _
        · exact le_max_right _ _
      have h := ih child
      rw [Tree.eval_mixed_ask, Tree.prefixQueries]
      change (lies s ((q,q.answer s) :: (child.eval (Tree.mixed s u n)).1) ≤ _) ∧ _
      constructor
      · simpa [Tree.height] using h.1.trans (Nat.sub_le_sub_right hc n)
      · have he : (if q.answer s then Tree.prefixQueries s n y else Tree.prefixQueries s n z) =
            Tree.prefixQueries s n child := by cases hb : q.answer s <;> simp [child, hb]
        rw [he]
        change lies u ((q,q.answer s) :: (child.eval (Tree.mixed s u n)).1) =
          (q :: (Tree.prefixQueries s n child)).countP _
        rw [lies_cons, h.2, List.countP_cons]
        by_cases hq : q.answer s = q.answer u <;> simp [hq, Nat.add_comm]

theorem noiseless_of_guarantees {t : SortTree k} {e : ℕ} (h : Guarantees t e) : Noiseless t := by
  intro s
  exact h s _ (by simp [lies_truthful])

theorem prefix_identifies_of_guarantees {t : SortTree k} {e n : ℕ}
    (h : Guarantees t e) (hn : t.height - n ≤ e) : Identifies n t (fun _ => True) := by
  intro s u _ _ hagree
  have hm := lies_mixed s u n t
  have he : (Tree.prefixQueries s n t).countP (fun q => q.answer s != q.answer u) = 0 := by
    rw [List.countP_eq_zero]
    intro q hq
    simp [hagree q hq]
  have hs := h s _ (hm.1.trans hn)
  have hu := h u (Tree.mixed s u n) (by rw [hm.2, he]; exact Nat.zero_le _)
  exact hu.symm.trans hs

private theorem count_adj_le_len (s : Order (k+1)) (i : Fin k) {t : SortTree (k+1)} {e n : ℕ}
    (h : Guarantees t e) (hn : t.height - n ≤ e) :
    e + 1 ≤ (Tree.prefixQueries s n t).count (adjacent s i) := by
  have hm := lies_mixed s (swapped s i) n t
  have hs := h s _ (hm.1.trans hn)
  by_contra! hf
  have hu := h (swapped s i) (Tree.mixed s (swapped s i) n) (by
    rw [hm.2]
    simp only [answer_diff]
    have hc : (Tree.prefixQueries s n t).countP (fun q => decide (q = adjacent s i)) =
        (Tree.prefixQueries s n t).count (adjacent s i) := by
      rw [List.count_eq_countP]
      apply List.countP_congr
      intro q _
      simp only [decide_eq_true_eq, beq_iff_eq]
    rw [hc]
    omega)
  exact swapped_ne s i (hu.symm.trans hs)

/-- At least `e+1` copies of each distinguished query force `|A|*e` repeats. -/
private theorem copies_card_bound {β : Type} [DecidableEq β] [BEq β] [LawfulBEq β]
    (xs : List β) (A : Finset β) (e : ℕ)
    (h : ∀ q ∈ A, e + 1 ≤ xs.count q) : xs.toFinset.card + A.card * e ≤ xs.length := by
  have hsub : A ⊆ xs.toFinset := by
    intro p hp
    have hh := h p hp
    simpa using (show 0 < xs.count p by omega)
  calc
    xs.toFinset.card + A.card * e =
        ∑ q ∈ xs.toFinset, (1 + if q ∈ A then e else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
          simp [Nat.mul_comm]
    _ ≤ ∑ q ∈ xs.toFinset, xs.count q := by
      apply Finset.sum_le_sum
      intro q hq
      split
      · have hh := h q (by assumption); omega
      · have hh : 0 < xs.count q := by simpa using hq
        omega
    _ = xs.length := by
      have hc (a : β) : (xs : Multiset β).count a = xs.count a := by
        rw [Multiset.count, Multiset.coe_countP, List.count_eq_countP]
        apply List.countP_congr
        intro b _
        simp only [decide_eq_true_eq, beq_iff_eq]
        exact eq_comm
      simpa only [List.toFinset_coe, hc, Multiset.coe_card] using
        Multiset.toFinset_sum_count_eq (xs : Multiset β)

/-- Worst-case depth of a noiseless comparison sorting tree. -/
noncomputable def S (k : ℕ) : ℕ := sInf {d | ∃ t : SortTree k, t.height ≤ d ∧ Noiseless t}

/-- A single noiseless sorting tree upper bounds the optimal depth. -/
theorem S_le {t : SortTree k} {d : ℕ} (ht : t.height ≤ d) (hs : Noiseless t) : S k ≤ d :=
  Nat.sInf_le ⟨t, ht, hs⟩

/-- Strategy-level lower bound; arbitrary at-most-depth trees need no padding in this proof. -/
theorem liar_tree_lower {k : ℕ} (hk : 2 ≤ k) {t : SortTree k} {e : ℕ}
    (h : Guarantees t e) : k * e + S k ≤ t.height := by
  cases k with
  | zero => omega
  | succ k =>
    have hk' : 0 < k := by omega
    let n := t.height - e
    have hn : t.height - n ≤ e := by dsimp [n]; omega
    have counts := fun (s : Order (k+1)) (i : Fin k) => count_adj_le_len s i h hn
    have en : e ≤ t.height := by
      by_contra! hh
      have hh' : n = 0 := by dsimp [n]; omega
      have hc := counts (Equiv.refl _) ⟨0,hk'⟩
      simp [hh', Tree.prefixQueries] at hc
    let c := compress n t (fun _ => True)
    have hcorrect : Noiseless c := fun s =>
      compress_correct (prefix_identifies_of_guarantees h hn) (s := s) trivial
    have hheight : c.height ≤ n - k * e := by
      apply compress_height ⟨Equiv.refl _, trivial⟩
      intro s _
      let A := Finset.univ.image (adjacent s)
      have hA : A.card = k := by
        rw [Finset.card_image_of_injective _ (adjacent_injective s)]
        simp
      have hb := copies_card_bound (Tree.prefixQueries s n t) A e (by
        intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact counts s i)
      rw [hA] at hb
      have hl := Tree.prefix_length_le s n t
      omega
    have hS := S_le hheight hcorrect
    have hke : k * e ≤ n := by
      let s : Order (k+1) := Equiv.refl _
      let A := Finset.univ.image (adjacent s)
      have hA : A.card = k := by
        rw [Finset.card_image_of_injective _ (adjacent_injective s)]; simp
      have hb := copies_card_bound (Tree.prefixQueries s n t) A e (by
        intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact counts s i)
      rw [hA] at hb
      exact (Nat.le_add_left _ _).trans (hb.trans (Tree.prefix_length_le s n t))
    rw [Nat.succ_mul]
    dsimp [n] at *
    omega

end MM33LC
