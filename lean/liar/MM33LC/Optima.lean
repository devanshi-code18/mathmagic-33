import MM33LC.LowerBound

namespace MM33LC

variable {k : ℕ}

private def survey (finish : List (Reply k) → Order k) : List (Query k) → List (Reply k) → SortTree k
  | [], past => .leaf (finish past)
  | q :: qs, past => .ask q (survey finish qs (past ++ [(q,true)]))
                              (survey finish qs (past ++ [(q,false)]))

private theorem survey_eval (finish : List (Reply k) → Order k) (qs : List (Query k))
    (past : List (Reply k)) (a : Oracle k) :
    let res := (survey finish qs past).eval a
    res.1.map Prod.fst = qs ∧ res.2 = finish (past ++ res.1) := by
  induction qs generalizing past a with
  | nil => simp [survey, Tree.eval]
  | cons q qs ih =>
    cases h : a 0 q <;>
      simpa [survey, Tree.eval, h, List.append_assoc] using
        ih (past ++ [(q, a 0 q)]) (fun i p => a (i+1) p)

private theorem disagree_count (q : Query k) {s u : Order k} (h : q.answer s ≠ q.answer u)
    (r : List (Reply k)) : (r.map Prod.fst).count q ≤ lies s r + lies u r := by
  induction r with
  | nil => simp
  | cons a r ih =>
    obtain ⟨p,b⟩ := a
    simp only [List.map_cons, lies_cons]
    by_cases hp : p = q
    · subst p
      rw [List.count_cons_self]
      by_cases hs : b = q.answer s
      · have hu : b ≠ q.answer u := hs ▸ h
        rw [ite_eq_left hs, ite_eq_right hu]
        omega
      · rw [ite_eq_right hs]
        split <;> omega
    · rw [List.count_cons_of_ne hp]
      split <;> split <;> omega

private noncomputable def redundantQueries (k e : ℕ) : List (Query k) :=
  (Finset.univ : Finset (Query k)).toList.flatMap fun q => List.replicate (2*e+1) q

private theorem redundant_count (e : ℕ) (q : Query k) : 2*e+1 ≤ (redundantQueries k e).count q := by
  have hmem : q ∈ (Finset.univ : Finset (Query k)).toList := by simp
  have hsub : (List.replicate (2*e+1) q).Sublist (redundantQueries k e) :=
    List.sublist_flatten_of_mem (List.mem_map_of_mem hmem)
  simpa only [List.count_replicate_self] using hsub.count_le q

/-- Exhaustively repeat each comparison `2e+1` times; at most one order is admissible. -/
theorem exists_guaranteed_tree (k e : ℕ) : ∃ t : SortTree k, Guarantees t e := by
  let finish := fun r : List (Reply k) => pickOrder (fun u => lies u r ≤ e)
  let t := survey finish (redundantQueries k e) []
  refine ⟨t, ?_⟩
  intro s a hs
  let r := (t.eval a).1
  have hx : r.map Prod.fst = redundantQueries k e ∧ (t.eval a).2 = finish r := by
    simpa [t] using survey_eval finish (redundantQueries k e) [] a
  rw [hx.2]
  have hu : lies (finish r) r ≤ e := pickOrder_mem (c := fun u => lies u r ≤ e) ⟨s, hs⟩
  apply Query.ext_order
  intro q
  by_contra! h
  have hg := disagree_count q h r
  rw [hx.1] at hg
  have hc := redundant_count e q
  change lies s r ≤ e at hs
  omega

/-- Least worst-case number of matches that always sorts with at most `e` lies. -/
noncomputable def N (k e : ℕ) : ℕ := sInf {d | ∃ t : SortTree k, t.height ≤ d ∧ Guarantees t e}

theorem N_le {t : SortTree k} {d e : ℕ} (ht : t.height ≤ d) (hs : Guarantees t e) : N k e ≤ d :=
  Nat.sInf_le ⟨t, ht, hs⟩

theorem N_attained (k e : ℕ) : ∃ t : SortTree k, t.height ≤ N k e ∧ Guarantees t e := by
  obtain ⟨t, ht⟩ := exists_guaranteed_tree k e
  exact Nat.sInf_mem (s := {d | ∃ t : SortTree k, t.height ≤ d ∧ Guarantees t e})
    ⟨t.height, t, le_rfl, ht⟩

theorem S_attained (k : ℕ) : ∃ t : SortTree k, t.height ≤ S k ∧ Noiseless t := by
  obtain ⟨t, ht⟩ := exists_guaranteed_tree k 0
  exact Nat.sInf_mem (s := {d | ∃ t : SortTree k, t.height ≤ d ∧ Noiseless t})
    ⟨t.height, t, le_rfl, noiseless_of_guarantees ht⟩

/-- Universal additive lower bound for liar sorting, valid for every `k ≥ 2` and `e`. -/
theorem liar_lower (k e : ℕ) (hk : 2 ≤ k) : k * e + S k ≤ N k e := by
  obtain ⟨t, ht, hs⟩ := N_attained k e
  exact (liar_tree_lower hk hs).trans ht

end MM33LC
