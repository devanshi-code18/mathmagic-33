import MM33LC.LiarOne

namespace MM33LC.LiarOne

/-! ## Streaming enumeration of rank vectors (no materialized list) -/

/-- Test `test (pre ++ l)` for every arrangement `l` of `rem` (fuel bounds the length). -/
def allArr (test : List ℕ → Bool) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, pre => test pre
  | f+1, rem, pre =>
    match rem with
    | [] => test pre
    | _ :: _ => rem.all fun x => allArr test f (rem.erase x) (pre ++ [x])

theorem allArr_sound (test : List ℕ → Bool) :
    ∀ (f : ℕ) (l rem pre : List ℕ), l.Perm rem → rem.length ≤ f →
      allArr test f rem pre = true → test (pre ++ l) = true := by
  intro f
  induction f with
  | zero =>
    intro l rem pre hp hlen h
    have hr : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    have hl : l = [] := List.Perm.eq_nil hp
    subst hl
    simpa [allArr] using h
  | succ f ih =>
    intro l rem pre hp hlen h
    cases l with
    | nil =>
      have hr : rem = [] := (List.Perm.nil_eq hp).symm
      subst hr
      simpa [allArr] using h
    | cons x l =>
      have hx : x ∈ rem := hp.subset (by simp)
      cases rem with
      | nil => simp at hx
      | cons y ys =>
        simp only [allArr, List.all_eq_true] at h
        have h' := h x hx
        have hp' : l.Perm ((y :: ys).erase x) := (hp.trans (List.perm_cons_erase hx)).cons_inv
        have hlen' : ((y :: ys).erase x).length ≤ f := by
          rw [List.length_erase_of_mem hx]
          simp at hlen ⊢
          omega
        have := ih l _ _ hp' hlen' h'
        simpa using this

/-- The same check as `check`, streaming over arrangements with a fixed prefix of ranks. -/
def checkPrefix (f : ℕ) (t : LTree k) (pre : List ℕ) : Bool :=
  allArr (fun r => (options f).all fun p => run f t (flipR r p) == some r) k
    ((List.range k).filter (· ∉ pre)) pre

theorem perm_rest {k : ℕ} {pre l : List ℕ} (hr : (pre ++ l).Perm (List.range k)) :
    l.Perm ((List.range k).filter (· ∉ pre)) := by
  have hnd : (pre ++ l).Nodup := hr.nodup_iff.mpr List.nodup_range
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mp hnd).2.1
    (List.nodup_range.filter _)).mpr
  intro x
  rw [List.mem_filter]
  constructor
  · intro hx
    have hxr : x ∈ List.range k := hr.subset (List.mem_append_right _ hx)
    refine ⟨hxr, ?_⟩
    have hdis := (List.nodup_append.mp hnd).2.2
    simp only [decide_eq_true_eq]
    intro hp
    exact hdis x hp x hx rfl
  · rintro ⟨hxr, hxp⟩
    simp only [decide_eq_true_eq] at hxp
    have := hr.symm.subset hxr
    rcases List.mem_append.mp this with h | h
    · exact absurd h hxp
    · exact h

/-- Soundness from all single-lie runs. -/
theorem guarantees_of_runs {f : ℕ} {t : LTree k}
    (h : ∀ σ : Order k, ∀ p ∈ options f,
      run f t (flipR (SortCert.rankCode σ) p) = some (SortCert.rankCode σ)) :
    Guarantees (trunc f t) 1 := by
  intro σ a hl
  obtain ⟨p, hp, he⟩ := exists_flip σ (trunc f t) a hl
  rw [he]
  have hmem : p ∈ options f := by
    rcases hp with rfl | ⟨j, rfl, hj⟩
    · simp [options]
    · have := trunc_height f t
      simp [options]
      omega
  have hr := h σ p hmem
  rw [flipR_rankCode] at hr
  rw [run_trunc f t (flipO σ p) _ hr, decode_rankCode]

/-- Checks split by the rank of player 0, each streaming over the remaining ranks. -/
theorem liar_one_of_prefix_checks {n f : ℕ} {t : LTree (n+2)}
    (hc : ∀ a < n+2, checkPrefix f t [a] = true) :
    NoisyTournament.liarNumber (n+2) 1 ≤ f := by
  rw [Bridge.shared_liarNumber_eq (by omega)]
  refine N_le (trunc_height f t) (guarantees_of_runs ?_)
  intro σ p hp
  have hmem := rankCode_mem σ
  rw [SortCert.allRanks, List.mem_permutations'] at hmem
  obtain ⟨a, l, hal⟩ : ∃ a l, SortCert.rankCode σ = a :: l := by
    cases h : SortCert.rankCode σ with
    | nil => rw [h] at hmem; simpa using hmem.length_eq
    | cons a l => exact ⟨a, l, rfl⟩
  rw [hal] at hmem ⊢
  have ha : a < n+2 := by
    have := hmem.subset (List.mem_cons_self)
    simpa using this
  have hperm : l.Perm ((List.range (n+2)).filter (· ∉ [a])) :=
    perm_rest (pre := [a]) (by simpa using hmem)
  have hlen : ((List.range (n+2)).filter (· ∉ [a])).length ≤ n+2 :=
    (List.length_filter_le _ _).trans (by simp)
  have h1 := allArr_sound _ (n+2) l _ [a] hperm hlen (hc a ha)
  simp only [List.singleton_append, List.all_eq_true] at h1
  have := h1 p hp
  simpa using this

/-- Checks split by the ranks of players 0 and 1. -/
theorem liar_one_of_prefix2_checks {n f : ℕ} {t : LTree (n+2)}
    (hc : ∀ a < n+2, ∀ b < n+2, a ≠ b → checkPrefix f t [a, b] = true) :
    NoisyTournament.liarNumber (n+2) 1 ≤ f := by
  rw [Bridge.shared_liarNumber_eq (by omega)]
  refine N_le (trunc_height f t) (guarantees_of_runs ?_)
  intro σ p hp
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
  have := h1 p hp
  simpa using this

end MM33LC.LiarOne
