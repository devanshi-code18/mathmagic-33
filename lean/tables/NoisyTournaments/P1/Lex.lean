import NoisyTournaments.P1.GenP

/-!
# Agent P1: lexicographic two-ratio DP (ranking)

Values are pairs `(V_A, V_B)` of integer values at `p_A = a_A/(a_A+b_A)` and
`p_B = a_B/(a_B+b_B)`, ordered lexicographically (`ℕ ×ₗ ℕ`: maximise `V_A`, then `V_B`).
* `stratLex_le`: every strategy's pair is `≤ lexDP`.
* `exists_stratLex_eq`: some strategy attains `lexDP`.
* `lexDP_relabel`: invariance under relabelling the players.
* `lex_pdep`: if the lexicographic optimum at the root has second component `Y` and
  `Y/(K!(a_B+b_B)^N)` is below the optimum at `p_B`, then no strategy is optimal at both
  `p_A` and `p_B`.
-/

namespace NoisyTournament.P1

open Finset NoisyTournament

variable {K : ℕ}

/-- Leaf: lexicographic best guess. -/
def lexLeaf (A B : ℕ × ℕ) (d : Net K) : ℕ ×ₗ ℕ :=
  univ.sup' univ_nonempty (fun τ : Equiv.Perm (Fin K) => toLex (wt A.1 A.2 τ d, wt B.1 B.2 τ d))

/-- Value of game `x` from the children's values `u` (`x.1` won) and `v` (`x.2` won). -/
def lexComb (A B : ℕ × ℕ) (d : Net K) (x : Fin K × Fin K) (u v : ℕ ×ₗ ℕ) : ℕ ×ₗ ℕ :=
  toLex (gGain A.1 A.2 d x.1 x.2 * (ofLex u).1 + gGain A.1 A.2 d x.2 x.1 * (ofLex v).1,
         gGain B.1 B.2 d x.1 x.2 * (ofLex u).2 + gGain B.1 B.2 d x.2 x.1 * (ofLex v).2)

/-- The lexicographic two-ratio DP. -/
def lexDP (A B : ℕ × ℕ) : ℕ → Net K → ℕ ×ₗ ℕ
  | 0, d => lexLeaf A B d
  | r + 1, d =>
      if h : (pairs K).Nonempty then
        (pairs K).sup' h (fun x => lexComb A B d x (lexDP A B r (addNet d x.1 x.2))
          (lexDP A B r (addNet d x.2 x.1)))
      else toLex (0, 0)

lemma lex_comb_mono {c1 c2 e1 e2 : ℕ} (hc1 : 0 < c1) (hc2 : 0 < c2) (he1 : 0 < e1) (he2 : 0 < e2)
    {u u' v v' : ℕ × ℕ} (hu : toLex u ≤ toLex u') (hv : toLex v ≤ toLex v') :
    toLex (c1 * u.1 + c2 * v.1, e1 * u.2 + e2 * v.2)
      ≤ toLex (c1 * u'.1 + c2 * v'.1, e1 * u'.2 + e2 * v'.2) := by
  rw [Prod.Lex.toLex_le_toLex] at hu hv ⊢
  rcases hu with hu | ⟨hu1, hu2⟩ <;> rcases hv with hv | ⟨hv1, hv2⟩
  · left; nlinarith
  · left; rw [hv1]; nlinarith
  · left; rw [hu1]; nlinarith
  · right; rw [hu1, hv1]; exact ⟨rfl, by nlinarith⟩

variable (A B : ℕ × ℕ)

lemma lexComb_mono (hA : 0 < A.1 ∧ 0 < A.2) (hB : 0 < B.1 ∧ 0 < B.2) (d : Net K)
    (x : Fin K × Fin K) {u u' v v' : ℕ ×ₗ ℕ} (hu : u ≤ u') (hv : v ≤ v') :
    lexComb A B d x u v ≤ lexComb A B d x u' v' :=
  lex_comb_mono (gGain_pos hA.1 hA.2 _ _ _) (gGain_pos hA.1 hA.2 _ _ _)
    (gGain_pos hB.1 hB.2 _ _ _) (gGain_pos hB.1 hB.2 _ _ _) (u := ofLex u) (u' := ofLex u')
    (v := ofLex v) (v' := ofLex v') hu hv

/-- Every strategy's value pair is lexicographically at most `lexDP`. -/
theorem stratLex_le (hA : 0 < A.1 ∧ 0 < A.2) (hB : 0 < B.1 ∧ 0 < B.2) {n : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) :
    toLex (gStratVal A.1 A.2 t d, gStratVal B.1 B.2 t d) ≤ lexDP A B n d := by
  induction t generalizing d with
  | leaf g =>
    simp only [gStratVal, lexDP, lexLeaf]
    exact Finset.le_sup' (fun τ : Equiv.Perm (Fin K) => toLex (wt A.1 A.2 τ d, wt B.1 B.2 τ d))
      (mem_univ g)
  | @game n i j hij s t ihs iht =>
    have hmem : (i, j) ∈ pairs K := mem_pairs.2 hij
    have hne : (pairs K).Nonempty := ⟨_, hmem⟩
    simp only [lexDP, hne, dite_true]
    refine le_trans ?_ (Finset.le_sup' (fun x : Fin K × Fin K => lexComb A B d x
      (lexDP A B n (addNet d x.1 x.2)) (lexDP A B n (addNet d x.2 x.1))) hmem)
    exact lexComb_mono A B hA hB d (i, j) (ihs (addNet d i j)) (iht (addNet d j i))

/-- Some strategy attains `lexDP`. -/
theorem exists_stratLex_eq (hK : 2 ≤ K) (r : ℕ) (d : Net K) :
    ∃ t : Strategy K (Equiv.Perm (Fin K)) r,
      toLex (gStratVal A.1 A.2 t d, gStratVal B.1 B.2 t d) = lexDP A B r d := by
  induction r generalizing d with
  | zero =>
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := Equiv.Perm (Fin K)))
      (fun τ : Equiv.Perm (Fin K) => toLex (wt A.1 A.2 τ d, wt B.1 B.2 τ d))
    exact ⟨.leaf g, by simp only [gStratVal, lexDP, lexLeaf]; exact hg.symm⟩
  | succ r ih =>
    have hne := pairs_nonempty hK
    obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_sup' hne (fun x : Fin K × Fin K => lexComb A B d x
      (lexDP A B r (addNet d x.1 x.2)) (lexDP A B r (addNet d x.2 x.1)))
    obtain ⟨ta, hta⟩ := ih (addNet d x.1 x.2)
    obtain ⟨tb, htb⟩ := ih (addNet d x.2 x.1)
    refine ⟨.game x.1 x.2 (mem_pairs.1 hx) ta tb, ?_⟩
    simp only [lexDP, hne, dite_true]
    rw [hxeq, ← hta, ← htb]
    rfl

/-! ## Relabelling invariance -/

lemma lexLeaf_relabel (π : Equiv.Perm (Fin K)) (d : Net K) :
    lexLeaf A B (relabel π d) = lexLeaf A B d := by
  simp only [lexLeaf, wt_relabel]
  exact sup'_reindex _ (fun τ : Equiv.Perm (Fin K) => toLex (wt A.1 A.2 τ d, wt B.1 B.2 τ d))
    (Equiv.mulRight π.symm) (by simp)

theorem lexDP_relabel (π : Equiv.Perm (Fin K)) (r : ℕ) (d : Net K) :
    lexDP A B r (relabel π d) = lexDP A B r d := by
  induction r generalizing d with
  | zero => exact lexLeaf_relabel A B π d
  | succ r ih =>
    simp only [lexDP]
    split_ifs with hne
    · simp only [addNet_relabel, ih]
      let e : (Fin K × Fin K) ≃ (Fin K × Fin K) := Equiv.prodCongr π π
      exact sup'_reindex hne (fun x : Fin K × Fin K => lexComb A B d x
          (lexDP A B r (addNet d x.1 x.2)) (lexDP A B r (addNet d x.2 x.1)))
        e (fun x => by simp [e, mem_pairs, π.injective.eq_iff])
    · rfl

/-! ## The p-dependence criterion -/

section PDep

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Value pair of the lexicographic optimum, as success probabilities: some strategy is optimal
at `p_A` and has success `Y/(K!(a_B+b_B)^N)` at `p_B`, and every strategy optimal at `p_A` has
success at most that at `p_B`. -/
theorem lex_best (hK : 2 ≤ K) (hA : 0 < A.1 ∧ 0 < A.2) (hB : 0 < B.1 ∧ 0 < B.2) (N : ℕ)
    {X Y : ℕ} (hlex : lexDP A B N (fun _ _ => 0 : Net K) = toLex (X, Y)) :
    IsOptimalR ((A.1 : F) / (A.1 + A.2)) K N ((X : F) / ((K.factorial : ℕ) * ((A.1 : F) + A.2) ^ N)) ∧
    (∃ t : Strategy K (Equiv.Perm (Fin K)) N, OptimalAtR ((A.1 : F) / (A.1 + A.2)) t ∧
      successR ((B.1 : F) / (B.1 + B.2)) t = (Y : F) / ((K.factorial : ℕ) * ((B.1 : F) + B.2) ^ N)) ∧
    (∀ t : Strategy K (Equiv.Perm (Fin K)) N, OptimalAtR ((A.1 : F) / (A.1 + A.2)) t →
      successR ((B.1 : F) / (B.1 + B.2)) t ≤ (Y : F) / ((K.factorial : ℕ) * ((B.1 : F) + B.2) ^ N)) := by
  have hA0 : (0 : F) < (A.1 : F) + A.2 := add_pos_of_pos_of_nonneg (Nat.cast_pos.2 hA.1) (Nat.cast_nonneg _)
  have hB0 : (0 : F) < (B.1 : F) + B.2 := add_pos_of_pos_of_nonneg (Nat.cast_pos.2 hB.1) (Nat.cast_nonneg _)
  have hAF : ((A.1 : F) + A.2) ≠ 0 := hA0.ne'
  have hBF : ((B.1 : F) + B.2) ≠ 0 := hB0.ne'
  have hCA : (0 : F) < (K.factorial : ℕ) * ((A.1 : F) + A.2) ^ N := by positivity
  have hCB : (0 : F) < (K.factorial : ℕ) * ((B.1 : F) + B.2) ^ N := by positivity
  obtain ⟨ts, hts⟩ := exists_stratLex_eq A B hK N (fun _ _ => 0)
  rw [hlex] at hts
  have hts1 : gStratVal A.1 A.2 ts (fun _ _ => 0) = X := by
    have := congrArg (fun z => (ofLex z).1) hts; simpa using this
  have hts2 : gStratVal B.1 B.2 ts (fun _ _ => 0) = Y := by
    have := congrArg (fun z => (ofLex z).2) hts; simpa using this
  -- every strategy has A-value ≤ X
  have hle : ∀ t : Strategy K (Equiv.Perm (Fin K)) N, gStratVal A.1 A.2 t (fun _ _ => 0) ≤ X ∧
      (gStratVal A.1 A.2 t (fun _ _ => 0) = X → gStratVal B.1 B.2 t (fun _ _ => 0) ≤ Y) := by
    intro t
    have h := stratLex_le A B hA hB t (fun _ _ => 0)
    rw [hlex, Prod.Lex.toLex_le_toLex] at h
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨h.le, fun he => absurd he (ne_of_lt h)⟩
    · exact ⟨h1.le, fun _ => h2⟩
  have hsA : ∀ t : Strategy K (Equiv.Perm (Fin K)) N, successR ((A.1 : F) / (A.1 + A.2)) t
      = (gStratVal A.1 A.2 t (fun _ _ => 0) : F) / ((K.factorial : ℕ) * ((A.1 : F) + A.2) ^ N) :=
    fun t => success_eq_gStratVal A.1 A.2 hAF t
  have hsB : ∀ t : Strategy K (Equiv.Perm (Fin K)) N, successR ((B.1 : F) / (B.1 + B.2)) t
      = (gStratVal B.1 B.2 t (fun _ _ => 0) : F) / ((K.factorial : ℕ) * ((B.1 : F) + B.2) ^ N) :=
    fun t => success_eq_gStratVal B.1 B.2 hBF t
  have hopt : IsOptimalR ((A.1 : F) / (A.1 + A.2)) K N
      ((X : F) / ((K.factorial : ℕ) * ((A.1 : F) + A.2) ^ N)) := by
    refine ⟨fun t => ?_, ts, by change successR _ ts = _; rw [hsA, hts1]⟩
    change successR _ t ≤ _
    rw [hsA]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hle t).1) hCA.le
  refine ⟨hopt, ⟨ts, optimalAtR_of_isOptimalR hopt (by rw [hsA, hts1]), by rw [hsB, hts2]⟩, ?_⟩
  intro t ht
  have h1 := eq_of_optimalAtR hopt ht
  rw [hsA, div_left_inj' hCA.ne'] at h1
  have h2 : gStratVal A.1 A.2 t (fun _ _ => 0) = X := by exact_mod_cast h1
  rw [hsB]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (hle t).2 h2) hCB.le

/-- **p-dependence criterion.** If the lexicographic optimum `(X, Y)` (maximise the value at
`p_A`, then at `p_B`) has `Y/(K!(a_B+b_B)^N)` strictly below the optimum `vB` at `p_B`, then no
horizon-`N` strategy is optimal at both `p_A` and `p_B`. -/
theorem lex_pdep (hK : 2 ≤ K) (hA : 0 < A.1 ∧ 0 < A.2) (hB : 0 < B.1 ∧ 0 < B.2) (N : ℕ)
    {X Y : ℕ} (hlex : lexDP A B N (fun _ _ => 0 : Net K) = toLex (X, Y)) {vB : F}
    (hvB : IsOptimalR ((B.1 : F) / (B.1 + B.2)) K N vB)
    (hlt : (Y : F) / ((K.factorial : ℕ) * ((B.1 : F) + B.2) ^ N) < vB) :
    ¬ ∃ t : Strategy K (Equiv.Perm (Fin K)) N,
      OptimalAtR ((A.1 : F) / (A.1 + A.2)) t ∧ OptimalAtR ((B.1 : F) / (B.1 + B.2)) t := by
  rintro ⟨t, htA, htB⟩
  have h1 := (lex_best A B hK hA hB N hlex (F := F)).2.2 t htA
  have h2 := eq_of_optimalAtR hvB htB
  linarith

end PDep

end NoisyTournament.P1
