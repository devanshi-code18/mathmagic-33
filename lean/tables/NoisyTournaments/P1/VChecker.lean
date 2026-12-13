import NoisyTournaments.P1.Count
import NoisyTournaments.P1.LexChecker
import NoisyKernelP1V

/-!
# Agent P1: verified checker for upset-count profiles (`cmaxDP`, `sdDP`)

* `vcheckTables_sound`: every entry `(v, f)` at `(r, key)` of accepted tables satisfies
  `vat v e = cmaxDP r (toNet key) e` for `e < E`, and `f = true → sdDP E r (toNet key)`.
* `vverifySD_sound`: every listed root is simultaneously dominated (`sdDP`).
* `vforced_sound`: at the state `s0`, every continuation that is optimal at some
  `p ∈ (1/2, 1)` starts with a game in `S`.
-/

namespace NoisyTournament.ImplP1V

open Finset NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1

variable {K : ℕ}

lemma vat_map_range (E : ℕ) (g : ℕ → ℕ) {e : ℕ} (he : e < E) :
    vat ((List.range E).map g) e = g e := by
  simp [vat, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he]

lemma cncA_eq (a : St) (i j : Fin K) : cncA K a i j = cnc (toNet K a) i j := rfl

/-- The not-above index table of all orders. -/
def naTable (K : ℕ) : List (Array ℕ) := (permList K).map (fun σ => (notAboveList σ).toArray)

lemma vleaf_spec {a : St} (ha : a.size = K * K) (E : ℕ) {e : ℕ} (he : e < E) :
    vat (vleaf E (naTable K) a) e = cmaxDP 0 (toNet K a) e := by
  simp only [vleaf]
  rw [vat_map_range E _ he, naTable, List.map_map, listMax_map, listMax_eq_sup, toFinset_permList]
  simp only [cmaxDP]
  refine Finset.sup_congr rfl (fun σ _ => ?_)
  simp only [Function.comp_apply, notAboveSum_eq ha]

lemma forall₂_exists_of_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {b : β}, b ∈ m → ∃ a, a ∈ l ∧ R a b := by
  intro l m h
  induction h with
  | nil => intro b hb; simp at hb
  | @cons a b' l m hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, by simp, hab⟩
    · obtain ⟨a', ha', h'⟩ := ih hb; exact ⟨a', by simp [ha'], h'⟩

lemma forall₂_mem_zip {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {a : α} {b : β}, (a, b) ∈ l.zip m → R a b := by
  intro l m h
  induction h with
  | nil => intro a b hab; simp at hab
  | @cons a' b' l m hab' _ ih =>
    intro a b hab
    rw [List.zip_cons_cons, List.mem_cons] at hab
    rcases hab with h | h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hab'
    · exact ih h

lemma forall₂_exists_of_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ {a : α}, a ∈ l → ∃ b, (a, b) ∈ l.zip m := by
  intro l m h
  induction h with
  | nil => intro a ha; simp at ha
  | @cons a' b' l m _ _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b', by simp⟩
    · obtain ⟨b, hb⟩ := ih ha; exact ⟨b, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hb⟩

/-- Good table entry. -/
def Good (E r : ℕ) (key : St) (v : VVal) : Prop :=
  (∀ e < E, vat v.1 e = cmaxDP r (toNet K key) e) ∧ (v.2 = true → sdDP E r (toNet K key))

lemma vterms_spec {E : ℕ} {canon : St → St} {Tm : Std.HashMap St VVal} {a : St} :
    ∀ (pl : List (Fin K × Fin K)) (ts : List (List ℕ × Bool)), vterms E K canon Tm a pl = some ts →
      List.Forall₂ (fun x tm => ∃ c1 c2, Tm[canon (addNetA K a x.1 x.2)]? = some c1 ∧
        Tm[canon (addNetA K a x.2 x.1)]? = some c2 ∧ tm = (vterm E K a x c1.1 c2.1, c1.2 && c2.2)) pl ts := by
  intro pl
  induction pl with
  | nil => intro ts h; simp [vterms] at h; subst h; exact List.Forall₂.nil
  | cons x pl ih =>
    intro ts h
    simp only [vterms, Option.bind_eq_bind, Option.pure_def] at h
    cases h1 : Tm[canon (addNetA K a x.1 x.2)]? with
    | none => simp [h1] at h
    | some c1 =>
      cases h2 : Tm[canon (addNetA K a x.2 x.1)]? with
      | none => simp [h1, h2] at h
      | some c2 =>
        cases h3 : vterms E K canon Tm a pl with
        | none => simp [h1, h2, h3] at h
        | some rest =>
          simp only [h1, h2, h3, Option.bind_some, Option.some.injEq] at h
          subst h
          exact List.Forall₂.cons ⟨c1, c2, h1, h2, rfl⟩ (ih rest h3)

/-- A game's profile computed from good children is `cterm`. -/
lemma vterm_good {E r : ℕ} {canon : St → St} {Tm : Std.HashMap St VVal}
    (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
    (hgood : ∀ key v, Tm[key]? = some v → Good (K := K) E r key v)
    {a : St} (ha : a.size = K * K) {x : Fin K × Fin K} (hx : x.1 ≠ x.2) {c1 c2 : VVal}
    (h1 : Tm[canon (addNetA K a x.1 x.2)]? = some c1) (h2 : Tm[canon (addNetA K a x.2 x.1)]? = some c2) :
    (∀ e < E, vat (vterm E K a x c1.1 c2.1) e = cterm r (toNet K a) x e) ∧
    ((c1.2 && c2.2) = true → sdDP E r (addNet (toNet K a) x.1 x.2) ∧ sdDP E r (addNet (toNet K a) x.2 x.1)) := by
  have hs1 : (addNetA K a x.1 x.2).size = K * K := by rw [size_addNetA, ha]
  have hs2 : (addNetA K a x.2 x.1).size = K * K := by rw [size_addNetA, ha]
  obtain ⟨-, π1, hπ1⟩ := hcanon _ hs1
  obtain ⟨-, π2, hπ2⟩ := hcanon _ hs2
  obtain ⟨g1v, g1f⟩ := hgood _ _ h1
  obtain ⟨g2v, g2f⟩ := hgood _ _ h2
  rw [hπ1, toNet_addNetA ha hx] at g1v g1f
  rw [hπ2, toNet_addNetA ha (Ne.symm hx)] at g2v g2f
  simp only [cmaxDP_relabel, sdDP_relabel] at g1v g1f g2v g2f
  refine ⟨fun e he => ?_, fun hf => ?_⟩
  · rw [vterm, vat_map_range E _ he, cterm, cncA_eq, cncA_eq]
    simp only [vsh, shiftC]
    congr 1
    · split_ifs <;> [exact g1v _ (by omega); rfl]
    · split_ifs <;> [exact g2v _ (by omega); rfl]
  · simp only [Bool.and_eq_true] at hf
    exact ⟨g1f hf.1, g2f hf.2⟩

lemma listMax_forall₂ {r : ℕ} {a : St} {e : ℕ} {R : Fin K × Fin K → List ℕ × Bool → Prop}
    (hR : ∀ x tm, R x tm → vat tm.1 e = cterm r (toNet K a) x e) :
    ∀ {pl : List (Fin K × Fin K)} {ts : List (List ℕ × Bool)}, List.Forall₂ R pl ts →
      listMax ts (fun tm => vat tm.1 e) = listMax pl (fun x => cterm r (toNet K a) x e) := by
  intro pl ts h
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp only [listMax, List.foldr_cons] at ih ⊢; rw [ih, hR _ _ hxy]

lemma sup_pairs_eq_pairsLT (f : Fin K × Fin K → ℕ) (hf : ∀ i j, f (i, j) = f (j, i)) :
    (pairs K).sup f = (pairsLT K).sup f := by
  apply le_antisymm
  · refine Finset.sup_le (fun x hx => ?_)
    rcases lt_or_gt_of_ne (mem_pairs.1 hx) with h | h
    · exact Finset.le_sup (f := f) (by simp [pairsLT, h])
    · rw [show x = (x.1, x.2) from rfl, hf]
      exact Finset.le_sup (f := f) (by simp [pairsLT, h])
  · exact Finset.sup_le (fun x hx => Finset.le_sup (f := f)
      (mem_pairs.2 (ne_of_lt (by simpa [pairsLT] using hx))))

lemma cmaxDP_succ_eq_listMax (r : ℕ) (d : Net K) (e : ℕ) :
    cmaxDP (r + 1) d e = listMax (pairsLTList K) (fun x => cterm r d x e) := by
  rw [listMax_eq_sup, toFinset_pairsLTList]
  simp only [cmaxDP]
  exact sup_pairs_eq_pairsLT (fun x => cterm r d x e) (fun i j => (cterm_swap r d i j e).symm)

theorem vcheckTables_sound {E : ℕ} {canon : St → St} {T : VTables}
    (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
    (hT : vcheckTables E K (naTable K) canon (pairsLTList K) T = true) :
    ∀ r (hr : r < T.size) key v, (T[r])[key]? = some v → Good (K := K) E r key v := by
  simp only [vcheckTables, List.all_eq_true, List.mem_range, allPar_eq _ _ _ (by norm_num : 0 < 2048)] at hT
  have hentry : ∀ r (hr : r < T.size) key v, (T[r])[key]? = some v →
      ventryOK E K (naTable K) canon (pairsLTList K) T r key v = true := by
    intro r hr key v hkv
    have := hT r hr
    rw [Array.getElem?_eq_getElem hr, Option.getD_some] at this
    exact this (key, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hkv)
  intro r
  induction r with
  | zero =>
    intro hr key v hkv
    have h := hentry 0 hr key v hkv
    simp only [ventryOK, Bool.and_eq_true, beq_iff_eq, if_true] at h
    obtain ⟨hsz, h⟩ := h
    refine ⟨fun e he => ?_, fun _ => trivial⟩
    rw [h, vleaf_spec hsz E he]
  | succ r ih =>
    intro hr key v hkv
    have h := hentry (r + 1) hr key v hkv
    simp only [ventryOK, Bool.and_eq_true, beq_iff_eq, Nat.add_one_ne_zero, if_false,
      Nat.add_sub_cancel] at h
    obtain ⟨hsz, h⟩ := h
    have hr' : r < T.size := by omega
    rw [Array.getElem?_eq_getElem hr'] at h
    cases hts : vterms E K canon (T[r]) key (pairsLTList K) with
    | none => simp [hts] at h
    | some ts =>
      simp only [hts, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
        List.any_eq_true] at h
      obtain ⟨hv, hf⟩ := h
      have hgood : ∀ key' v', (T[r])[key']? = some v' → Good (K := K) E r key' v' := ih hr'
      have hF := vterms_spec _ _ hts
      have hterm : ∀ x tm, (∃ c1 c2, (T[r])[canon (addNetA K key x.1 x.2)]? = some c1 ∧
          (T[r])[canon (addNetA K key x.2 x.1)]? = some c2 ∧ tm = (vterm E K key x c1.1 c2.1, c1.2 && c2.2)) →
          x ∈ pairsLTList K →
          (∀ e < E, vat tm.1 e = cterm r (toNet K key) x e) ∧
          (tm.2 = true → sdDP E r (addNet (toNet K key) x.1 x.2) ∧ sdDP E r (addNet (toNet K key) x.2 x.1)) := by
        rintro x tm ⟨c1, c2, h1, h2, rfl⟩ hx
        exact vterm_good hcanon hgood hsz (ne_of_lt (mem_pairsLTList.1 hx)) h1 h2
      have hF' : List.Forall₂ (fun x tm => x ∈ pairsLTList K ∧ ∃ c1 c2, (T[r])[canon (addNetA K key x.1 x.2)]? = some c1 ∧
          (T[r])[canon (addNetA K key x.2 x.1)]? = some c2 ∧ tm = (vterm E K key x c1.1 c2.1, c1.2 && c2.2))
          (pairsLTList K) ts := by
        have : ∀ (l : List (Fin K × Fin K)), (∀ x ∈ l, x ∈ pairsLTList K) → ∀ ts', List.Forall₂ (fun x tm => ∃ c1 c2,
            (T[r])[canon (addNetA K key x.1 x.2)]? = some c1 ∧ (T[r])[canon (addNetA K key x.2 x.1)]? = some c2 ∧
            tm = (vterm E K key x c1.1 c2.1, c1.2 && c2.2)) l ts' →
            List.Forall₂ (fun x tm => x ∈ pairsLTList K ∧ ∃ c1 c2, (T[r])[canon (addNetA K key x.1 x.2)]? = some c1 ∧
            (T[r])[canon (addNetA K key x.2 x.1)]? = some c2 ∧ tm = (vterm E K key x c1.1 c2.1, c1.2 && c2.2)) l ts' := by
          intro l hl ts' h'
          induction h' with
          | nil => exact List.Forall₂.nil
          | cons hxy _ ih' =>
            exact List.Forall₂.cons ⟨hl _ (by simp), hxy⟩ (ih' (fun y hy => hl y (by simp [hy])))
        exact this _ (fun x hx => hx) ts hF
      have hmax : ∀ e < E, vat (vmaxOf E ts) e = cmaxDP (r + 1) (toNet K key) e := by
        intro e he
        rw [vmaxOf, vat_map_range E _ he, cmaxDP_succ_eq_listMax]
        exact listMax_forall₂ (fun x tm hR => (hterm x tm hR.2 hR.1).1 e he) hF'
      refine ⟨fun e he => by rw [hv]; exact hmax e he, fun hflag => ?_⟩
      rcases hf with hf | ⟨tm, htm, htm2⟩
      · rw [hflag] at hf; exact absurd hf (by decide)
      · obtain ⟨hfl, heq⟩ := htm2
        obtain ⟨x, hxmem, hR⟩ : ∃ x ∈ pairsLTList K, (x ∈ pairsLTList K ∧ ∃ c1 c2,
            (T[r])[canon (addNetA K key x.1 x.2)]? = some c1 ∧ (T[r])[canon (addNetA K key x.2 x.1)]? = some c2 ∧
            tm = (vterm E K key x c1.1 c2.1, c1.2 && c2.2)) := by
          obtain ⟨x, -, hx2⟩ := forall₂_exists_of_mem_right hF' htm
          exact ⟨x, hx2.1, hx2⟩
        obtain ⟨hvv, hsd⟩ := hterm x tm hR.2 hxmem
        obtain ⟨hs1, hs2⟩ := hsd hfl
        refine ⟨x, mem_pairs.2 (ne_of_lt (mem_pairsLTList.1 hxmem)), hs1, hs2, fun e he => ?_⟩
        rw [← hvv e he, heq, hmax e he]

theorem vverifySD_sound {E : ℕ} {canon : St → St} {T : VTables} {roots : List (ℕ × St)}
    (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
    (h : vverifySD E K (naTable K) canon T roots = true) :
    ∀ rs ∈ roots, rs.2.size = K * K → sdDP E rs.1 (toNet K rs.2) := by
  simp only [vverifySD, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hT, hroots⟩ := h
  intro rs hmem hsz
  have h1 := hroots rs hmem
  have hlt : rs.1 < T.size := by
    by_contra hc
    rw [Array.getElem?_eq_none (by omega)] at h1
    simp at h1
  rw [Array.getElem?_eq_getElem hlt, Option.getD_some] at h1
  cases hv : (T[rs.1])[canon rs.2]? with
  | none => simp [hv] at h1
  | some v =>
    simp only [hv] at h1
    have := (vcheckTables_sound hcanon hT rs.1 hlt _ _ hv).2 h1
    obtain ⟨-, π, hπ⟩ := hcanon rs.2 hsz
    rwa [hπ, sdDP_relabel] at this

/-! ## Forced first game -/

/-- First game of a strategy with at least one game left. -/
def firstPair {α : Type} {n : ℕ} : Strategy K α (n + 1) → Fin K × Fin K
  | .game i j _ _ _ => (i, j)

/-- The game `{i, j}` as an increasing pair. -/
def sortPair (x : Fin K × Fin K) : Fin K × Fin K := if x.1 < x.2 then x else (x.2, x.1)

lemma vdom_spec {M : ℕ} {u w : List ℕ} (h : vdom M u w = true) :
    (∀ e < M, vat u e ≤ vat w e) ∧ (∃ e < M, vat u e < vat w e) := by
  simp only [vdom, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact h

theorem vforced_sound {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (hK : 2 ≤ K)
    {E : ℕ} {T : VTables} {s0 : St} {r M : ℕ} {S : List (Fin K × Fin K)}
    (h : vforced E K (naTable K) (canonFn K) T s0 r M S = true)
    (hM : posPart (toNet K s0) + (r + 1) = M) (hd : Antisymm (toNet K s0))
    {p : F} (hp : 1 / 2 < p) (hp1 : p < 1) (t : Strategy K (Equiv.Perm (Fin K)) (r + 1))
    (hopt : ∀ t' : Strategy K (Equiv.Perm (Fin K)) (r + 1),
      netStratVal RankCorrect p t' (toNet K s0) ≤ netStratVal RankCorrect p t (toNet K s0)) :
    sortPair (firstPair t) ∈ S := by
  simp only [vforced, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hT, hsz⟩, hME⟩, h⟩ := h
  have hcanon := canonFn_spec K
  have hgoodAll := vcheckTables_sound hcanon hT
  cases hTr : T[r]? with
  | none => simp [hTr] at h
  | some Tm =>
    have hr : r < T.size := by
      by_contra hc; rw [Array.getElem?_eq_none (by omega)] at hTr; simp at hTr
    have hTm : T[r] = Tm := by rw [Array.getElem?_eq_getElem hr] at hTr; exact Option.some.inj hTr
    have hgood : ∀ key v, Tm[key]? = some v → Good (K := K) E r key v := by
      intro key v hkv; rw [← hTm] at hkv; exact hgoodAll r hr key v hkv
    simp only [hTr] at h
    cases hts : vterms E K (canonFn K) Tm s0 (pairsLTList K) with
    | none => simp [hts] at h
    | some ts =>
      simp only [hts, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        List.contains_iff_mem] at h
      have hF := vterms_spec _ _ hts
      -- the term of an increasing pair
      have hterm : ∀ x tm, (x, tm) ∈ (pairsLTList K).zip ts →
          x ∈ pairsLTList K ∧ (∀ e < E, vat tm.1 e = cterm r (toNet K s0) x e) ∧
          (tm.2 = true → sdDP E r (addNet (toNet K s0) x.1 x.2) ∧ sdDP E r (addNet (toNet K s0) x.2 x.1)) := by
        intro x tm hmem
        have hx : x ∈ pairsLTList K := (List.of_mem_zip hmem).1
        obtain ⟨c1, c2, h1, h2, rfl⟩ := forall₂_mem_zip hF hmem
        exact ⟨hx, vterm_good hcanon hgood hsz (ne_of_lt (mem_pairsLTList.1 hx)) h1 h2⟩
      obtain ⟨i, j, hij, s, u, rfl⟩ : ∃ i j hij s u, t = Strategy.game i j hij s u := by
        cases t with
        | game i j hij s u => exact ⟨i, j, hij, s, u, rfl⟩
      by_contra hnot
      set x := sortPair (i, j) with hxdef
      have hxlt : x.1 < x.2 := by
        simp only [hxdef, sortPair]; split_ifs with hc
        · exact hc
        · exact lt_of_le_of_ne (not_lt.1 hc) (Ne.symm hij)
      have hxmem : x ∈ pairsLTList K := mem_pairsLTList.2 hxlt
      obtain ⟨tmx, hzx⟩ : ∃ tm, (x, tm) ∈ (pairsLTList K).zip ts := by
        exact forall₂_exists_of_mem_left hF hxmem
      rcases h (x, tmx) hzx with hS | ⟨⟨y, tmy⟩, hzy, ⟨hyS, hyf⟩, hdom⟩
      · exact hnot (by simpa [firstPair] using hS)
      · obtain ⟨-, hxv, -⟩ := hterm x tmx hzx
        obtain ⟨hymem, hyv, hysd⟩ := hterm y tmy hzy
        obtain ⟨hle, hlt⟩ := vdom_spec hdom
        have hy : y.1 ≠ y.2 := ne_of_lt (mem_pairsLTList.1 hymem)
        obtain ⟨hs1, hs2⟩ := hysd hyf
        have hcx : ∀ e, cterm r (toNet K s0) (i, j) e = cterm r (toNet K s0) x e := by
          intro e; simp only [hxdef, sortPair]; split_ifs
          · rfl
          · exact cterm_swap r _ j i e
        obtain ⟨t', ht'⟩ := not_optimal_of_cterm hK (toNet K s0) hd r E (by omega) (i, j) y hy hs1 hs2
          (fun e he => by rw [hcx, ← hxv e (by omega), ← hyv e (by omega)]; exact hle e (by omega))
          (by obtain ⟨e, he, hl⟩ := hlt
              exact ⟨e, by omega, by rw [hcx, ← hxv e (by omega), ← hyv e (by omega)]; exact hl⟩)
          hp hp1 hij s u
        exact absurd (hopt t') (not_le.2 ht')

end NoisyTournament.ImplP1V
