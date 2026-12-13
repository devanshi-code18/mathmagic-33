import MM33LB.GCert.Check
import Q2Core.PSplit

/-!
# Soundness of split positive certificates

`le_gNR_of_psplit`: if the head check passes, the `(offset, length)` pairs tile `0 … N - 1`, and
every pair is accepted by `pPartOK` for some part text, then `T ≤ g(K)`. The lookup function is
arbitrary (untrusted data): each part checks that its entries carry exactly the claims and posets
`look` returns, so the entries form a positive certificate in LB's sense (`checkPos_sound`).
-/

namespace NoisyTournament.LB.GCert

open Finset

theorem pOfFn_getD_lt {N : ℕ} (look : ℕ → ℕ × Array ℕ) {c : ℕ} (hc : c < N) :
    (Array.ofFn fun i : Fin N => look i).getD c default = look c := by
  simp [Array.getD_eq_getD_getElem?, hc]

theorem pChildOKL_eq (K : ℕ) (look : ℕ → ℕ × Array ℕ) (N : ℕ) (cert : Array PEnt)
    (hsz : cert.size = N) (hinfo : ∀ c < N, (cert.getD c default).info = look c)
    (t : ℕ) (child : Array ℕ) (c : ℕ) (perm : Array ℕ) :
    pChildOKL K look N t child c perm = pChildOK K cert t child c perm := by
  unfold pChildOKL pChildOK
  by_cases ht : t = 2
  · simp [ht]
  · simp only [ht, ite_false, hsz]
    by_cases hc : c < N
    · have h := hinfo c hc
      have h1 : (cert.getD c default).t = (look c).1 := by rw [← h]; rfl
      have h2 : (cert.getD c default).up = (look c).2 := by rw [← h]; rfl
      rw [h1, h2]
    · simp [hc]

theorem pEntOKL_eq (K : ℕ) (look : ℕ → ℕ × Array ℕ) (N : ℕ) (cert : Array PEnt)
    (hsz : cert.size = N) (hinfo : ∀ c < N, (cert.getD c default).info = look c) (e : PEnt) :
    pEntOKL K look N e = pEntOK K cert e := by
  unfold pEntOKL pEntOK
  rw [pChildOKL_eq K look N cert hsz hinfo, pChildOKL_eq K look N cert hsz hinfo]

/-- Entry-wise form. -/
theorem psplit_sound {K T N : ℕ} {look : ℕ → ℕ × Array ℕ} (hhead : pHeadOK K T look N = true)
    (hall : ∀ i < N, ∃ e : PEnt, e.info = look i ∧ pEntOKL K look N e = true) :
    checkPos K T (Array.ofFn fun i : Fin N => Classical.choose (hall i i.2)) = true := by
  set cert : Array PEnt := Array.ofFn fun i : Fin N => Classical.choose (hall i i.2) with hcert
  have hsz : cert.size = N := by simp [hcert]
  have hget : ∀ (c : ℕ) (hc : c < N), cert.getD c default = Classical.choose (hall c hc) := by
    intro c hc; simp [hcert, Array.getD_eq_getD_getElem?, hc]
  have hinfo : ∀ c < N, (cert.getD c default).info = look c := by
    intro c hc; rw [hget c hc]; exact (Classical.choose_spec (hall c hc)).1
  simp only [pHeadOK, Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨hN, hT⟩, hroot⟩ := hhead
  have h0 := hinfo 0 hN
  have h0t : (cert.getD 0 default).t = (look 0).1 := by rw [← h0]; rfl
  have h0u : (cert.getD 0 default).up = (look 0).2 := by rw [← h0]; rfl
  unfold checkPos
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by rw [hsz]; exact hN, by rw [h0t, hT]⟩, by rw [h0u]; exact hroot⟩, ?_⟩
  rw [Array.all_eq_true]
  intro i hi
  have hi' : i < N := by rw [hsz] at hi; exact hi
  have : cert[i] = Classical.choose (hall i hi') := by simp [hcert]
  rw [this, ← pEntOKL_eq K look N cert hsz hinfo]
  exact (Classical.choose_spec (hall i hi')).2

theorem pChainOK_cover : ∀ (ps : List (ℕ × ℕ)) (o N : ℕ), pChainOK ps o N = true →
    ∀ i, o ≤ i → i < N → ∃ p ∈ ps, p.1 ≤ i ∧ i < p.1 + p.2
  | [], o, N, h, i, hoi, hiN => by
      simp only [pChainOK, beq_iff_eq] at h
      omega
  | p :: ps, o, N, h, i, hoi, hiN => by
      simp only [pChainOK, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hp, hrest⟩ := h
      by_cases hlt : i < o + p.2
      · exact ⟨p, List.mem_cons_self .., by omega, by omega⟩
      · obtain ⟨q, hq, h1, h2⟩ := pChainOK_cover ps (o + p.2) N hrest i (by omega) hiN
        exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

theorem pPartOK_spec {K : ℕ} {look : ℕ → ℕ × Array ℕ} {N : ℕ} {s : String} {off len : ℕ}
    (h : pPartOK K look N s off len = true) :
    ∀ k < len, ∃ e : PEnt, e.info = look (off + k) ∧ pEntOKL K look N e = true := by
  intro k hk
  simp only [pPartOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hk' : k < (pPartLines s).length := by omega
  have hmem : ((pPartLines s)[k], k) ∈ (pPartLines s).zipIdx :=
    List.mem_zipIdx_iff_getElem?.2 (by simp [hk'])
  have hl := hall _ hmem
  simp only [pPartLineOK] at hl
  split at hl
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨e, hl.1, hl.2⟩
  · exact absurd hl (by simp)

/-- **Split positive certificates are sound.** -/
theorem le_gNR_of_psplit {K T N : ℕ} {look : ℕ → ℕ × Array ℕ}
    (hhead : pHeadOK K T look N = true) (ps : List (ℕ × ℕ)) (hchain : pChainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, pPartOK K look N s p.1 p.2 = true) : T ≤ gNR K := by
  have hall : ∀ i < N, ∃ e : PEnt, e.info = look i ∧ pEntOKL K look N e = true := by
    intro i hi
    obtain ⟨p, hp, h1, h2⟩ := pChainOK_cover ps 0 N hchain i (Nat.zero_le _) hi
    obtain ⟨s, hs⟩ := hparts p hp
    obtain ⟨e, he1, he2⟩ := pPartOK_spec hs (i - p.1) (by omega)
    exact ⟨e, by rw [he1]; congr 1; omega, he2⟩
  exact le_gNR_of_checkPos (psplit_sound hhead hall)

end NoisyTournament.LB.GCert
