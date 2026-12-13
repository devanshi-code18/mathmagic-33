import MM33Q3.Lower1

/-!
# Q3 Part 6 (Theorem L, II): one-step facts by state type

For each state type we compute `K̃` on the functions `U`, `U·Ψ`, `U·Φ`, `U·y`, `V`, `V·Λ`
(`Ψ = t^{-H}`, `Φ = t^{-k}`, `Λ = θ^k ζ_δ`).
-/

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

namespace MM33Q3

open MM33K3 NoisyTournament

noncomputable def Psi (t : ℝ) (s : V3) : ℝ := t ^ (-((s.a + s.b) / 2))
noncomputable def Phi (t : ℝ) (s : V3) : ℝ := t ^ (-((s.a - s.b) / 2))
noncomputable def yR (s : V3) : ℝ := (s.b : ℝ)
noncomputable def Lam (θ ζ : ℝ) (s : V3) : ℝ := θ ^ ((s.a - s.b) / 2) * (if s.b = s.c then 1 else ζ)

/-- bottom / top / root indicators -/
noncomputable def iBot (s : V3) : ℝ := if s.b = 0 ∧ 1 ≤ s.a then 1 else 0
noncomputable def iTop (s : V3) : ℝ := if s.a = s.b ∧ 1 ≤ s.a then 1 else 0
noncomputable def iRoot (s : V3) : ℝ := if s = 0 then 1 else 0

lemma zof {t : ℝ} (ht : 1 < t) (e b d : ℤ) (h : e = b + d) : t ^ e = t ^ b * t ^ d := by
  rw [h, zpow_add₀ (t_ne ht)]

/-- the facts at a state -/
structure Facts (t θ ζ γ b0 : ℝ) (s : V3) : Prop where
  hU : UQ t s ≤ Kt t (UQ t) s
  hPsi : Kt t (fun c => UQ t c * Psi t c) s ≤
    (Psi t s - (t - 1) / (t + 1) * Psi t s * iBot s) * Kt t (UQ t) s
  hPhi : Kt t (fun c => UQ t c * Phi t c) s ≤
    (Phi t s + (t - 1) / (t + 1) * Psi t s * iBot s - (t - 1) / (2 * t) * iTop s) * Kt t (UQ t) s
  hy : Kt t (fun c => UQ t c * yR c) s ≤
    (yR s - (t - 1) / (t + 1) + 2 * t / (t + 1) * (iBot s + iRoot s) +
      (t - 1) / (t + 1) * iTop s) * Kt t (UQ t) s
  hV : VQ t s + (t - 1) * UQ t s * iBot s ≤ Kt t (VQ t) s
  hL : Kt t (fun c => VQ t c * Lam θ ζ c) s ≤ (γ * Lam θ ζ s + b0) * Kt t (VQ t) s

/-- the normalised weights -/
lemma pF {t : ℝ} (ht : 1 < t) : pt t / Fv t = t ^ 2 / (1 + t) := by
  unfold pt Fv; have := t_pos ht; have := den_pos ht; field_simp
lemma qF {t : ℝ} (ht : 1 < t) : (1 - pt t) / Fv t = 1 / (t * (1 + t)) := by
  rw [one_sub_pt ht]; unfold Fv; have := t_pos ht; have := den_pos ht; field_simp

lemma zs {r : ℝ} (hr : r ≠ 0) (e b : ℤ) (k : ℕ) (h : e = b + k) : r ^ e = r ^ b * r ^ k := by
  rw [h, zpow_add₀ hr, zpow_natCast]

/-- parameter hypotheses for the top-class Lyapunov function -/
structure Par3 (t θ ζ γ b0 : ℝ) : Prop where
  ht : 1 < t
  hθ1 : 1 < θ
  hθt : θ < t
  hθb : t - 1 ≤ θ
  hγ : γ = (t / θ + θ) / (1 + t)
  hζ : 0 < ζ
  hζr : θ ^ 2 + ζ ≤ 2 * γ * θ * ζ
  hb0 : b0 = θ + ζ

lemma Par3.γ_pos {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) : 0 < γ := by
  rw [P.hγ]; have := P.ht; have := P.hθ1; apply div_pos _ (by linarith)
  have : 0 < θ := by linarith
  have : 0 < t / θ := div_pos (by linarith) this
  linarith

/-! ### bulk -/

lemma facts_bulk {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) (x y z : ℤ) (h1 : x ≥ y + 2)
    (h2 : y ≥ z) (h3 : z ≥ 1) : Facts t θ ζ γ b0 ⟨x, y, z⟩ := by
  have ht := P.ht
  have h0 := t_pos ht; have hne := t_ne ht
  have hθ0 : 0 < θ := by linarith [P.hθ1]
  obtain ⟨e1, e2⟩ := ch_bulk x y z h1 h2 h3
  have hK : ∀ f : V3 → ℝ, Kt t f ⟨x, y, z⟩ =
      1 / (t * (1 + t)) * f ⟨x + 1, y - 1, z - 1⟩ + t ^ 2 / (1 + t) * f ⟨x - 1, y + 1, z + 1⟩ := by
    intro f; unfold Kt; rw [e1, e2, wgt_dn _ _ _ (by dsimp only; omega),
      wgt_up _ _ _ (by dsimp only), qF ht, pF ht]
  have ib : iBot ⟨x, y, z⟩ = 0 := by unfold iBot; rw [if_neg]; dsimp only; omega
  have it : iTop ⟨x, y, z⟩ = 0 := by unfold iTop; rw [if_neg]; dsimp only; omega
  have ir : iRoot ⟨x, y, z⟩ = 0 := by
    unfold iRoot; rw [if_neg]; intro h; have := congrArg V3.a h; simp at this; omega
  have U0 : UQ t ⟨x, y, z⟩ = t ^ ((x - 3 * y) / 2 - 2) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have U1 : UQ t ⟨x + 1, y - 1, z - 1⟩ = t ^ ((x - 3 * y) / 2 - 2) * t ^ 4 := zs hne _ _ 4 (by dsimp only; push_cast; omega)
  have U2 : UQ t ⟨x - 1, y + 1, z + 1⟩ = t ^ ((x - 3 * y) / 2 - 2) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S0 : Psi t ⟨x, y, z⟩ = t ^ (-((x + y) / 2)) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S1 : Psi t ⟨x + 1, y - 1, z - 1⟩ = t ^ (-((x + y) / 2)) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S2 : Psi t ⟨x - 1, y + 1, z + 1⟩ = t ^ (-((x + y) / 2)) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have F0' : Phi t ⟨x, y, z⟩ = t ^ (-((x - y) / 2) - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have F1' : Phi t ⟨x + 1, y - 1, z - 1⟩ = t ^ (-((x - y) / 2) - 1) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have F2' : Phi t ⟨x - 1, y + 1, z + 1⟩ = t ^ (-((x - y) / 2) - 1) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have V0 : VQ t ⟨x, y, z⟩ = t ^ ((x - 2 * y + z) / 2 - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have V1 : VQ t ⟨x + 1, y - 1, z - 1⟩ = t ^ ((x - 2 * y + z) / 2 - 1) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have V2 : VQ t ⟨x - 1, y + 1, z + 1⟩ = t ^ ((x - 2 * y + z) / 2 - 1) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have Y0 : yR ⟨x, y, z⟩ = (y : ℝ) := rfl
  have Y1 : yR ⟨x + 1, y - 1, z - 1⟩ = (y : ℝ) - 1 := by simp [yR]
  have Y2 : yR ⟨x - 1, y + 1, z + 1⟩ = (y : ℝ) + 1 := by simp [yR]
  have L0 : Lam θ ζ ⟨x, y, z⟩ = θ ^ ((x - y) / 2 - 1) * θ ^ 1 * (if y = z then 1 else ζ) := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x - y) / 2) ((x - y) / 2 - 1) 1 (by push_cast; omega)]
  have L1 : Lam θ ζ ⟨x + 1, y - 1, z - 1⟩ = θ ^ ((x - y) / 2 - 1) * θ ^ 2 * (if y = z then 1 else ζ) := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x + 1 - (y - 1)) / 2) ((x - y) / 2 - 1) 2 (by push_cast; omega)]
    simp only [sub_left_inj]
  have L2 : Lam θ ζ ⟨x - 1, y + 1, z + 1⟩ = θ ^ ((x - y) / 2 - 1) * θ ^ 0 * (if y = z then 1 else ζ) := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x - 1 - (y + 1)) / 2) ((x - y) / 2 - 1) 0 (by push_cast; omega)]
    simp only [add_left_inj]
  have hd : 0 < (if y = z then (1 : ℝ) else ζ) := by split_ifs; norm_num; exact P.hζ
  generalize (if y = z then (1 : ℝ) else ζ) = d at *
  have uu : 0 < t ^ ((x - 3 * y) / 2 - 2) := zpow_pos h0 _
  have vv : 0 < t ^ ((x - 2 * y + z) / 2 - 1) := zpow_pos h0 _
  have ll : 0 < θ ^ ((x - y) / 2 - 1) := zpow_pos hθ0 _
  generalize t ^ ((x - 3 * y) / 2 - 2) = u at *
  generalize t ^ (-((x + y) / 2)) = ψ at *
  generalize t ^ (-((x - y) / 2) - 1) = φ at *
  generalize t ^ ((x - 2 * y + z) / 2 - 1) = B at *
  generalize θ ^ ((x - y) / 2 - 1) = l at *
  have hγ := P.hγ
  have hb0 : 0 ≤ b0 := by rw [P.hb0]; have := P.hζ; linarith
  constructor
  · simp only [hK]; simp only [U0, U1, U2]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, S0, S1, S2, ib]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, F0', F1', F2', S0, ib, it]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, Y0, Y1, Y2, ib, ir, it]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [V0, V1, V2, ib]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [V0, V1, V2, L0, L1, L2, hγ]
    have hK0 : 0 ≤ 1 / (t * (1 + t)) * (B * t ^ 2) + t ^ 2 / (1 + t) * (B * t ^ 0) := by positivity
    have : 1 / (t * (1 + t)) * (B * t ^ 2 * (l * θ ^ 2 * d)) + t ^ 2 / (1 + t) * (B * t ^ 0 * (l * θ ^ 0 * d)) =
        (t / θ + θ) / (1 + t) * (l * θ ^ 1 * d) *
          (1 / (t * (1 + t)) * (B * t ^ 2) + t ^ 2 / (1 + t) * (B * t ^ 0)) := by
      field_simp; ring
    rw [this, add_mul]
    nlinarith [mul_nonneg hb0 hK0]

lemma tinv_mul {t : ℝ} (ht : 1 < t) : t ^ (-1 : ℤ) * t = 1 := by
  rw [zpow_neg_one]; exact inv_mul_cancel₀ (t_ne ht)

/-! ### reset `(x,2,0)` -/

lemma facts_reset {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) (x : ℤ) (hx : x ≥ 4) (hpx : x % 2 = 0) :
    Facts t θ ζ γ b0 ⟨x, 2, 0⟩ := by
  have ht := P.ht
  have h0 := t_pos ht; have hne := t_ne ht
  have hθ0 : 0 < θ := by linarith [P.hθ1]
  obtain ⟨e1, e2⟩ := ch_reset x hx
  have hK : ∀ f : V3 → ℝ, Kt t f ⟨x, 2, 0⟩ =
      1 / (t * (1 + t)) * f ⟨x + 1, 1, 1⟩ + t ^ 2 / (1 + t) * f ⟨x - 1, 3, 1⟩ := by
    intro f; unfold Kt; rw [e1, e2, wgt_dn _ _ _ (by dsimp only; omega),
      wgt_up _ _ _ (by dsimp only; omega), qF ht, pF ht]
  have ib : iBot ⟨x, 2, 0⟩ = 0 := by unfold iBot; rw [if_neg]; dsimp only; omega
  have it : iTop ⟨x, 2, 0⟩ = 0 := by unfold iTop; rw [if_neg]; dsimp only; omega
  have ir : iRoot ⟨x, 2, 0⟩ = 0 := by
    unfold iRoot; rw [if_neg]; intro h; have := congrArg V3.b h; simp at this
  have U0 : UQ t ⟨x, 2, 0⟩ = t ^ ((x - 10) / 2) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have U1 : UQ t ⟨x + 1, 1, 1⟩ = t ^ ((x - 10) / 2) * t ^ 4 := zs hne _ _ 4 (by dsimp only; push_cast; omega)
  have U2 : UQ t ⟨x - 1, 3, 1⟩ = t ^ ((x - 10) / 2) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S0 : Psi t ⟨x, 2, 0⟩ = t ^ (-((x + 2) / 2)) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S1 : Psi t ⟨x + 1, 1, 1⟩ = t ^ (-((x + 2) / 2)) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S2 : Psi t ⟨x - 1, 3, 1⟩ = t ^ (-((x + 2) / 2)) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have F0' : Phi t ⟨x, 2, 0⟩ = t ^ (-(x / 2)) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have F1' : Phi t ⟨x + 1, 1, 1⟩ = t ^ (-(x / 2)) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have F2' : Phi t ⟨x - 1, 3, 1⟩ = t ^ (-(x / 2)) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have V0 : VQ t ⟨x, 2, 0⟩ = t ^ ((x - 6) / 2) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have V1 : VQ t ⟨x + 1, 1, 1⟩ = t ^ ((x - 6) / 2) * t ^ 3 := zs hne _ _ 3 (by dsimp only; push_cast; omega)
  have V2 : VQ t ⟨x - 1, 3, 1⟩ = t ^ ((x - 6) / 2) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have Y0 : yR ⟨x, 2, 0⟩ = 2 := by simp [yR]
  have Y1 : yR ⟨x + 1, 1, 1⟩ = 1 := by simp [yR]
  have Y2 : yR ⟨x - 1, 3, 1⟩ = 3 := by simp [yR]
  have L0 : Lam θ ζ ⟨x, 2, 0⟩ = θ ^ ((x - 4) / 2) * θ ^ 1 * ζ := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x - 2) / 2) ((x - 4) / 2) 1 (by push_cast; omega)]; norm_num
  have L1 : Lam θ ζ ⟨x + 1, 1, 1⟩ = θ ^ ((x - 4) / 2) * θ ^ 2 * 1 := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x + 1 - 1) / 2) ((x - 4) / 2) 2 (by push_cast; omega)]; norm_num
  have L2 : Lam θ ζ ⟨x - 1, 3, 1⟩ = θ ^ ((x - 4) / 2) * θ ^ 0 * ζ := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x - 1 - 3) / 2) ((x - 4) / 2) 0 (by push_cast; omega)]; norm_num
  have uu : 0 < t ^ ((x - 10) / 2) := zpow_pos h0 _
  have vv : 0 < t ^ ((x - 6) / 2) := zpow_pos h0 _
  have ll : 0 < θ ^ ((x - 4) / 2) := zpow_pos hθ0 _
  generalize t ^ ((x - 10) / 2) = u at *
  generalize t ^ (-((x + 2) / 2)) = ψ at *
  generalize t ^ (-(x / 2)) = φ at *
  generalize t ^ ((x - 6) / 2) = B at *
  generalize θ ^ ((x - 4) / 2) = l at *
  have hb0 : 0 ≤ b0 := by rw [P.hb0]; have := P.hζ; linarith
  have hζ := P.hζ; have hr := P.hζr
  constructor
  · simp only [hK]; simp only [U0, U1, U2]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, S0, S1, S2, ib]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, F0', F1', F2', S0, ib, it]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, Y0, Y1, Y2, ib, ir, it]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [V0, V1, V2, U0, ib, mul_zero, add_zero]
    have e2 : 1 / (t * (1 + t)) * (B * t ^ 3) + t ^ 2 / (1 + t) * (B * t ^ 0) = 2 * (B * t ^ 2) / (1 + t) := by
      field_simp; ring
    rw [e2, le_div_iff₀ (by positivity)]
    nlinarith [mul_pos vv h0]
  · simp only [hK]; simp only [V0, V1, V2, L0, L1, L2]
    have hK0 : 0 ≤ 1 / (t * (1 + t)) * (B * t ^ 3) + t ^ 2 / (1 + t) * (B * t ^ 0) := by positivity
    have e : 1 / (t * (1 + t)) * (B * t ^ 3 * (l * θ ^ 2 * 1)) + t ^ 2 / (1 + t) * (B * t ^ 0 * (l * θ ^ 0 * ζ)) =
        l * (θ ^ 2 + ζ) * (B * t ^ 2 / (1 + t)) := by field_simp
    have e2 : 1 / (t * (1 + t)) * (B * t ^ 3) + t ^ 2 / (1 + t) * (B * t ^ 0) = 2 * (B * t ^ 2 / (1 + t)) := by
      field_simp; ring
    rw [e, e2]
    have hq : 0 < B * t ^ 2 / (1 + t) := by positivity
    have : l * (θ ^ 2 + ζ) ≤ l * (2 * γ * θ * ζ) := mul_le_mul_of_nonneg_left hr ll.le
    nlinarith [mul_nonneg hb0 hq.le]

/-! ### bottom `(x,0,0)` -/

lemma facts_bottom {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) (x : ℤ) (hx : x ≥ 2) (hpx : x % 2 = 0) :
    Facts t θ ζ γ b0 ⟨x, 0, 0⟩ := by
  have ht := P.ht
  have h0 := t_pos ht; have hne := t_ne ht
  have hθ0 : 0 < θ := by linarith [P.hθ1]
  obtain ⟨e1, e2⟩ := ch_bottom x hx
  have hK : ∀ f : V3 → ℝ, Kt t f ⟨x, 0, 0⟩ =
      t ^ 2 / (1 + t) * f ⟨x + 1, 1, 1⟩ + t ^ 2 / (1 + t) * f ⟨x - 1, 1, 1⟩ := by
    intro f; unfold Kt; rw [e1, e2, wgt_up _ _ _ (by dsimp only; omega),
      wgt_up _ _ _ (by dsimp only; omega), pF ht]
  have ib : iBot ⟨x, 0, 0⟩ = 1 := by unfold iBot; rw [if_pos]; dsimp only; omega
  have it : iTop ⟨x, 0, 0⟩ = 0 := by unfold iTop; rw [if_neg]; dsimp only; omega
  have ir : iRoot ⟨x, 0, 0⟩ = 0 := by
    unfold iRoot; rw [if_neg]; intro h; have := congrArg V3.a h; simp at this; omega
  have U0 : UQ t ⟨x, 0, 0⟩ = t ^ ((x - 4) / 2) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have U1 : UQ t ⟨x + 1, 1, 1⟩ = t ^ ((x - 4) / 2) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have U2 : UQ t ⟨x - 1, 1, 1⟩ = t ^ ((x - 4) / 2) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S0 : Psi t ⟨x, 0, 0⟩ = t ^ (-(x / 2) - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have S1 : Psi t ⟨x + 1, 1, 1⟩ = t ^ (-(x / 2) - 1) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S2 : Psi t ⟨x - 1, 1, 1⟩ = t ^ (-(x / 2) - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have F0' : Phi t ⟨x, 0, 0⟩ = t ^ (-(x / 2) - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have F1' : Phi t ⟨x + 1, 1, 1⟩ = t ^ (-(x / 2) - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have F2' : Phi t ⟨x - 1, 1, 1⟩ = t ^ (-(x / 2) - 1) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have V0 : VQ t ⟨x, 0, 0⟩ = t ^ ((x - 4) / 2) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have V1 : VQ t ⟨x + 1, 1, 1⟩ = t ^ ((x - 4) / 2) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have V2 : VQ t ⟨x - 1, 1, 1⟩ = t ^ ((x - 4) / 2) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have Y0 : yR ⟨x, 0, 0⟩ = 0 := by simp [yR]
  have Y1 : yR ⟨x + 1, 1, 1⟩ = 1 := by simp [yR]
  have Y2 : yR ⟨x - 1, 1, 1⟩ = 1 := by simp [yR]
  have L0 : Lam θ ζ ⟨x, 0, 0⟩ = θ ^ ((x - 2) / 2) * θ ^ 1 * 1 := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x - 0) / 2) ((x - 2) / 2) 1 (by push_cast; omega)]; norm_num
  have L1 : Lam θ ζ ⟨x + 1, 1, 1⟩ = θ ^ ((x - 2) / 2) * θ ^ 1 * 1 := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x + 1 - 1) / 2) ((x - 2) / 2) 1 (by push_cast; omega)]; norm_num
  have L2 : Lam θ ζ ⟨x - 1, 1, 1⟩ = θ ^ ((x - 2) / 2) * θ ^ 0 * 1 := by
    unfold Lam; dsimp only
    rw [zs hθ0.ne' ((x - 1 - 1) / 2) ((x - 2) / 2) 0 (by push_cast; omega)]; norm_num
  have uu : 0 < t ^ ((x - 4) / 2) := zpow_pos h0 _
  have ll : 0 < θ ^ ((x - 2) / 2) := zpow_pos hθ0 _
  generalize t ^ ((x - 4) / 2) = u at *
  generalize t ^ (-(x / 2) - 1) = ψ at *
  generalize θ ^ ((x - 2) / 2) = l at *
  have hγ := P.hγ
  constructor
  · simp only [hK]; simp only [U0, U1, U2]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, S0, S1, S2, ib]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, F0', F1', F2', S0, ib, it]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, Y0, Y1, Y2, ib, ir, it]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [V0, V1, V2, U0, ib]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [V0, V1, V2, L0, L1, L2, hγ]
    have hb0 : 0 ≤ b0 := by rw [P.hb0]; have := P.hζ; linarith
    have hK0 : 0 ≤ t ^ 2 / (1 + t) * (u * t ^ 2) + t ^ 2 / (1 + t) * (u * t ^ 1) := by positivity
    have key : t * θ + 1 ≤ t + θ ^ 2 := by nlinarith [P.hθ1, P.hθb]
    have e : t ^ 2 / (1 + t) * (u * t ^ 2 * (l * θ ^ 1 * 1)) + t ^ 2 / (1 + t) * (u * t ^ 1 * (l * θ ^ 0 * 1)) =
        (u * l * t ^ 3 / (1 + t)) * (t * θ + 1) := by field_simp
    have e2 : (t / θ + θ) / (1 + t) * (l * θ ^ 1 * 1) *
        (t ^ 2 / (1 + t) * (u * t ^ 2) + t ^ 2 / (1 + t) * (u * t ^ 1)) =
        (u * l * t ^ 3 / (1 + t)) * (t + θ ^ 2) := by field_simp; ring
    rw [add_mul, e, e2]
    have : 0 ≤ u * l * t ^ 3 / (1 + t) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left key this, mul_nonneg hb0 hK0]

/-! ### triple tie `(x,x,x)` -/

lemma facts_triple {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) (x : ℤ) (hx : x ≥ 1) :
    Facts t θ ζ γ b0 ⟨x, x, x⟩ := by
  have ht := P.ht
  have h0 := t_pos ht; have hne := t_ne ht
  have hθ0 : 0 < θ := by linarith [P.hθ1]
  obtain ⟨e1, e2⟩ := ch_triple x hx
  have hK : ∀ f : V3 → ℝ, Kt t f ⟨x, x, x⟩ =
      1 / (t * (1 + t)) * f ⟨x + 1, x - 1, x - 1⟩ + t ^ 2 / (1 + t) * f ⟨x + 1, x + 1, x - 1⟩ := by
    intro f; unfold Kt; rw [e1, e2, wgt_dn _ _ _ (by dsimp only; omega),
      wgt_up _ _ _ (by dsimp only), qF ht, pF ht]
  have ib : iBot ⟨x, x, x⟩ = 0 := by unfold iBot; rw [if_neg]; dsimp only; omega
  have it : iTop ⟨x, x, x⟩ = 1 := by unfold iTop; rw [if_pos]; dsimp only; omega
  have ir : iRoot ⟨x, x, x⟩ = 0 := by
    unfold iRoot; rw [if_neg]; intro h; have := congrArg V3.a h; simp at this; omega
  have U0 : UQ t ⟨x, x, x⟩ = t ^ (-x - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have U1 : UQ t ⟨x + 1, x - 1, x - 1⟩ = t ^ (-x - 1) * t ^ 3 := zs hne _ _ 3 (by dsimp only; push_cast; omega)
  have U2 : UQ t ⟨x + 1, x + 1, x - 1⟩ = t ^ (-x - 1) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S0 : Psi t ⟨x, x, x⟩ = t ^ (-x - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have S1 : Psi t ⟨x + 1, x - 1, x - 1⟩ = t ^ (-x - 1) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have S2 : Psi t ⟨x + 1, x + 1, x - 1⟩ = t ^ (-x - 1) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have F0' : Phi t ⟨x, x, x⟩ = t ^ (-1 : ℤ) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have F1' : Phi t ⟨x + 1, x - 1, x - 1⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have F2' : Phi t ⟨x + 1, x + 1, x - 1⟩ = t ^ (-1 : ℤ) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have V0 : VQ t ⟨x, x, x⟩ = t ^ (-1 : ℤ) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have V1 : VQ t ⟨x + 1, x - 1, x - 1⟩ = t ^ (-1 : ℤ) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have V2 : VQ t ⟨x + 1, x + 1, x - 1⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have Y0 : yR ⟨x, x, x⟩ = (x : ℝ) := rfl
  have Y1 : yR ⟨x + 1, x - 1, x - 1⟩ = (x : ℝ) - 1 := by simp [yR]
  have Y2 : yR ⟨x + 1, x + 1, x - 1⟩ = (x : ℝ) + 1 := by simp [yR]
  have L0 : Lam θ ζ ⟨x, x, x⟩ = 1 := by unfold Lam; simp
  have L1 : Lam θ ζ ⟨x + 1, x - 1, x - 1⟩ = θ := by
    unfold Lam; dsimp only; rw [show (x + 1 - (x - 1)) / 2 = 1 by omega]; simp
  have L2 : Lam θ ζ ⟨x + 1, x + 1, x - 1⟩ = ζ := by
    unfold Lam; dsimp only; rw [show (x + 1 - (x + 1)) / 2 = 0 by omega, if_neg (by omega)]; simp
  have hφ := tinv_mul ht
  have uu : 0 < t ^ (-x - 1) := zpow_pos h0 _
  have vv : 0 < t ^ (-1 : ℤ) := zpow_pos h0 _
  generalize t ^ (-x - 1) = u at *
  generalize t ^ (-1 : ℤ) = φ at *
  have hb0 := P.hb0; have hζ := P.hζ; have hγ := P.γ_pos
  constructor
  · simp only [hK]; simp only [U0, U1, U2]
    have e : 1 / (t * (1 + t)) * (u * t ^ 3) + t ^ 2 / (1 + t) * (u * t ^ 0) = 2 * (u * t ^ 2) / (1 + t) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]; nlinarith [mul_pos uu h0]
  · simp only [hK]; simp only [U0, U1, U2, S0, S1, S2, ib, mul_zero, sub_zero]
    have e : 1 / (t * (1 + t)) * (u * t ^ 3 * (u * t ^ 1)) + t ^ 2 / (1 + t) * (u * t ^ 0 * (u * t ^ 0)) =
        u * u * t ^ 2 := by field_simp; ring
    have e2 : 1 / (t * (1 + t)) * (u * t ^ 3) + t ^ 2 / (1 + t) * (u * t ^ 0) = 2 * (u * t ^ 2) / (1 + t) := by
      field_simp; ring
    rw [e, e2, mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith [mul_pos (mul_pos uu uu) (pow_pos h0 2)]
  · simp only [hK]; simp only [U0, U1, U2, F0', F1', F2', S0, ib, it, mul_zero, add_zero, mul_one]
    have e : 1 / (t * (1 + t)) * (u * t ^ 3 * (φ * t ^ 0)) + t ^ 2 / (1 + t) * (u * t ^ 0 * (φ * t ^ 1)) =
        u * (φ * t) * t := by field_simp
    have e2 : 1 / (t * (1 + t)) * (u * t ^ 3) + t ^ 2 / (1 + t) * (u * t ^ 0) = 2 * (u * t ^ 2) / (1 + t) := by
      field_simp; ring
    rw [e, e2, pow_one, hφ]
    have : (1 - (t - 1) / (2 * t)) * (2 * (u * t ^ 2) / (1 + t)) = u * t := by field_simp; ring
    rw [this]; simp
  · simp only [hK]; simp only [U0, U1, U2, Y0, Y1, Y2, ib, ir, it]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [V0, V1, V2, ib, mul_zero, add_zero]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [V0, V1, V2, L0, L1, L2]
    have e2 : 1 / (t * (1 + t)) * (φ * t ^ 2) + t ^ 2 / (1 + t) * (φ * t ^ 0) = φ * t := by
      field_simp
    have e : 1 / (t * (1 + t)) * (φ * t ^ 2 * θ) + t ^ 2 / (1 + t) * (φ * t ^ 0 * ζ) =
        φ * t * ((θ + t * ζ) / (1 + t)) := by field_simp
    rw [e, e2, hb0]
    have h1 : (θ + t * ζ) / (1 + t) ≤ γ * 1 + (θ + ζ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hγ.le (by linarith : (0:ℝ) ≤ 1 + t), mul_nonneg hθ0.le h0.le]
    have h2 : 0 ≤ φ * t := by positivity
    rw [mul_comm (γ * 1 + (θ + ζ))]; exact mul_le_mul_of_nonneg_left h1 h2

/-! ### `(x,x,x-2)` -/

lemma facts_dtop {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) (x : ℤ) (hx : x ≥ 3) :
    Facts t θ ζ γ b0 ⟨x, x, x - 2⟩ := by
  have ht := P.ht
  have h0 := t_pos ht; have hne := t_ne ht
  have hθ0 : 0 < θ := by linarith [P.hθ1]
  obtain ⟨e1, e2⟩ := ch_dtop x hx
  have hK : ∀ f : V3 → ℝ, Kt t f ⟨x, x, x - 2⟩ =
      1 / (t * (1 + t)) * f ⟨x + 1, x - 1, x - 3⟩ + 1 / (t * (1 + t)) * f ⟨x + 1, x - 1, x - 1⟩ := by
    intro f; unfold Kt; rw [e1, e2, wgt_dn _ _ _ (by dsimp only; omega),
      wgt_dn _ _ _ (by dsimp only; omega), qF ht]
  have ib : iBot ⟨x, x, x - 2⟩ = 0 := by unfold iBot; rw [if_neg]; dsimp only; omega
  have it : iTop ⟨x, x, x - 2⟩ = 1 := by unfold iTop; rw [if_pos]; dsimp only; omega
  have ir : iRoot ⟨x, x, x - 2⟩ = 0 := by
    unfold iRoot; rw [if_neg]; intro h; have := congrArg V3.a h; simp at this; omega
  have U0 : UQ t ⟨x, x, x - 2⟩ = t ^ (-x) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have U1 : UQ t ⟨x + 1, x - 1, x - 3⟩ = t ^ (-x) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have U2 : UQ t ⟨x + 1, x - 1, x - 1⟩ = t ^ (-x) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have S0 : Psi t ⟨x, x, x - 2⟩ = t ^ (-x) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S1 : Psi t ⟨x + 1, x - 1, x - 3⟩ = t ^ (-x) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have S2 : Psi t ⟨x + 1, x - 1, x - 1⟩ = t ^ (-x) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have F0' : Phi t ⟨x, x, x - 2⟩ = t ^ (-1 : ℤ) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have F1' : Phi t ⟨x + 1, x - 1, x - 3⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have F2' : Phi t ⟨x + 1, x - 1, x - 1⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have V0 : VQ t ⟨x, x, x - 2⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by dsimp only; push_cast; omega)
  have V1 : VQ t ⟨x + 1, x - 1, x - 3⟩ = t ^ (-1 : ℤ) * t ^ 1 := zs hne _ _ 1 (by dsimp only; push_cast; omega)
  have V2 : VQ t ⟨x + 1, x - 1, x - 1⟩ = t ^ (-1 : ℤ) * t ^ 2 := zs hne _ _ 2 (by dsimp only; push_cast; omega)
  have Y0 : yR ⟨x, x, x - 2⟩ = (x : ℝ) := rfl
  have Y1 : yR ⟨x + 1, x - 1, x - 3⟩ = (x : ℝ) - 1 := by simp [yR]
  have Y2 : yR ⟨x + 1, x - 1, x - 1⟩ = (x : ℝ) - 1 := by simp [yR]
  have L0 : Lam θ ζ ⟨x, x, x - 2⟩ = ζ := by
    unfold Lam; dsimp only; rw [show (x - x) / 2 = 0 by omega, if_neg (by omega)]; simp
  have L1 : Lam θ ζ ⟨x + 1, x - 1, x - 3⟩ = θ * ζ := by
    unfold Lam; dsimp only; rw [show (x + 1 - (x - 1)) / 2 = 1 by omega, if_neg (by omega)]; simp
  have L2 : Lam θ ζ ⟨x + 1, x - 1, x - 1⟩ = θ := by
    unfold Lam; dsimp only; rw [show (x + 1 - (x - 1)) / 2 = 1 by omega]; simp
  have hφ := tinv_mul ht
  have uu : 0 < t ^ (-x) := zpow_pos h0 _
  have vv : 0 < t ^ (-1 : ℤ) := zpow_pos h0 _
  generalize t ^ (-x) = u at *
  generalize t ^ (-1 : ℤ) = φ at *
  have hb0 := P.hb0; have hζ := P.hζ; have hγ := P.γ_pos
  constructor
  · simp only [hK]; simp only [U0, U1, U2]
    have e : 1 / (t * (1 + t)) * (u * t ^ 2) + 1 / (t * (1 + t)) * (u * t ^ 2) = 2 * (u * t) / (1 + t) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]; nlinarith [mul_pos uu h0]
  · simp only [hK]; simp only [U0, U1, U2, S0, S1, S2, ib, mul_zero, sub_zero]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, U2, F0', F1', F2', S0, ib, it, mul_zero, add_zero, mul_one]
    have e : 1 / (t * (1 + t)) * (u * t ^ 2 * (φ * t ^ 0)) + 1 / (t * (1 + t)) * (u * t ^ 2 * (φ * t ^ 0)) =
        2 * u * (φ * t) / (1 + t) := by field_simp; ring
    have e2 : 1 / (t * (1 + t)) * (u * t ^ 2) + 1 / (t * (1 + t)) * (u * t ^ 2) = 2 * (u * t) / (1 + t) := by
      field_simp; ring
    rw [e, e2, pow_one, hφ]
    have : (1 - (t - 1) / (2 * t)) * (2 * (u * t) / (1 + t)) = u := by field_simp; ring
    rw [this, div_le_iff₀ (by linarith)]; nlinarith
  · simp only [hK]; simp only [U0, U1, U2, Y0, Y1, Y2, ib, ir, it]
    have e2 : 1 / (t * (1 + t)) * (u * t ^ 2) + 1 / (t * (1 + t)) * (u * t ^ 2) = 2 * (u * t) / (1 + t) := by
      field_simp; ring
    have e : 1 / (t * (1 + t)) * (u * t ^ 2 * ((x : ℝ) - 1)) + 1 / (t * (1 + t)) * (u * t ^ 2 * ((x : ℝ) - 1)) =
        ((x : ℝ) - 1) * (2 * (u * t) / (1 + t)) := by field_simp; ring
    rw [e, e2]
    have : 0 ≤ 2 * (u * t) / (1 + t) := by positivity
    have h1 : ((x : ℝ) - 1) ≤ (x : ℝ) - (t - 1) / (t + 1) + 2 * t / (t + 1) * (0 + 0) + (t - 1) / (t + 1) * 1 := by
      have : (t - 1) / (t + 1) * 1 - (t - 1) / (t + 1) = 0 := by ring
      linarith
    nlinarith
  · simp only [hK]; simp only [V0, V1, V2, ib, mul_zero, add_zero]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [V0, V1, V2, L0, L1, L2]
    have e2 : 1 / (t * (1 + t)) * (φ * t ^ 1) + 1 / (t * (1 + t)) * (φ * t ^ 2) = φ := by
      field_simp
    have e : 1 / (t * (1 + t)) * (φ * t ^ 1 * (θ * ζ)) + 1 / (t * (1 + t)) * (φ * t ^ 2 * θ) =
        φ * (θ * (ζ + t) / (1 + t)) := by field_simp
    rw [e, e2, hb0]
    have h1 : θ * (ζ + t) / (1 + t) ≤ γ * ζ + (θ + ζ) := by
      rw [div_le_iff₀ (by linarith)]
      have e : (γ * ζ + (θ + ζ)) * (1 + t) - θ * (ζ + t) = γ * ζ * (1 + t) + θ + ζ + ζ * (t - θ) := by
        ring
      have p1 : 0 ≤ γ * ζ * (1 + t) := by positivity
      have p2 : 0 ≤ ζ * (t - θ) := mul_nonneg hζ.le (by linarith [P.hθt])
      linarith
    rw [mul_comm (γ * ζ + (θ + ζ))]; exact mul_le_mul_of_nonneg_left h1 vv.le

/-! ### `(2,2,0)` -/

lemma facts_220 {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) : Facts t θ ζ γ b0 ⟨2, 2, 0⟩ := by
  have ht := P.ht
  have h0 := t_pos ht; have hne := t_ne ht
  have hθ0 : 0 < θ := by linarith [P.hθ1]
  obtain ⟨e1, e2⟩ := ch_220
  have hK : ∀ f : V3 → ℝ, Kt t f ⟨2, 2, 0⟩ =
      1 / (t * (1 + t)) * f ⟨3, 1, 1⟩ + 1 / (t * (1 + t)) * f ⟨3, 1, 1⟩ := by
    intro f; unfold Kt; rw [e1, e2, wgt_dn _ _ _ (by decide), qF ht]
  have ib : iBot ⟨2, 2, 0⟩ = 0 := by unfold iBot; rw [if_neg]; decide
  have it : iTop ⟨2, 2, 0⟩ = 1 := by unfold iTop; rw [if_pos]; decide
  have ir : iRoot ⟨2, 2, 0⟩ = 0 := by unfold iRoot; rw [if_neg]; decide
  have U0 : UQ t ⟨2, 2, 0⟩ = t ^ (-2 : ℤ) * t ^ 0 := zs hne _ _ 0 (by decide)
  have U1 : UQ t ⟨3, 1, 1⟩ = t ^ (-2 : ℤ) * t ^ 2 := zs hne _ _ 2 (by decide)
  have S0 : Psi t ⟨2, 2, 0⟩ = t ^ (-2 : ℤ) * t ^ 0 := zs hne _ _ 0 (by decide)
  have S1 : Psi t ⟨3, 1, 1⟩ = t ^ (-2 : ℤ) * t ^ 0 := zs hne _ _ 0 (by decide)
  have F0' : Phi t ⟨2, 2, 0⟩ = t ^ (-1 : ℤ) * t ^ 1 := zs hne _ _ 1 (by decide)
  have F1' : Phi t ⟨3, 1, 1⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by decide)
  have V0 : VQ t ⟨2, 2, 0⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by decide)
  have V1 : VQ t ⟨3, 1, 1⟩ = t ^ (-1 : ℤ) * t ^ 2 := zs hne _ _ 2 (by decide)
  have Y0 : yR ⟨2, 2, 0⟩ = 2 := by simp [yR]
  have Y1 : yR ⟨3, 1, 1⟩ = 1 := by simp [yR]
  have L0 : Lam θ ζ ⟨2, 2, 0⟩ = ζ := by unfold Lam; norm_num
  have L1 : Lam θ ζ ⟨3, 1, 1⟩ = θ := by unfold Lam; norm_num
  have hφ := tinv_mul ht
  have uu : 0 < t ^ (-2 : ℤ) := zpow_pos h0 _
  have vv : 0 < t ^ (-1 : ℤ) := zpow_pos h0 _
  generalize t ^ (-2 : ℤ) = u at *
  generalize t ^ (-1 : ℤ) = φ at *
  have hb0 := P.hb0; have hζ := P.hζ; have hγ := P.γ_pos
  have e2 : 1 / (t * (1 + t)) * (u * t ^ 2) + 1 / (t * (1 + t)) * (u * t ^ 2) = 2 * (u * t) / (1 + t) := by
    field_simp; ring
  constructor
  · simp only [hK]; simp only [U0, U1]
    rw [e2, le_div_iff₀ (by positivity)]; nlinarith [mul_pos uu h0]
  · simp only [hK]; simp only [U0, U1, S0, S1, ib, mul_zero, sub_zero]; field_simp; ring_nf; exact le_refl _
  · simp only [hK]; simp only [U0, U1, F0', F1', S0, ib, it, mul_zero, add_zero, mul_one]
    have e : 1 / (t * (1 + t)) * (u * t ^ 2 * (φ * t ^ 0)) + 1 / (t * (1 + t)) * (u * t ^ 2 * (φ * t ^ 0)) =
        2 * u * (φ * t) / (1 + t) := by field_simp; norm_num
    rw [e, e2, pow_one, hφ]
    have : (1 - (t - 1) / (2 * t)) * (2 * (u * t) / (1 + t)) = u := by field_simp; ring
    rw [this, div_le_iff₀ (by linarith)]; nlinarith
  · simp only [hK]; simp only [U0, U1, Y0, Y1, ib, ir, it]
    have e : 1 / (t * (1 + t)) * (u * t ^ 2 * 1) + 1 / (t * (1 + t)) * (u * t ^ 2 * 1) =
        1 * (2 * (u * t) / (1 + t)) := by rw [one_mul, ← e2]; ring
    rw [e, e2]
    have : 0 ≤ 2 * (u * t) / (1 + t) := by positivity
    have h1 : (1 : ℝ) ≤ 2 - (t - 1) / (t + 1) + 2 * t / (t + 1) * (0 + 0) + (t - 1) / (t + 1) * 1 := by
      have : (t - 1) / (t + 1) * 1 - (t - 1) / (t + 1) = 0 := by ring
      linarith
    nlinarith
  · simp only [hK]; simp only [V0, V1, ib, mul_zero, add_zero]
    have e : 1 / (t * (1 + t)) * (φ * t ^ 2) + 1 / (t * (1 + t)) * (φ * t ^ 2) = 2 * (φ * t) / (1 + t) := by
      field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]; nlinarith [mul_pos vv h0]
  · simp only [hK]; simp only [V0, V1, L0, L1]
    have e : 1 / (t * (1 + t)) * (φ * t ^ 2 * θ) + 1 / (t * (1 + t)) * (φ * t ^ 2 * θ) =
        θ * (2 * (φ * t) / (1 + t)) := by field_simp; ring
    have e' : 1 / (t * (1 + t)) * (φ * t ^ 2) + 1 / (t * (1 + t)) * (φ * t ^ 2) = 2 * (φ * t) / (1 + t) := by
      field_simp; ring
    rw [e, e', hb0]
    have : 0 ≤ 2 * (φ * t) / (1 + t) := by positivity
    have h1 : θ ≤ γ * ζ + (θ + ζ) := by nlinarith [mul_pos hγ hζ]
    exact mul_le_mul_of_nonneg_right h1 this

/-! ### the root -/

lemma facts_root {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) : Facts t θ ζ γ b0 0 := by
  have ht := P.ht
  have h0 := t_pos ht; have hne := t_ne ht
  have hK : ∀ f : V3 → ℝ, Kt t f 0 =
      t ^ 2 / (1 + t) * f ⟨1, 1, 1⟩ + t ^ 2 / (1 + t) * f ⟨1, 1, 1⟩ := by
    intro f; unfold Kt; rw [c_zero.1, c_zero.2, wgt_up _ _ _ (by decide), pF ht]
  have ib : iBot 0 = 0 := by unfold iBot; rw [if_neg]; decide
  have it : iTop 0 = 0 := by unfold iTop; rw [if_neg]; decide
  have ir : iRoot 0 = 1 := by unfold iRoot; rw [if_pos rfl]
  have U0 : UQ t 0 = t ^ (-1 : ℤ) * t ^ 1 := zs hne _ _ 1 (by decide)
  have U1 : UQ t ⟨1, 1, 1⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by decide)
  have S0 : Psi t 0 = t ^ (-1 : ℤ) * t ^ 1 := zs hne _ _ 1 (by decide)
  have S1 : Psi t ⟨1, 1, 1⟩ = t ^ (-1 : ℤ) * t ^ 0 := zs hne _ _ 0 (by decide)
  have F0' : Phi t 0 = 1 := by unfold Phi; simp
  have F1' : Phi t ⟨1, 1, 1⟩ = 1 := by unfold Phi; simp
  have V0 : VQ t 0 = 1 := by unfold VQ; simp
  have V1 : VQ t ⟨1, 1, 1⟩ = 1 := by unfold VQ; norm_num
  have Y0 : yR 0 = 0 := by simp [yR]
  have Y1 : yR ⟨1, 1, 1⟩ = 1 := by simp [yR]
  have L0 : Lam θ ζ 0 = 1 := by unfold Lam; simp
  have L1 : Lam θ ζ ⟨1, 1, 1⟩ = 1 := by unfold Lam; norm_num
  have hφ := tinv_mul ht
  have vv : 0 < t ^ (-1 : ℤ) := zpow_pos h0 _
  generalize t ^ (-1 : ℤ) = φ at *
  have hb0 := P.hb0; have hζ := P.hζ; have hγ := P.γ_pos; have hθ := P.hθ1
  have e2 : t ^ 2 / (1 + t) * (φ * t ^ 0) + t ^ 2 / (1 + t) * (φ * t ^ 0) = 2 * (φ * t) * t / (1 + t) := by
    field_simp; ring
  constructor
  · simp only [hK]; simp only [U0, U1]
    rw [e2, hφ, le_div_iff₀ (by positivity)]; nlinarith [mul_pos vv h0]
  · simp only [hK]; simp only [U0, U1, S0, S1, ib, mul_zero, sub_zero]
    have e : t ^ 2 / (1 + t) * (φ * t ^ 0 * (φ * t ^ 0)) + t ^ 2 / (1 + t) * (φ * t ^ 0 * (φ * t ^ 0)) =
        φ * (2 * (φ * t) * t / (1 + t)) := by field_simp; ring
    rw [e, e2]
    have : 0 ≤ 2 * (φ * t) * t / (1 + t) := by positivity
    have h1 : φ ≤ φ * t ^ 1 := by rw [pow_one]; nlinarith
    exact mul_le_mul_of_nonneg_right h1 this
  · simp only [hK]; simp only [U0, U1, F0', F1', S0, ib, it, mul_zero, add_zero, sub_zero, mul_one]
    exact le_of_eq (by ring)
  · simp only [hK]; simp only [U0, U1, Y0, Y1, ib, ir, it]
    have e : t ^ 2 / (1 + t) * (φ * t ^ 0 * 1) + t ^ 2 / (1 + t) * (φ * t ^ 0 * 1) =
        1 * (2 * (φ * t) * t / (1 + t)) := by field_simp; ring
    rw [e, e2]
    have : 0 ≤ 2 * (φ * t) * t / (1 + t) := by positivity
    have h1 : (1 : ℝ) ≤ 0 - (t - 1) / (t + 1) + 2 * t / (t + 1) * (0 + 1) + (t - 1) / (t + 1) * 0 := by
      have : 2 * t / (t + 1) * (0 + 1) - (t - 1) / (t + 1) = 1 := by field_simp; ring
      linarith
    exact mul_le_mul_of_nonneg_right h1 this
  · simp only [hK]; simp only [V0, V1, ib, mul_zero, add_zero]
    rw [show t ^ 2 / (1 + t) * 1 + t ^ 2 / (1 + t) * 1 = 2 * t ^ 2 / (1 + t) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  · simp only [hK]; simp only [V0, V1, L0, L1]
    have : 0 ≤ t ^ 2 / (1 + t) * 1 + t ^ 2 / (1 + t) * 1 := by positivity
    rw [show t ^ 2 / (1 + t) * (1 * 1) + t ^ 2 / (1 + t) * (1 * 1) =
      1 * (t ^ 2 / (1 + t) * 1 + t ^ 2 / (1 + t) * 1) by ring]
    apply mul_le_mul_of_nonneg_right _ this
    rw [hb0]; nlinarith

/-- **All one-step facts** on reachable states and the root. -/
theorem facts_all {t θ ζ γ b0 : ℝ} (P : Par3 t θ ζ γ b0) (s : V3) (hs : RZ s) :
    Facts t θ ζ γ b0 s := by
  rcases hs with rfl | hs
  · exact facts_root P
  rcases types s hs with ⟨x, y, z, rfl, h1, h2, h3, -, -, -⟩ | ⟨x, rfl, hx, hp⟩ | ⟨x, rfl, hx, hp⟩ |
    ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩ | rfl
  · exact facts_bulk P x y z h1 h2 h3
  · exact facts_reset P x hx hp
  · exact facts_bottom P x hx hp
  · exact facts_triple P x hx
  · exact facts_dtop P x hx
  · exact facts_220 P

end MM33Q3
