module
public import G17M.Data.G15PosM
public import G17M.PosetSum
/-! `g(17) = 47` from `g(17) < 48`: the lower bound `g(17) ≥ 47` from `g(15) ≥ 39` and L4 twice (module copies). -/

namespace NoisyTournament.LB.G17
public theorem g17_eq_of (b : gNR 17 < 48) : gNR 17 = 47 := by
  have h16 : gNR 15 + Nat.log 2 (15 + 1) ≤ gNR (15 + 1) := P3.G17.gNR_succ_ge 15
  have h17 : gNR 16 + Nat.log 2 (16 + 1) ≤ gNR (16 + 1) := P3.G17.gNR_succ_ge 16
  have l16 : Nat.log 2 (15 + 1) = 4 := by
    rw [show 15 + 1 = 2 ^ 4 by norm_num, Nat.log_pow (by norm_num)]
  have l17 : Nat.log 2 (16 + 1) = 4 := by rw [Nat.log_eq_iff (by norm_num)]; norm_num
  have a := g15_geM
  simp only [show (15 : ℕ) + 1 = 16 from rfl, show (16 : ℕ) + 1 = 17 from rfl] at h16 h17 l16 l17
  omega
end NoisyTournament.LB.G17
