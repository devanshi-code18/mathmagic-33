import MM33P3.Data.G14Pos
import MM33P3.Data.G14Neg
import MM33P3.Data.G15Pos
import MM33P3.Data.G15Neg
import MM33P3.Poset.Sum

/-!
# P3: `g(14) = 35`, `g(15) = 39`, `g(16) ≥ 43`

* `g(14)`, `g(15)`: T4's positive certificates (`checkPos`, one compiled evaluation each) and
  refutation certificates (LB's interleaved chunked check `negChunkModOK`, 8 and 4 chunks).
* `g(16) ≥ g(15) + ⌊log₂ 16⌋ = 43` by L4 (kernel, from `g(15) ≥ 39`).
* `47 ≤ g(17) ≤ 48`: L4 from `g(16) ≥ 43`, and counting.
-/

namespace NoisyTournament.P3

open NoisyTournament.LB NoisyTournament.LB.GCert

theorem g14_eq : gNR 14 = 35 := by
  have := g14_ge; have := g14_lt; omega

theorem g15_eq : gNR 15 = 39 := by
  have := g15_ge; have := g15_lt; omega

/-- `g(16) ≥ 43`, from `g(15) ≥ 39` and L4 (`⌊log₂ 16⌋ = 4`). -/
theorem g16_ge : 43 ≤ gNR 16 := by
  have h : gNR 15 + Nat.log 2 16 ≤ gNR 16 := gNR_succ_ge 15
  have h4 : Nat.log 2 16 = 4 := by
    rw [show 16 = 2 ^ 4 by norm_num, Nat.log_pow (by norm_num)]
  have := g15_ge
  omega

/-- `47 ≤ g(17) ≤ 48`: L4 from `g(16) = 43` (`⌊log₂ 17⌋ = 4`), and counting (`17! < 2^49`). -/
theorem g17_bounds : 47 ≤ gNR 17 ∧ gNR 17 ≤ 48 := by
  constructor
  · have h : gNR 16 + Nat.log 2 17 ≤ gNR 17 := gNR_succ_ge 16
    have h4 : Nat.log 2 17 = 4 := by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num
    have := g16_ge
    omega
  · have : gNR 17 < 49 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
    omega

end NoisyTournament.P3
