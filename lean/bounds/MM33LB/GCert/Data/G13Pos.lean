import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 13 (regenerated with `gsearch 13 26 -1`;
certs/g13.pos, sha256 5ac1fb58..., as in T4's notes). -/
def certG13pos : String := include_str "../../../certs/g13.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g13_pos_check : checkPos 13 31 (parsePos certG13pos) = true := by native_decide

theorem g13_ge : 31 ≤ gNR 13 := le_gNR_of_checkPos g13_pos_check

/-- Counting: `2^33 > 13!`. -/
theorem g13_le : gNR 13 ≤ 32 := by
  have : gNR 13 < 33 := gNR_lt_of_factorial (by norm_num [Nat.factorial])
  omega

end NoisyTournament.LB.GCert
