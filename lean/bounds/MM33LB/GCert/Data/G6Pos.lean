import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 6 (certs/g6.pos, sha256 in certs/SOURCE.txt). -/
def certG6pos : String := include_str "../../../certs/g6.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g6_pos_check : checkPos 6 9 (parsePos certG6pos) = true := by native_decide

theorem g6_ge : 9 ≤ gNR 6 := le_gNR_of_checkPos g6_pos_check

end NoisyTournament.LB.GCert
