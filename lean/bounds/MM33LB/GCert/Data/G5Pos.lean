import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 5 (certs/g5.pos, sha256 in certs/SOURCE.txt). -/
def certG5pos : String := include_str "../../../certs/g5.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g5_pos_check : checkPos 5 6 (parsePos certG5pos) = true := by native_decide

theorem g5_ge : 6 ≤ gNR 5 := le_gNR_of_checkPos g5_pos_check

end NoisyTournament.LB.GCert
