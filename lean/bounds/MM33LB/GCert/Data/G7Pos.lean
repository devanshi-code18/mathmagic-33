import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 7 (certs/g7.pos, sha256 in certs/SOURCE.txt). -/
def certG7pos : String := include_str "../../../certs/g7.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g7_pos_check : checkPos 7 11 (parsePos certG7pos) = true := by native_decide

theorem g7_ge : 11 ≤ gNR 7 := le_gNR_of_checkPos g7_pos_check

end NoisyTournament.LB.GCert
