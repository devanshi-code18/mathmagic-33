import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 8 (certs/g8.pos, sha256 in certs/SOURCE.txt). -/
def certG8pos : String := include_str "../../../certs/g8.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g8_pos_check : checkPos 8 14 (parsePos certG8pos) = true := by native_decide

theorem g8_ge : 14 ≤ gNR 8 := le_gNR_of_checkPos g8_pos_check

end NoisyTournament.LB.GCert
