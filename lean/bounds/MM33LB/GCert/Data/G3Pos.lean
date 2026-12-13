import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 3 (certs/g3.pos, sha256 in certs/SOURCE.txt). -/
def certG3pos : String := include_str "../../../certs/g3.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g3_pos_check : checkPos 3 2 (parsePos certG3pos) = true := by native_decide

theorem g3_ge : 2 ≤ gNR 3 := le_gNR_of_checkPos g3_pos_check

end NoisyTournament.LB.GCert
