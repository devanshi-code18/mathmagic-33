import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 9 (certs/g9.pos, sha256 in certs/SOURCE.txt). -/
def certG9pos : String := include_str "../../../certs/g9.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g9_pos_check : checkPos 9 18 (parsePos certG9pos) = true := by native_decide

theorem g9_ge : 18 ≤ gNR 9 := le_gNR_of_checkPos g9_pos_check

end NoisyTournament.LB.GCert
