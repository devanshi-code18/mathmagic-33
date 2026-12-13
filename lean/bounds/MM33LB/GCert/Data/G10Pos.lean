import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's positive certificate for K = 10 (certs/g10.pos, sha256 in certs/SOURCE.txt). -/
def certG10pos : String := include_str "../../../certs/g10.pos"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g10_pos_check : checkPos 10 21 (parsePos certG10pos) = true := by native_decide

theorem g10_ge : 21 ≤ gNR 10 := le_gNR_of_checkPos g10_pos_check

end NoisyTournament.LB.GCert
