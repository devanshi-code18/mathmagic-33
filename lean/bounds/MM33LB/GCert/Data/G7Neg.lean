import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's negative certificate for K = 7 (certs/g7.neg, sha256 in certs/SOURCE.txt). -/
def certG7neg : String := include_str "../../../certs/g7.neg"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g7_neg_check : checkNeg 7 12 (parseNeg certG7neg) = true := by native_decide

theorem g7_lt : gNR 7 < 12 := gNR_lt_of_checkNeg g7_neg_check

end NoisyTournament.LB.GCert
