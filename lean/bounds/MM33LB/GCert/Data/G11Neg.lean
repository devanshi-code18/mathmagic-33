import MM33LB.GCert.Check

namespace NoisyTournament.LB.GCert

/-- T4's negative certificate for K = 11 (certs/g11.neg, sha256 in certs/SOURCE.txt). -/
def certG11neg : String := include_str "../../../certs/g11.neg"

/-- The verified checker accepts the certificate (compiled evaluation). -/
theorem g11_neg_check : checkNeg 11 25 (parseNeg certG11neg) = true := by native_decide

theorem g11_lt : gNR 11 < 25 := gNR_lt_of_checkNeg g11_neg_check

end NoisyTournament.LB.GCert
