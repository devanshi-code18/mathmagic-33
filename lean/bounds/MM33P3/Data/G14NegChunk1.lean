import LBCore.Checker
import MM33P3.Data.G14NegData

namespace NoisyTournament.LB.GCert

/-- Interleaved chunk 1 of 8 of the K = 14 refutation certificate (compiled evaluation). -/
theorem g14_neg_chunk_1 : negChunkModOK 14 36 certG14neg 1 8 = true := by native_decide

end NoisyTournament.LB.GCert
