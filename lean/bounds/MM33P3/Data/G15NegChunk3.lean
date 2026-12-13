import LBCore.Checker
import MM33P3.Data.G15NegData

namespace NoisyTournament.LB.GCert

/-- Interleaved chunk 3 of 4 of the K = 15 refutation certificate (compiled evaluation). -/
theorem g15_neg_chunk_3 : negChunkModOK 15 40 certG15neg 3 4 = true := by native_decide

end NoisyTournament.LB.GCert
