import LBCore.Checker
import MM33LB.GCert.Data.G13NegData

namespace NoisyTournament.LB.GCert

/-- Interleaved chunk 0 of 6 of the K = 13 refutation certificate (compiled evaluation). -/
theorem g13_neg_chunk_0 : negChunkModOK 13 32 certG13neg 0 6 = true := by native_decide

end NoisyTournament.LB.GCert
