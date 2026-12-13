import LBCore.Checker
import MM33LB.GCert.Data.G13NegData

namespace NoisyTournament.LB.GCert

/-- Interleaved chunk 2 of 6 of the K = 13 refutation certificate (compiled evaluation). -/
theorem g13_neg_chunk_2 : negChunkModOK 13 32 certG13neg 2 6 = true := by native_decide

end NoisyTournament.LB.GCert
