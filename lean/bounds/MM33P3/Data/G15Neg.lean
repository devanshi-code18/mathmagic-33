import MM33LB.GCert.Check
import MM33P3.Data.G15NegChunk0
import MM33P3.Data.G15NegChunk1
import MM33P3.Data.G15NegChunk2
import MM33P3.Data.G15NegChunk3

namespace NoisyTournament.LB.GCert

/-- `g(15) < 40`: all 4 interleaved chunks of the refutation certificate are accepted. -/
theorem g15_lt : gNR 15 < 40 :=
  gNR_lt_of_negChunksMod (n := 4) (by norm_num) fun r hr => by
    interval_cases r <;> first  | exact g15_neg_chunk_0 | exact g15_neg_chunk_1 | exact g15_neg_chunk_2 | exact g15_neg_chunk_3

end NoisyTournament.LB.GCert
