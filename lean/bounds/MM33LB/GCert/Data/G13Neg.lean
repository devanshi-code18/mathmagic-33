import MM33LB.GCert.Check
import MM33LB.GCert.Data.G13NegChunk0
import MM33LB.GCert.Data.G13NegChunk1
import MM33LB.GCert.Data.G13NegChunk2
import MM33LB.GCert.Data.G13NegChunk3
import MM33LB.GCert.Data.G13NegChunk4
import MM33LB.GCert.Data.G13NegChunk5

namespace NoisyTournament.LB.GCert

/-- `g(13) < 32`: all 6 interleaved chunks of the refutation certificate are accepted. -/
theorem g13_lt : gNR 13 < 32 :=
  gNR_lt_of_negChunksMod (n := 6) (by norm_num) fun r hr => by
    interval_cases r <;> first | exact g13_neg_chunk_0 | exact g13_neg_chunk_1 | exact g13_neg_chunk_2 | exact g13_neg_chunk_3 | exact g13_neg_chunk_4 | exact g13_neg_chunk_5

end NoisyTournament.LB.GCert
