import MM33LB.GCert.Check
import MM33P3.Data.G14NegChunk0
import MM33P3.Data.G14NegChunk1
import MM33P3.Data.G14NegChunk2
import MM33P3.Data.G14NegChunk3
import MM33P3.Data.G14NegChunk4
import MM33P3.Data.G14NegChunk5
import MM33P3.Data.G14NegChunk6
import MM33P3.Data.G14NegChunk7

namespace NoisyTournament.LB.GCert

/-- `g(14) < 36`: all 8 interleaved chunks of the refutation certificate are accepted. -/
theorem g14_lt : gNR 14 < 36 :=
  gNR_lt_of_negChunksMod (n := 8) (by norm_num) fun r hr => by
    interval_cases r <;> first  | exact g14_neg_chunk_0 | exact g14_neg_chunk_1 | exact g14_neg_chunk_2 | exact g14_neg_chunk_3 | exact g14_neg_chunk_4 | exact g14_neg_chunk_5 | exact g14_neg_chunk_6 | exact g14_neg_chunk_7

end NoisyTournament.LB.GCert
