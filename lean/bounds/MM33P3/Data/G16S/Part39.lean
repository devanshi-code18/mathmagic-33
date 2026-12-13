import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 39 of 40: entries 10246000 … 10934350. -/
def certG16p39 : String := include_str "../../../certs/split/g16.part39.neg"

/-- Part 39 is accepted (compiled evaluation). -/
theorem g16_part_39 : partOK 16 tabG16.look 10934351 certG16p39 10246000 688351 = true := by native_decide

end NoisyTournament.LB.GCert
