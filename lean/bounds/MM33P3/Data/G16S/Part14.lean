import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 14 of 40: entries 2096000 … 2311999. -/
def certG16p14 : String := include_str "../../../certs/split/g16.part14.neg"

/-- Part 14 is accepted (compiled evaluation). -/
theorem g16_part_14 : partOK 16 tabG16.look 10934351 certG16p14 2096000 216000 = true := by native_decide

end NoisyTournament.LB.GCert
