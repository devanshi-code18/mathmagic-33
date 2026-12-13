import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 17 of 40: entries 2740000 … 2983999. -/
def certG16p17 : String := include_str "../../../certs/split/g16.part17.neg"

/-- Part 17 is accepted (compiled evaluation). -/
theorem g16_part_17 : partOK 16 tabG16.look 10934351 certG16p17 2740000 244000 = true := by native_decide

end NoisyTournament.LB.GCert
