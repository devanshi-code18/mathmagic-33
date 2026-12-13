import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 22 of 40: entries 3996000 … 4261999. -/
def certG16p22 : String := include_str "../../../certs/split/g16.part22.neg"

/-- Part 22 is accepted (compiled evaluation). -/
theorem g16_part_22 : partOK 16 tabG16.look 10934351 certG16p22 3996000 266000 = true := by native_decide

end NoisyTournament.LB.GCert
