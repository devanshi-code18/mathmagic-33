import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 21 of 40: entries 3745500 … 3995999. -/
def certG16p21 : String := include_str "../../../certs/split/g16.part21.neg"

/-- Part 21 is accepted (compiled evaluation). -/
theorem g16_part_21 : partOK 16 tabG16.look 10934351 certG16p21 3745500 250500 = true := by native_decide

end NoisyTournament.LB.GCert
