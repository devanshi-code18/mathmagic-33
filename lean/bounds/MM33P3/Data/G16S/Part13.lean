import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 13 of 40: entries 1880500 … 2095999. -/
def certG16p13 : String := include_str "../../../certs/split/g16.part13.neg"

/-- Part 13 is accepted (compiled evaluation). -/
theorem g16_part_13 : partOK 16 tabG16.look 10934351 certG16p13 1880500 215500 = true := by native_decide

end NoisyTournament.LB.GCert
