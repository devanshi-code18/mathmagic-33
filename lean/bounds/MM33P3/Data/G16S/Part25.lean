import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 25 of 40: entries 4858000 … 5153499. -/
def certG16p25 : String := include_str "../../../certs/split/g16.part25.neg"

/-- Part 25 is accepted (compiled evaluation). -/
theorem g16_part_25 : partOK 16 tabG16.look 10934351 certG16p25 4858000 295500 = true := by native_decide

end NoisyTournament.LB.GCert
