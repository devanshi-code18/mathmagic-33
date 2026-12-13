import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 10 of 40: entries 1311000 … 1490499. -/
def certG16p10 : String := include_str "../../../certs/split/g16.part10.neg"

/-- Part 10 is accepted (compiled evaluation). -/
theorem g16_part_10 : partOK 16 tabG16.look 10934351 certG16p10 1311000 179500 = true := by native_decide

end NoisyTournament.LB.GCert
