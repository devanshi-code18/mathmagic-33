import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 31 of 40: entries 6788500 … 7130499. -/
def certG16p31 : String := include_str "../../../certs/split/g16.part31.neg"

/-- Part 31 is accepted (compiled evaluation). -/
theorem g16_part_31 : partOK 16 tabG16.look 10934351 certG16p31 6788500 342000 = true := by native_decide

end NoisyTournament.LB.GCert
