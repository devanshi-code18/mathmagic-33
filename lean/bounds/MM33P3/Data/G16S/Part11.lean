import P3Core.Split
import MM33P3.Data.G16S.Info

namespace NoisyTournament.LB.GCert

/-- Part 11 of 40: entries 1490500 … 1670499. -/
def certG16p11 : String := include_str "../../../certs/split/g16.part11.neg"

/-- Part 11 is accepted (compiled evaluation). -/
theorem g16_part_11 : partOK 16 tabG16.look 10934351 certG16p11 1490500 180000 = true := by native_decide

end NoisyTournament.LB.GCert
