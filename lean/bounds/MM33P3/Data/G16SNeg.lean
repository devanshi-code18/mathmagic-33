import MM33P3.GCert.Split
import MM33P3.Data.G16S.Part0
import MM33P3.Data.G16S.Part1
import MM33P3.Data.G16S.Part2
import MM33P3.Data.G16S.Part3
import MM33P3.Data.G16S.Part4
import MM33P3.Data.G16S.Part5
import MM33P3.Data.G16S.Part6
import MM33P3.Data.G16S.Part7
import MM33P3.Data.G16S.Part8
import MM33P3.Data.G16S.Part9
import MM33P3.Data.G16S.Part10
import MM33P3.Data.G16S.Part11
import MM33P3.Data.G16S.Part12
import MM33P3.Data.G16S.Part13
import MM33P3.Data.G16S.Part14
import MM33P3.Data.G16S.Part15
import MM33P3.Data.G16S.Part16
import MM33P3.Data.G16S.Part17
import MM33P3.Data.G16S.Part18
import MM33P3.Data.G16S.Part19
import MM33P3.Data.G16S.Part20
import MM33P3.Data.G16S.Part21
import MM33P3.Data.G16S.Part22
import MM33P3.Data.G16S.Part23
import MM33P3.Data.G16S.Part24
import MM33P3.Data.G16S.Part25
import MM33P3.Data.G16S.Part26
import MM33P3.Data.G16S.Part27
import MM33P3.Data.G16S.Part28
import MM33P3.Data.G16S.Part29
import MM33P3.Data.G16S.Part30
import MM33P3.Data.G16S.Part31
import MM33P3.Data.G16S.Part32
import MM33P3.Data.G16S.Part33
import MM33P3.Data.G16S.Part34
import MM33P3.Data.G16S.Part35
import MM33P3.Data.G16S.Part36
import MM33P3.Data.G16S.Part37
import MM33P3.Data.G16S.Part38
import MM33P3.Data.G16S.Part39

namespace NoisyTournament.LB.GCert

/-- `g(16) < 44` from the split refutation certificate (10934351 entries, 40 parts, each one
compiled evaluation; soundness `gNR_lt_of_split`, kernel). -/
theorem g16_lt_split : gNR 16 < 44 := by
  refine gNR_lt_of_split g16_split_head [(0, 58500), (58500, 89000), (147500, 104000), (251500, 124500), (376000, 125000), (501000, 150000), (651000, 151500), (802500, 151000), (953500, 178500), (1132000, 179000), (1311000, 179500), (1490500, 180000), (1670500, 210000), (1880500, 215500), (2096000, 216000), (2312000, 215500), (2527500, 212500), (2740000, 244000), (2984000, 255000), (3239000, 253000), (3492000, 253500), (3745500, 250500), (3996000, 266000), (4262000, 296500), (4558500, 299500), (4858000, 295500), (5153500, 296000), (5449500, 300500), (5750000, 346000), (6096000, 346000), (6442000, 346500), (6788500, 342000), (7130500, 387500), (7518000, 402000), (7920000, 400500), (8320500, 428000), (8748500, 462000), (9210500, 491500), (9702000, 544000), (10246000, 688351)] (by decide) ?_
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_0⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_1⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_2⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_3⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_4⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_5⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_6⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_7⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_8⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_9⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_10⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_11⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_12⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_13⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_14⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_15⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_16⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_17⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_18⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_19⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_20⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_21⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_22⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_23⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_24⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_25⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_26⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_27⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_28⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_29⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_30⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_31⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_32⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_33⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_34⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_35⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_36⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_37⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_38⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨_, g16_part_39⟩
  nomatch hp

end NoisyTournament.LB.GCert
