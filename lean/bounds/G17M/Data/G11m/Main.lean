module

public import G17M.Data.G11m.T
meta import G17M.Data.G11m.T
meta import G17MCore.AllPairs
public import G17M.Data.G11m.X0
public import G17M.Data.G11m.X1
meta import G17M.Data.G11m.X0
meta import G17M.Data.G11m.X1
public import G17M.Data.G11m.M0
public import G17M.Data.G11m.M1
public import G17M.Data.G11m.M2
public import G17M.Data.G11m.M3

/-! Top certificate of the sharded refutation `g11m` (162 entries, 126 shard roots in 4 modules)
and the assembly theorem. Only the shard modules' public theorems are used. -/

namespace NoisyTournament.LB.G17

def g11mTcert : String := include_str "../../../certs/g11m/top.neg"
@[expose] def g11mJ0_2 : List Nat := g11mI0 ++ g11mI1
@[expose] def g11mJ2_4 : List Nat := g11mI2 ++ g11mI3
@[expose] def g11mJ0_4 : List Nat := g11mJ0_2 ++ g11mJ2_4

/-- The external facts: the shard roots, as (top index, claim, poset). -/
def g11mXs : List (Nat × Nat × Array Nat) :=
  g11mJ0_4.map fun i => (i, (g11mTtab.look i).1, (g11mTtab.look i).2)

theorem g11mJ0_2_ok : ∀ i ∈ g11mJ0_2, ¬ canReach (extA 11 (g11mTtab.look i).2) (g11mTtab.look i).1 :=
  List.forall_mem_append.2 ⟨g11mM0_ok, g11mM1_ok⟩
theorem g11mJ2_4_ok : ∀ i ∈ g11mJ2_4, ¬ canReach (extA 11 (g11mTtab.look i).2) (g11mTtab.look i).1 :=
  List.forall_mem_append.2 ⟨g11mM2_ok, g11mM3_ok⟩
theorem g11mJ0_4_ok : ∀ i ∈ g11mJ0_4, ¬ canReach (extA 11 (g11mTtab.look i).2) (g11mTtab.look i).1 :=
  List.forall_mem_append.2 ⟨g11mJ0_2_ok, g11mJ2_4_ok⟩

theorem g11mXs_ok : ∀ x ∈ g11mXs, ¬ canReach (extA 11 x.2.2) x.2.1 :=
  List.forall_mem_map.2 g11mJ0_4_ok

theorem g11m_head : splitHeadOK 11 25 g11mTtab.look 162 = true := by native_decide
theorem g11m_top : topPartOKA 11 g11mTtab.look 162 g11mXs g11mTcert 0 162 = true := by native_decide

/-- **Assembly:** `g(11) < 25` from the top certificate and the 126 shard theorems. -/
public theorem g11m_lt : gNR 11 < 25 :=
  gNR_lt_of_topA (by norm_num) g11m_head g11mXs_ok [(0, 162)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11m_top⟩
    nomatch hp)

end NoisyTournament.LB.G17
