#!/usr/bin/env python3
"""Write the Lean modules checking a split negative certificate.
Usage: gensplit.py K T N parts_repr  (parts_repr as printed by mksplit.py, e.g. "[(0, 10), (10, 5)]")
Files: MM33P3/Data/G<K>S/Info.lean, Part<j>.lean, MM33P3/Data/G<K>SNeg.lean; data in certs/split/."""
import sys, ast, os
K, T, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
parts = ast.literal_eval(sys.argv[4])
d = f"MM33P3/Data/G{K}S"
os.makedirs(d, exist_ok=True)
ns = "namespace NoisyTournament.LB.GCert"
with open(f"{d}/Info.lean", "w") as f:
    f.write(f"""import P3Core.Split

/-! Info table (claim and poset of every entry, in order) of the split refutation certificate for
`g({K}) ≥ {T}` ({N} entries). Untrusted data: every part checks its entries against it. -/

{ns}

def infoG{K} : String := include_str "../../../certs/split/g{K}.info"

def tabG{K} : InfoTab := parseInfoTab {K} infoG{K}

/-- Root entry: claim {T}, empty poset (compiled evaluation). -/
theorem g{K}_split_head : splitHeadOK {K} {T} tabG{K}.look {N} = true := by native_decide

end NoisyTournament.LB.GCert
""")
for j, (o, l) in enumerate(parts):
    with open(f"{d}/Part{j}.lean", "w") as f:
        f.write(f"""import P3Core.Split
import MM33P3.Data.G{K}S.Info

{ns}

/-- Part {j} of {len(parts)}: entries {o} … {o + l - 1}. -/
def certG{K}p{j} : String := include_str "../../../certs/split/g{K}.part{j}.neg"

/-- Part {j} is accepted (compiled evaluation). -/
theorem g{K}_part_{j} : partOK {K} tabG{K}.look {N} certG{K}p{j} {o} {l} = true := by native_decide

end NoisyTournament.LB.GCert
""")
imports = "\n".join(f"import MM33P3.Data.G{K}S.Part{j}" for j in range(len(parts)))
cases = "\n".join(f"  rcases List.mem_cons.1 hp with rfl | hp\n  · exact ⟨_, g{K}_part_{j}⟩" for j in range(len(parts)))
with open(f"MM33P3/Data/G{K}SNeg.lean", "w") as f:
    f.write(f"""import MM33P3.GCert.Split
{imports}

{ns}

/-- `g({K}) < {T}` from the split refutation certificate ({N} entries, {len(parts)} parts, each one
compiled evaluation; soundness `gNR_lt_of_split`, kernel). -/
theorem g{K}_lt_split : gNR {K} < {T} := by
  refine gNR_lt_of_split g{K}_split_head {list(parts)!r} (by decide) ?_
  intro p hp
{cases}
  nomatch hp

end NoisyTournament.LB.GCert
""")
print("wrote", d)
