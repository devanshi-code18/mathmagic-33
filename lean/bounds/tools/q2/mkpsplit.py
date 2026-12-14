#!/usr/bin/env python3
"""Split a positive certificate into an info table + parts and emit the Lean files.
usage: mkpsplit.py cert.pos NAME NPARTS (writes certs/q2/NAME/* and Q2/Data/NAME/*.lean in this project)"""
import sys, os, hashlib
from pathlib import Path
src, name, nparts = sys.argv[1], sys.argv[2], int(sys.argv[3])
B = Path(__file__).resolve().parents[2]
cdir = f"{B}/certs/q2/{name}"; ldir = f"{B}/Q2/Data/{name}"
os.makedirs(cdir, exist_ok=True); os.makedirs(ldir, exist_ok=True)
with open(src) as f:
    hdr = f.readline().split(); K = int(hdr[1]); T = int(hdr[5])
    lines = [l for l in f if l.strip()]
N = len(lines)
for i, l in enumerate(lines):
    assert int(l.split()[1]) == i, ("ids must be 0..N-1 in order", i)
with open(f"{cdir}/info.txt", "w") as g:
    for l in lines:
        w = l.split(); g.write(f"{w[2]} {w[3]}\n")
per = (N + nparts - 1) // nparts
parts = []
for j in range(nparts):
    off = j * per; ln = min(per, N - off)
    if ln <= 0: break
    with open(f"{cdir}/part{j}.pos", "w") as g: g.writelines(lines[off:off + ln])
    parts.append((off, ln))
Cap = name.capitalize()
ns = "NoisyTournament.LB.GCert"
open(f"{ldir}/Info.lean", "w").write(f'''import Q2Core.PSplit

namespace {ns}

/-- Info table of the split positive certificate `{name}` ({N} entries, K = {K}). -/
def tab{Cap} : InfoTab3 := parseInfoTab3 {K} (include_str "../../../certs/q2/{name}/info.txt")

end {ns}
''')
for j, (off, ln) in enumerate(parts):
    open(f"{ldir}/Part{j}.lean", "w").write(f'''import Q2Core.PSplit
import Q2.Data.{name}.Info

namespace {ns}

def cert{Cap}p{j} : String := include_str "../../../certs/q2/{name}/part{j}.pos"

/-- Part {j}: entries {off} … {off + ln - 1} (compiled evaluation). -/
theorem {name}_part_{j} : pPartOK {K} tab{Cap}.look {N} cert{Cap}p{j} {off} {ln} = true := by native_decide

end {ns}
''')
imports = "\n".join(f"import Q2.Data.{name}.Part{j}" for j in range(len(parts)))
cases = "\n".join(f"  rcases List.mem_cons.1 hp with rfl | hp\n  · exact ⟨_, {name}_part_{j}⟩" for j in range(len(parts)))
plist = "[" + ", ".join(f"({o}, {l})" for o, l in parts) + "]"
open(f"{ldir}/Main.lean", "w").write(f'''import Q2.PSplit
{imports}

namespace {ns}

theorem {name}_head : pHeadOK {K} {T} tab{Cap}.look {N} = true := by native_decide

/-- `{T} ≤ g({K})` from the split positive certificate `{name}` ({N} entries, {len(parts)} parts;
soundness `le_gNR_of_psplit`, kernel). -/
theorem {name}_ge : {T} ≤ gNR {K} := by
  refine le_gNR_of_psplit {name}_head {plist} (by decide) ?_
  intro p hp
{cases}
  nomatch hp

end {ns}
''')
h = hashlib.sha256(open(src, 'rb').read()).hexdigest()
open(f"{cdir}/SOURCE.txt", "w").write(f"{os.path.basename(src)} sha256 {h} K={K} T={T} N={N} parts={len(parts)}\n")
print(name, "K", K, "T", T, "N", N, "parts", len(parts), "sha256", h[:16])
