#!/usr/bin/env python3
"""Generate the sharded refutation of f(A_K) >= T for Lean (untrusted; the Lean checks decide).
Input: measure.py JSON (internal nodes with chosen children, shard roots). Output (under OUT):
  certs/<name>/shard<k>.info, shard<k>.neg : each shard's info table and entry lines (entry 0 = root)
  certs/<name>/top.info, top.neg           : top certificate; X lines = shard roots
  MM33P3/Data/<Name>/Shard<k>.lean, Top.lean, Main.lean (theorem <name>_lt : gNR K < T)
Usage: genshard.py K T measure.json OUTREPO name [only_shard_index]"""
import sys, json, os, subprocess
from concurrent.futures import ThreadPoolExecutor
K, T, mj, OUT, name = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
only = int(sys.argv[6]) if len(sys.argv) > 6 and not sys.argv[6].count('|') else None
onlykey = sys.argv[6] if len(sys.argv) > 6 and sys.argv[6].count('|') else None
Name = name[0].upper() + name[1:]
M = json.load(open(mj))
internal, shards, E = M['internal'], M['shards'], M['E']
cdir = f"{OUT}/certs/{name}"; ldir = f"{OUT}/MM33P3/Data/{Name}"
os.makedirs(cdir, exist_ok=True); os.makedirs(ldir, exist_ok=True)
root = ('0,' * (K - 1) + '0') + f'|{T}'
if onlykey is not None:
    P0, t0 = onlykey.split('|'); lines = []
    xs = [None, (-1, int(t0), P0)]; only = 1
# --- top certificate: BFS from root over internal nodes; shard roots become X lines, count leaves E lines
ids, order = {root: 0}, ([root] if onlykey is None else [])
def nid(key):
    if key not in ids: ids[key] = len(order); order.append(key)
    return ids[key]
lines = []
i = 0
while i < len(order):
    key = order[i]; P, t = key.split('|'); t = int(t)
    if key in internal:
        items = []
        for it in internal[key]:
            a, b = it[0], it[1]
            if it[2] == 'C': items.append(f"{a}:{b}:C"); continue
            d, cP, perm = it[2]
            items.append(f"{a}:{b}:{d}:{nid(cP + '|' + str(t - 1))}:{perm}")
        lines.append(f"N {i} {t} {P} " + ' '.join(items))
    elif key in shards: lines.append(f"X {i} {t} {P}")
    elif key in E: lines.append(f"E {i} {t} {P}")
    else: raise SystemExit(f"unknown node {key}")
    i += 1
if onlykey is None:
  open(f"{cdir}/top.neg", 'w').write('\n'.join(lines) + '\n')
  open(f"{cdir}/top.info", 'w').write(''.join(f"{l.split()[2]} {l.split()[3]}\n" for l in lines))
  xs = [(int(l.split()[1]), int(l.split()[2]), l.split()[3]) for l in lines if l.startswith('X')]

print(f"top: {len(lines)} entries, {len(xs)} shard roots", flush=True)
# --- shards: dump certificates
def arr(P): return '#[' + ', '.join(str(int(x, 16)) for x in P.split(',')) + ']'
def dump(k):
    i, t, P = xs[k]
    f = f"{cdir}/shard{k}.raw"
    subprocess.run(['./gshard', 'shard', str(K), str(t), P, '24', '100000000', f], capture_output=True, text=True, check=True)
    ls = open(f).read().split('\n')[1:]; ls = [l for l in ls if l]
    open(f"{cdir}/shard{k}.neg", 'w').write('\n'.join(ls) + '\n')
    open(f"{cdir}/shard{k}.info", 'w').write(''.join(f"{l.split()[2]} {l.split()[3]}\n" for l in ls))
    os.remove(f)
    assert ls[0].split()[2] == str(t) and ls[0].split()[3] == P, (k, ls[0][:80])
    return len(ls)
ks = [only] if only is not None else list(range(len(xs)))
with ThreadPoolExecutor(int(os.environ.get('W', '32'))) as pool: sizes = dict(zip(ks, pool.map(dump, ks)))
ns = "namespace NoisyTournament.LB.GCert"
GS = int(os.environ.get('GROUP', '32'))
def grp(k): return k // GS
groups = {}
for k in ks: groups.setdefault(grp(k), []).append(k)
for g, kk in groups.items():
    body = []
    for k in kk:
        i, t, P = xs[k]; N = sizes[k]
        body.append(f"""
/-- Shard {k}: root claim `f < {t}` (top entry {i}), {N} entries. -/
def {name}S{k}info : String := include_str "../../../certs/{name}/shard{k}.info"
def {name}S{k}tab : InfoTab3 := parseInfoTab3 {K} {name}S{k}info
def {name}S{k}cert : String := include_str "../../../certs/{name}/shard{k}.neg"
def {name}S{k}root : Array Nat := {arr(P)}

theorem {name}S{k}_head : shardHeadOK {t} {name}S{k}root {name}S{k}tab.look {N} = true := by native_decide
theorem {name}S{k}_part :
    partOKP {K} {name}S{k}tab.look {N} parseNLine32 {name}S{k}cert 0 {N} = true := by native_decide

theorem {name}S{k} : ¬ canReach (extA {K} {name}S{k}root) {t} :=
  shard_sound {name}S{k}_head [(0, {N})] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, {name}S{k}_part⟩
    nomatch hp)
""")
    open(f"{ldir}/Shards{g}.lean", 'w').write(f"""import MM33P3.GCert.Shard

/-! Shards {kk[0]}..{kk[-1]} of the sharded refutation `{name}` (data: certs/{name}/shard<k>.info, .neg). -/

{ns}
""" + ''.join(body) + """
end NoisyTournament.LB.GCert
""")
if only is not None:
    print("shard", only, "entries", sizes[only]); raise SystemExit(0)
NT = len(lines)
xsdef = ',\n    '.join(f"({i}, {t}, {name}S{k}root)" for k, (i, t, P) in enumerate(xs))
imports = '\n'.join(f"import MM33P3.Data.{Name}.Shards{g}" for g in sorted(groups))
cases = '\n'.join(f"  rcases List.mem_cons.1 hx with rfl | hx\n  · exact {name}S{k}" for k in range(len(xs)))
open(f"{ldir}/Main.lean", 'w').write(f"""import MM33P3.GCert.Shard
{imports}

/-! Top certificate of the sharded refutation `{name}` ({NT} entries, {len(xs)} shard roots) and the
assembly theorem. -/

{ns}

def {name}Tinfo : String := include_str "../../../certs/{name}/top.info"
def {name}Ttab : InfoTab3 := parseInfoTab3 {K} {name}Tinfo
def {name}Tcert : String := include_str "../../../certs/{name}/top.neg"
def {name}Xs : List (Nat × Nat × Array Nat) := [
    {xsdef}]

theorem {name}_head : splitHeadOK {K} {T} {name}Ttab.look {NT} = true := by native_decide
theorem {name}_top : topPartOK {K} {name}Ttab.look {NT} {name}Xs {name}Tcert 0 {NT} = true := by native_decide

theorem {name}_xs : ∀ x ∈ {name}Xs, ¬ canReach (extA {K} x.2.2) x.2.1 := by
  intro x hx
  simp only [{name}Xs] at hx
{cases}
  nomatch hx

/-- **Assembly:** `g({K}) < {T}` from the top certificate and the {len(xs)} shard theorems. -/
theorem {name}_lt : gNR {K} < {T} :=
  gNR_lt_of_top {name}_head {name}_xs [(0, {NT})] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, {name}_top⟩
    nomatch hp)

end NoisyTournament.LB.GCert
""")
print("shards", len(xs), "total shard entries", sum(sizes.values()))
