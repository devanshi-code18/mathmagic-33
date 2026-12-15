#!/usr/bin/env python3
"""Generate the sharded refutation of f(A_K) >= T as Lean *modules* (all-pairs checker, `G17M` chain).
Untrusted: the Lean checks decide. Usage:
  genshardm.py K T plan.json REPO name [--dump] [--only-modules a-b | --modules g1,g2,...] [--maxent N] [--maxcnt N]
               [--xgroups N]
Writes (under REPO = lean/bounds):
  certs/<name>/s<k>.info, s<k>.neg      shard k (entry 0 = root), only with --dump (needs ./gshard)
  certs/<name>/top.info, top.neg        top certificate; X lines = shard roots
  certs/<name>/modules.json             shard -> module packing (deterministic)
  G17M/Data/<Name>/M<g>.lean            module g: private shard data, public shard theorems, public chunk lemma
  G17M/Data/<Name>/Main.lean            module: top certificate (private), assembly `public theorem <name>_lt`
Shard modules' private data stay in .olean.private/.ir; the assembly needs only their public .olean/.olean.server.
"""
import sys, json, os, subprocess
from concurrent.futures import ThreadPoolExecutor
args = sys.argv[1:]
K, T, plan, OUT, name = int(args[0]), int(args[1]), args[2], args[3], args[4]
opt = lambda k, d: args[args.index(k) + 1] if k in args else d
DUMP = '--dump' in args
MAXENT, MAXCNT = int(opt('--maxent', '1000000')), int(opt('--maxcnt', '400'))
only = opt('--only-modules', None)
Name = name[0].upper() + name[1:]
M = json.load(open(plan))
internal, shards, E = M['internal'], M['shards'], M['E']
cdir = f"{OUT}/certs/{name}"; ldir = f"{OUT}/G17M/Data/{Name}"
os.makedirs(cdir, exist_ok=True); os.makedirs(ldir, exist_ok=True)
root = ('0,' * (K - 1) + '0') + f'|{T}'
ids, order, lines = {root: 0}, [root], []
def nid(key):
    if key not in ids: ids[key] = len(order); order.append(key)
    return ids[key]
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
xs = [(int(l.split()[1]), int(l.split()[2]), l.split()[3]) for l in lines if l.startswith('X')]
size = {k: shards[f"{P}|{t}"]['entries'] for k, (i0, t, P) in enumerate(xs)}
# packing: consecutive shards, at most MAXENT entries and MAXCNT shards per module
mods, cur, ce = [], [], 0
for k in range(len(xs)):
    if cur and (ce + size[k] > MAXENT or len(cur) >= MAXCNT): mods.append(cur); cur, ce = [], 0
    cur.append(k); ce += size[k]
if cur: mods.append(cur)
if not only:
    open(f"{cdir}/top.neg", 'w').write('\n'.join(lines) + '\n')
    open(f"{cdir}/top.info", 'w').write(''.join(f"{l.split()[2]} {l.split()[3]}\n" for l in lines))
    json.dump({'modules': mods, 'entries': [sum(size[k] for k in m) for m in mods]}, open(f"{cdir}/modules.json", 'w'))
print(f"top: {len(lines)} entries, {len(xs)} shards in {len(mods)} modules", flush=True)
sel = range(len(mods))
if only: a, b = map(int, only.split('-')); sel = range(a, min(b, len(mods)))
if '--modules' in args:
    only = True; sel = [int(x) for x in opt('--modules', '').split(',') if x]
def arr(P): return '#[' + ', '.join(str(int(x, 16)) for x in P.split(',')) + ']'
def lit(ks): return '[' + ', '.join(f"({xs[k][0]}, {xs[k][1]}, {arr(xs[k][2])})" for k in ks) + ']'
def dump(k):
    i0, t, P = xs[k]; f = f"{cdir}/s{k}.raw"
    subprocess.run(['./gshard', 'shard', str(K), str(t), P, '24', '100000000', f], capture_output=True, text=True, check=True)
    n, first = 0, None
    with open(f) as fi, open(f"{cdir}/s{k}.neg", 'w') as fn, open(f"{cdir}/s{k}.info", 'w') as fo:
        fi.readline()
        for l in fi:
            if l == '\n': continue
            w = l.split(' ', 4)
            if first is None: first = w
            fn.write(l); fo.write(f"{w[2]} {w[3].rstrip()}\n"); n += 1
    os.remove(f)
    assert first[2] == str(t) and first[3].rstrip() == P and n == size[k], (k, n, size[k])
    return n
if DUMP:
    ks = [k for g in sel for k in mods[g]]
    with ThreadPoolExecutor(int(os.environ.get('W', '32'))) as pool: list(pool.map(dump, ks))
ns = "namespace NoisyTournament.LB.G17"
XG = int(opt('--xgroups', '100'))
nX = (len(mods) + XG - 1) // XG
def chain(ks, names):
    s = "List.forall_mem_nil _"
    for k in reversed(ks): s = f"List.forall_mem_cons.2 ⟨{names(k)}, {s}⟩"
    return s
P_ = lambda i: f"¬ canReach (extA {K} ({name}Ttab.look {i}).2) ({name}Ttab.look {i}).1"
if not only:
    open(f"{ldir}/T.lean", 'w').write(f"""module

public import G17M.AllPairs

/-! Top table of the sharded refutation `{name}`: claim and poset of every top entry ({len(lines)} entries).
Shard theorems are stated about these entries. -/

{ns}

@[expose] public def {name}Tinfo : String := include_str "../../../certs/{name}/top.info"
@[expose] public def {name}Ttab : InfoTab3 := parseInfoTab3 {K} {name}Tinfo

end NoisyTournament.LB.G17
""")
    for h in range(nX):
        open(f"{ldir}/D{h}.lean", 'w').write(f"""module

public import G17M.Data.{Name}.T
public import G17M.Data.{Name}.X{h}
meta import G17MCore.AllPairs
meta import G17M.Data.{Name}.T

/-! Import template for the shard modules M<g> of group {h} (same header, empty body). -/
""")
    for h in range(nX):
        gs = range(h * XG, min((h + 1) * XG, len(mods)))
        defs = '\n'.join(f"@[expose] public def {name}I{g} : List Nat := [{', '.join(str(xs[k][0]) for k in mods[g])}]" for g in gs)
        open(f"{ldir}/X{h}.lean", 'w').write(f"""module

/-! Top indices of the shard roots of modules {gs[0]}..{gs[-1]} of `{name}`. -/

{ns}

{defs}

end NoisyTournament.LB.G17
""")
for g in sel:
    body = []
    for k in mods[g]:
        i0, t, P = xs[k]; N = size[k]
        body.append(f"""
/-- Shard {k}: top entry {i0} (claim `f < {t}`), {N} entries. -/
def {name}S{k}info : String := include_str "../../../certs/{name}/s{k}.info"
def {name}S{k}tab : InfoTab3 := parseInfoTab3 {K} {name}S{k}info
def {name}S{k}cert : String := include_str "../../../certs/{name}/s{k}.neg"
theorem {name}S{k}_head :
    shardHeadOK ({name}Ttab.look {i0}).1 ({name}Ttab.look {i0}).2 {name}S{k}tab.look {N} = true := by
  native_decide
theorem {name}S{k}_part :
    partOKPA {K} {name}S{k}tab.look {N} parseNLine32 {name}S{k}cert 0 {N} = true := by native_decide
public theorem {name}S{k} : {P_(i0)} :=
  shard_soundA (by norm_num) {name}S{k}_head [(0, {N})] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, {name}S{k}_part⟩
    nomatch hp)
""")
    open(f"{ldir}/M{g}.lean", 'w').write(f"""module

public import G17M.Data.{Name}.T
public import G17M.Data.{Name}.X{g // XG}
meta import G17MCore.AllPairs
meta import G17M.Data.{Name}.T

/-! Shards {mods[g][0]}..{mods[g][-1]} of the sharded refutation `{name}` (data: certs/{name}/s<k>.info, .neg; private). -/

{ns}
""" + ''.join(body) + f"""
set_option maxRecDepth 100000 in
/-- Module {g}: all its shard roots are refuted. -/
public theorem {name}M{g}_ok : ∀ i ∈ {name}I{g}, ¬ canReach (extA {K} ({name}Ttab.look i).2) ({name}Ttab.look i).1 := by
  unfold {name}I{g}
  exact {chain(mods[g], lambda k: f"{name}S{k}")}

end NoisyTournament.LB.G17
""")
if only: raise SystemExit(0)
NT = len(lines)
G = len(mods)
defs, lemmas = [], []
PR = f"¬ canReach (extA {K} ({name}Ttab.look i).2) ({name}Ttab.look i).1"
def tree(a, b):
    if b - a == 1: return f"{name}I{a}", f"{name}M{a}_ok"
    m = (a + b) // 2
    l, lp = tree(a, m); r, rp = tree(m, b)
    nm = f"{name}J{a}_{b}"
    defs.append(f"@[expose] def {nm} : List Nat := {l} ++ {r}")
    lemmas.append(f"theorem {nm}_ok : ∀ i ∈ {nm}, {PR} :=\n  List.forall_mem_append.2 ⟨{lp}, {rp}⟩")
    return nm, nm + "_ok"
top, topok = tree(0, G)
imports = '\n'.join([f"public import G17M.Data.{Name}.X{h}" for h in range(nX)] + [f"meta import G17M.Data.{Name}.X{h}" for h in range(nX)] +
                    [f"public import G17M.Data.{Name}.M{g}" for g in range(G)])
open(f"{ldir}/Main.lean", 'w').write(f"""module

public import G17M.Data.{Name}.T
meta import G17M.Data.{Name}.T
meta import G17MCore.AllPairs
{imports}

/-! Top certificate of the sharded refutation `{name}` ({NT} entries, {len(xs)} shard roots in {G} modules)
and the assembly theorem. Only the shard modules' public theorems are used. -/

{ns}

def {name}Tcert : String := include_str "../../../certs/{name}/top.neg"
""" + '\n'.join(defs) + f"""

/-- The external facts: the shard roots, as (top index, claim, poset). -/
def {name}Xs : List (Nat × Nat × Array Nat) :=
  {top}.map fun i => (i, ({name}Ttab.look i).1, ({name}Ttab.look i).2)

""" + '\n'.join(lemmas) + f"""

theorem {name}Xs_ok : ∀ x ∈ {name}Xs, ¬ canReach (extA {K} x.2.2) x.2.1 :=
  List.forall_mem_map.2 {topok}

theorem {name}_head : splitHeadOK {K} {T} {name}Ttab.look {NT} = true := by native_decide
theorem {name}_top : topPartOKA {K} {name}Ttab.look {NT} {name}Xs {name}Tcert 0 {NT} = true := by native_decide

/-- **Assembly:** `g({K}) < {T}` from the top certificate and the {len(xs)} shard theorems. -/
public theorem {name}_lt : gNR {K} < {T} :=
  gNR_lt_of_topA (by norm_num) {name}_head {name}Xs_ok [(0, {NT})] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, {name}_top⟩
    nomatch hp)

end NoisyTournament.LB.G17
""")
print("modules", G, "X modules", nX, "shards", len(xs), "entries", sum(size.values()))
