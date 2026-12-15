#!/usr/bin/env python3
"""Assemble the sharded refutation from the shard modules' PUBLIC artifacts only (untrusted driver; Lean decides).
The shard modules M<g> must have been built elsewhere; here only their .olean and .olean.server are needed
(in .lake/build/lib/lean/G17M/Data/<Name>/). Never run `lake build` on Main/Final here: lake would try to rebuild
the shard modules (their data is absent) and delete their build outputs.
Usage (from lean/bounds): python3 tools/shard/assemble.py <name> <G> [final <theorem>]
  1. writes stub modules with Main's / Final's imports minus the shard modules and builds them with lake
     (that yields setup files with the full import closure),
  2. adds the shard modules (public artifacts only) and runs `lean --setup` on Main (and Final),
  3. prints the axioms of the final theorem into certs/<name>/axioms_final.txt.
"""
import sys, json, os, subprocess, re
name, G = sys.argv[1], int(sys.argv[2])
final = len(sys.argv) > 3 and sys.argv[3] == 'final'
thm = sys.argv[4] if final else None
Name = name[0].upper() + name[1:]
D = f"G17M/Data/{Name}"
B = os.path.abspath(f".lake/build/lib/lean/{D}")
IR = os.path.abspath(f".lake/build/ir/{D}")
def stub(src, dst, extra=''):
    s = open(f"{D}/{src}.lean").read()
    hdr = s[:s.index('/-!')]
    hdr = '\n'.join(l for l in hdr.split('\n') if not re.match(rf'public import G17M\.Data\.{Name}\.(M\d+|Main)$', l))
    open(f"{D}/{dst}.lean", 'w').write(hdr + extra + '\n')
stub('Main', 'MainDeps')
if final: stub('Final', 'FinalDeps', f'\npublic import G17M.Data.{Name}.MainDeps\n')
targets = [f"G17M.Data.{Name}.MainDeps"] + ([f"G17M.Data.{Name}.FinalDeps"] if final else [])
subprocess.run(['lake', 'build'] + targets, check=True)
def setup(stubname, modname, extra_mods):
    d = json.load(open(f"{IR}/{stubname}.setup.json"))
    d['name'] = f"G17M.Data.{Name}.{modname}"
    d['importArts'].pop(f"G17M.Data.{Name}.MainDeps", None)
    for m in extra_mods:
        d['importArts'][f"G17M.Data.{Name}.{m}"] = [[f"{B}/{m}.olean", f"{B}/{m}.olean.server"]]
    for m in extra_mods:
        for f in (f"{B}/{m}.olean", f"{B}/{m}.olean.server"):
            assert os.path.exists(f), f"missing {f}"
    p = f"{IR}/{modname}.pub.setup.json"; json.dump(d, open(p, 'w')); return p
def run(modname, js):
    out = f"{B}/{modname}"
    cmd = ['lean', '--setup', js, f"{D}/{modname}.lean", '-o', f"{out}.olean", '-i', f"{out}.ilean"]
    lp = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], capture_output=True, text=True).stdout.strip()
    r = subprocess.run(cmd, env=dict(os.environ, LEAN_PATH=lp), capture_output=True, text=True)
    open(f"{IR}/{modname}.assemble.log", 'w').write(r.stdout + r.stderr)
    print(modname, 'rc', r.returncode, r.stdout[-1500:], r.stderr[-1500:]); r.check_returncode()
Ms = [f"M{g}" for g in range(G)]
run('Main', setup('MainDeps', 'Main', Ms))
if final:
    run('Final', setup('FinalDeps', 'Final', Ms + ['Main']))
    open(f"{D}/AxFinal.lean", 'w').write(f"module\n\npublic import G17M.Data.{Name}.Final\n\n#print axioms {thm}\n")
    run('AxFinal', setup('FinalDeps', 'AxFinal', Ms + ['Main', 'Final']))
print("assembled")
