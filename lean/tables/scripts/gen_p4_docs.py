#!/usr/bin/env python3
"""Rebuild ext_ranges.txt (LA's ranges + P4's) and scripts/AxiomsP4.lean from what is in the tree.
Only modules whose run logged OK are listed."""
import re, glob, os
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(root)
la = [l.rstrip('\n') for l in open('ext_ranges.la.txt')]
ok = {}
for f in ['logs/ext_summary.txt', 'logs/vb_summary.txt', 'logs/ct_summary.txt', 'logs/bb_summary.txt']:
    if os.path.exists(f):
        for l in open(f):
            p = l.split()
            if len(p) >= 2 and p[1] == 'OK': ok[p[0]] = p[2]
out = la[:]
out.append('# --- agent P4 additions ---')
# LA-checker extension modules added by P4
for f in sorted(glob.glob('NoisyTournaments/Tables/Ext/*.lean')):
    n = os.path.basename(f)[:-5]
    if any(('Ext/%s.lean' % n) in l for l in la): continue
    if n not in ok: continue
    m = re.match(r'([RW])(\d+)_(\d+)_(\d+)', n)
    o, K, lo, hi = m[1], m[2], m[3], m[4]
    out.append(f"{o} K={K} N={lo}..{hi}  check: NoisyTournament.Tables.Ext.hDP_{n}  entries: NoisyTournament.Tables.Ext.opt{o}_{K}_N  file: {f}  ({ok[n]}, LA checker)")
# compact checker modules
for f in sorted(glob.glob('NoisyTournaments/P4/CTab/*.lean')):
    n = os.path.basename(f)[:-5]
    if n not in ok: continue
    src = open(f).read()
    Ns = [int(x) for x in re.findall(r'theorem opt[RW]_\d+_(\d+)', src)]
    m = re.match(r'([RW])(\d+)_', n)
    o, K = m[1], m[2]
    rng = f"N={min(Ns)}..{max(Ns)}" if Ns == list(range(min(Ns), max(Ns) + 1)) else "N=" + ",".join(map(str, Ns))
    out.append(f"{o} K={K} {rng}  check: NoisyTournament.P4.CTab.hDP_{n}  entries: NoisyTournament.P4.CTab.opt{o}_{K}_N  file: {f}  ({ok[n]}, compact checker)")
# VB cells
vb = []
for f in sorted(glob.glob('NoisyTournaments/P4/VB/R*.lean')):
    n = os.path.basename(f)[:-5]
    if n not in ok: continue
    K, N = map(int, n[1:].split('_'))
    vb.append((K, N, f, ok[n]))
for K, N, f, t in sorted(vb):
    out.append(f"R K={K} N={N}  VB attained (explicit strategy)  entries: NoisyTournament.P4.VB.optR_{K}_{N}, NoisyTournament.P4.VB.vbAttainedR_{K}_{N}  file: {f}  ({t})")
for f in sorted(glob.glob('NoisyTournaments/P4/BB/R*.lean')):
    n = os.path.basename(f)[:-5]
    if n not in ok: continue
    K, N = map(int, n[1:].split('_'))
    out.append(f"R K={K} N={N}  exact (branch-and-bound certificate, state volume bound)  check: NoisyTournament.P4.BB.check{n}  entries: NoisyTournament.P4.BB.optR_{K}_{N}  file: {f}  ({ok[n]})")
if 'InTable' in ok:
    for K, N in re.findall(r'theorem vbAttainedR_(\d+)_(\d+)', open('NoisyTournaments/P4/VB/InTable.lean').read()):
        out.append(f"R K={K} N={N}  VB attained (table optimum = VB, kernel VB value)  entries: NoisyTournament.P4.VB.vbAttainedR_{K}_{N}  file: NoisyTournaments/P4/VB/InTable.lean")
open('ext_ranges.txt', 'w').write('\n'.join(out) + '\n')
# axioms file
mods, thms = ["NoisyTournaments.P4.VBStrat", "NoisyTournaments.P4.CChecker", "NoisyTournaments.P4.BBChecker"], [
    "NoisyTournament.Impl.verifyBB_sound", "NoisyTournament.Impl.vbNat_ge", "NoisyTournament.hDP_R_le_vbGreedy",
    "NoisyTournament.exists_vbset", "NoisyTournament.sum_le_vbGreedy",
    "NoisyTournament.Impl.verifyRootsC_sound", "NoisyTournament.Impl.successR_decodeR",
    "NoisyTournament.Impl.isOptimalR_of_vb", "NoisyTournament.Impl.vbR_value",
    "NoisyTournament.Impl.topSum_two_thirds", "NoisyTournament.Impl.hStratValAPar_eq",
    "NoisyTournament.Impl.canonSig_spec", "NoisyTournament.Impl.stepC_good"]
for f in sorted(glob.glob('NoisyTournaments/Tables/Ext/*.lean')):
    n = os.path.basename(f)[:-5]
    if any(('Ext/%s.lean' % n) in l for l in la) or n not in ok: continue
    mods.append(f[:-5].replace('/', '.'))
    thms += ['NoisyTournament.Tables.Ext.' + t for t in re.findall(r'^theorem (\S+)', open(f).read(), re.M)]
for d, ns in [('NoisyTournaments/P4/CTab', 'NoisyTournament.P4.CTab'), ('NoisyTournaments/P4/VB', 'NoisyTournament.P4.VB'), ('NoisyTournaments/P4/BB', 'NoisyTournament.P4.BB')]:
    for f in sorted(glob.glob(d + '/*.lean')):
        n = os.path.basename(f)[:-5]
        if n not in ok: continue
        mods.append(f[:-5].replace('/', '.'))
        thms += [ns + '.' + t for t in re.findall(r'^theorem (\S+)', open(f).read(), re.M)]
open('scripts/AxiomsP4.lean', 'w').write('\n'.join('import ' + m for m in mods) + '\n\n' + '\n'.join('#print axioms ' + t for t in thms) + '\n')
print(len(out) - len(la) - 1, 'P4 range lines;', len(mods), 'modules,', len(thms), 'theorems')
