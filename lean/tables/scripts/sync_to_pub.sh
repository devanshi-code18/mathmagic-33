#!/usr/bin/env bash
# Copy P4-owned files from this repo into a clone of public main (lean/tables), keeping other agents' files.
set -eu
SRC=$(cd "$(dirname "$0")/.." && pwd); DST=${1:?usage: sync_to_pub.sh <public clone>/lean/tables}
cd "$SRC"
rsync -a P4Kernel.lean P4CKernel.lean P4BKernel.lean P4UKernel.lean P4PKernel.lean THEOREMS_P4.md axioms_p4.txt reproduce_p4.sh ext_ranges.txt "$DST/"
rsync -a --delete NoisyTournaments/P4/ "$DST/NoisyTournaments/P4/"
rsync -a NoisyTournaments/Tables/Ext/R3_101_130.lean NoisyTournaments/Tables/Ext/R3_131_160.lean "$DST/NoisyTournaments/Tables/Ext/"
rsync -a --exclude "R_6_18*" data/ "$DST/data/"
rsync -a tools/bb/ "$DST/tools/bb/"
rsync -a scripts/gen_vb.py scripts/gen_vbtable.py scripts/gen_ctables.py scripts/gen_bb.py scripts/gen_ub.py scripts/gen_ubd.py scripts/gen_belowvb.py scripts/run_ubd.sh scripts/cert_fixed.py scripts/gen_p4_docs.py scripts/AxiomsP4.lean scripts/run_vb.sh scripts/run_ct.sh scripts/run_bb.sh scripts/run_ub.sh scripts/sync_to_pub.sh "$DST/scripts/"
mkdir -p "$DST/logs" && rsync -a logs/*_summary.txt "$DST/logs/"
for lib in P4Kernel P4CKernel P4BKernel P4UKernel P4PKernel; do
  grep -q "name = \"$lib\"" "$DST/lakefile.toml" || printf '\n[[lean_lib]]\nname = "%s"\nprecompileModules = true\n' "$lib" >> "$DST/lakefile.toml"
done
# keep only modules whose run logged OK
python3 - "$SRC" "$DST" <<'PY'
import os, sys, glob
src, dst = sys.argv[1], sys.argv[2]
ok = set()
for f, d in [('vb', 'VB'), ('ct', 'CTab'), ('bb', 'BB'), ('ub', 'UB'), ('ubd', 'UBD')]:
    p = os.path.join(src, 'logs', f + '_summary.txt')
    if os.path.exists(p):
        for l in open(p):
            q = l.split()
            if len(q) >= 2 and q[1] == 'OK': ok.add((d, q[0]))
for d in ['VB', 'CTab', 'BB', 'UB', 'UBD']:
    for f in glob.glob(os.path.join(dst, 'NoisyTournaments/P4', d, '*.lean')):
        n = os.path.basename(f)[:-5]
        if (d, n) not in ok:
            os.remove(f); print('dropped unverified', d, n)
PY
