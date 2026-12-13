#!/usr/bin/env bash
# Copy verified extension modules (sources + build artifacts) from runner copies into LA; rebuild ext_ranges.txt.
set -u
LA=/var/twsvcscm/mm33/LA
mkdir -p $LA/NoisyTournaments/Tables/Ext $LA/.lake/build/lib/lean/NoisyTournaments/Tables/Ext $LA/.lake/build/ir/NoisyTournaments/Tables/Ext
: > /tmp/ext_ok_all.txt
for R in /var/twsvcscm/mm33/LA_run1 /var/twsvcscm/mm33/LA_run2; do
  [ -f $R/logs/ext_summary.txt ] || continue
  for n in $(awk '$2=="OK"{print $1}' $R/logs/ext_summary.txt); do
    cp $R/NoisyTournaments/Tables/Ext/$n.lean $LA/NoisyTournaments/Tables/Ext/
    cp $R/.lake/build/lib/lean/NoisyTournaments/Tables/Ext/$n.* $LA/.lake/build/lib/lean/NoisyTournaments/Tables/Ext/ 2>/dev/null
    cp $R/.lake/build/ir/NoisyTournaments/Tables/Ext/$n.* $LA/.lake/build/ir/NoisyTournaments/Tables/Ext/ 2>/dev/null
    grep "^$n OK" $R/logs/ext_summary.txt >> /tmp/ext_ok_all.txt
  done
done
python3 - <<'PY'
import re
seen={}
for l in open('/tmp/ext_ok_all.txt'):
    p=l.split(); seen[p[0]]=p
rows=[]
for n,p in seen.items():
    m=re.match(r'([RW])(\d+)_(\d+)_(\d+)',n)
    rows.append((m[1],int(m[2]),int(m[3]),int(m[4]),n,p[2]))
rows.sort()
out=["# Extension tables verified in Lean (native_decide): objective, K, N range (p = 2/3; exact optimum over all adaptive strategies of horizon exactly N)"]
for o,K,lo,hi,n,t in rows:
    out.append(f"{o} K={K} N={lo}..{hi}  check: NoisyTournament.Tables.Ext.hDP_{n}  entries: NoisyTournament.Tables.Ext.opt{o}_{K}_N  file: NoisyTournaments/Tables/Ext/{n}.lean  ({t})")
open('/var/twsvcscm/mm33/LA/ext_ranges.txt','w').write("\n".join(out)+"\n")
print("\n".join(out))
PY
