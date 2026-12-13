#!/usr/bin/env bash
# Generate and verify extension tables sequentially. Usage: run_ext.sh <spec-file>
# spec lines: OBJ K LO HI BASE
set -u
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
mkdir -p NoisyTournaments/Tables/Ext logs
while read -r obj K lo hi base; do
  [ -z "$obj" ] && continue
  name="${obj}${K}_${lo}_${hi}"
  f="NoisyTournaments/Tables/Ext/${name}.lean"
  python3 scripts/gen_tables.py "$obj" "$K" "$lo-$hi" /tmp/valsAll.txt "$base" "$f" >/dev/null || { echo "$name GEN-FAIL"; continue; }
  sed -i "s/^namespace NoisyTournament.Tables$/namespace NoisyTournament.Tables.Ext/; s/^end NoisyTournament.Tables$/end NoisyTournament.Tables.Ext/" "$f"
  start=$(date +%s)
  /usr/bin/time -v lake build "NoisyTournaments.Tables.Ext.${name}" > "logs/${name}.log" 2>&1
  rc=$?
  end=$(date +%s)
  mem=$(grep "Maximum resident" "logs/${name}.log" | awk '{print $NF}')
  if [ $rc -eq 0 ]; then st=OK; else st=FAIL; fi
  echo "$name $st $((end-start))s maxrss_kb=$mem" | tee -a logs/ext_summary.txt
done < "$1"
