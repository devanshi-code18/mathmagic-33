#!/usr/bin/env bash
# Generate and verify extension tables sequentially. Usage: run_ext.sh <spec-file> <values-file>
# spec lines: OBJ K LO HI BASE; value lines: OBJ K N exact-integer-value.
set -uo pipefail
if [[ $# != 2 ]]; then
  printf 'usage: %s <spec-file> <values-file>\n' "$0" >&2
  exit 2
fi
spec=$(realpath -- "$1")
values=$(realpath -- "$2")
if [[ ! -r $spec || ! -r $values ]]; then
  printf 'spec and values files must be readable\n' >&2
  exit 2
fi
cd -- "$(dirname -- "$0")/.."
mkdir -p NoisyTournaments/Tables/Ext logs
failed=0
while read -r obj K lo hi base; do
  [[ -z $obj || $obj == \#* ]] && continue
  name="${obj}${K}_${lo}_${hi}"
  f="NoisyTournaments/Tables/Ext/${name}.lean"
  python3 scripts/gen_tables.py "$obj" "$K" "$lo-$hi" "$values" "$base" "$f" >/dev/null || { echo "$name GEN-FAIL"; failed=1; continue; }
  sed -i "s/^namespace NoisyTournament.Tables$/namespace NoisyTournament.Tables.Ext/; s/^end NoisyTournament.Tables$/end NoisyTournament.Tables.Ext/" "$f"
  start=$(date +%s)
  /usr/bin/time -v lake build "NoisyTournaments.Tables.Ext.${name}" > "logs/${name}.log" 2>&1
  rc=$?
  end=$(date +%s)
  mem=$(grep "Maximum resident" "logs/${name}.log" | awk '{print $NF}')
  if [ $rc -eq 0 ]; then st=OK; else st=FAIL; failed=1; fi
  echo "$name $st $((end-start))s maxrss_kb=$mem" | tee -a logs/ext_summary.txt
done < "$spec"
exit "$failed"
