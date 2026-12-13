#!/usr/bin/env bash
# Clean-clone rebuild of a bundle, module by module (reuses Mathlib packages from LA).
set -u
B=$1; D=$2
rm -rf "$D"; git clone -q "$B" "$D"; cd "$D"
mkdir -p .lake && cp -a /var/twsvcscm/mm33/LA/.lake/packages .lake/
export PATH=$HOME/.elan/bin:$PATH
lake build > logs_root.txt 2>&1; echo "root rc=$?"
for f in NoisyTournaments/Tables/*.lean NoisyTournaments/Tables/Ext/*.lean NoisyTournaments/Strategies/*.lean NoisyTournaments/Friedman.lean; do
  m=$(echo "${f%.lean}" | tr / .)
  s=$(date +%s); lake build "$m" > /tmp/cv_last.log 2>&1; rc=$?; e=$(date +%s)
  echo "$m rc=$rc $((e-s))s"
  [ $rc -ne 0 ] && grep -A5 "error" /tmp/cv_last.log | head -20
done
python3 scripts/gen_axioms.py >/dev/null
lake env lean --load-dynlib=.lake/build/lib/libNoisyTournaments_NoisyKernel.so scripts/Axioms.lean > axioms_clean.txt 2>&1
grep -c "depends on axioms" axioms_clean.txt
diff <(grep -o "'[^']*' depends" axioms_clean.txt | sort) <(grep -o "'[^']*' depends" /var/twsvcscm/mm33/LA/axioms.txt | sort) && echo "axioms list identical"
