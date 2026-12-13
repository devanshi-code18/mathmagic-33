#!/bin/sh
# Q4 (phase 3): Theorems A and C. Kernel only.
set -e
lake exe cache get
lake build MM33Q4
lake env lean AxQ4.lean > axioms_q4.check.txt
diff axioms_q4.check.txt axioms_q4.txt && echo "Q4 axioms OK"
