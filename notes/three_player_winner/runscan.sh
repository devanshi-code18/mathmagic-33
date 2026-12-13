#!/bin/bash
# args: list of U/V
for uv in "$@"; do
  U=${uv%/*}; V=${uv#*/}
  echo "$U $V"
done | xargs -P 8 -n 2 sh -c './w3fast12 $0 $1 120 > scan120/rho_$0_$1.txt'
