#!/bin/bash
# run a command from a frozen copy of the committed code (edits to the repo cannot leak into running workers)
# usage: ./snaprun.sh OUTNAME python3 script.py args...   -> out/OUTNAME.jsonl, out/OUTNAME.err
set -e
cd ~/mm33/M2
sha=$(git rev-parse --short HEAD)
d=/tmp/m2snap/$sha
if [ ! -d $d ]; then mkdir -p $d && git archive HEAD | tar -x -C $d; fi
name=$1; shift
cd $d && "$@" > ~/mm33/M2/out/$name.jsonl 2> ~/mm33/M2/out/$name.err
echo "[$sha] $name done"
