#!/usr/bin/env bash
# Build Lean modules from a list file with at most P concurrent `lake build` processes.
# Usage: pool.sh P modules.txt   (prebuild shared dependencies first)
set -u
P=$1; LIST=$2
cd "$(dirname "$0")/../.."
xargs -P "$P" -n 1 -I{} sh -c 'start=$(date +%s); out=$(lake build {} 2>&1); rc=$?; echo "$(date +%T) {} rc=$rc $(( $(date +%s)-start ))s $(echo "$out" | grep -E "error" | head -2 | tr "\n" " ")"' < "$LIST"
