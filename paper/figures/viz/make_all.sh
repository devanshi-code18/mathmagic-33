#!/bin/sh
# Re-render every figure + the HTML tables from data/ filtered by a ranges file.
#   ./make_all.sh                         -> ranges.json (all computed values; preview)
#   ./make_all.sh ranges_verified.json    -> only the Lean-verified subset
# Needs python3 with matplotlib and numpy.
cd "$(dirname "$0")"
if [ -n "$1" ]; then cp ranges.json .ranges_backup.json; cp "$1" ranges.json; fi
for f in fig0 fig1 fig2 fig3 fig4 fig5 make_html; do python3 $f.py || { [ -n "$1" ] && mv .ranges_backup.json ranges.json; exit 1; }; done
if [ -n "$1" ]; then mv .ranges_backup.json ranges.json; fi
echo "figures in ./out"
