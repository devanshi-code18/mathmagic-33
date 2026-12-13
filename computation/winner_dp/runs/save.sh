#!/bin/bash
# commit results and upload a fresh bundle (state survives node loss)
cd ~/mm33/M3
python3 tools/merge_values.py >/dev/null && python3 tools/fix_decimals.py
python3 - <<'PY'
import os
big=[f for f in sorted(os.listdir('results/strategies')) if os.path.getsize('results/strategies/'+f)>2_000_000]
s=open('.gitignore').read().split('# big strategy files')[0].rstrip('\n')+'\n# big strategy files (in the strategies tarball artifact)\n'+''.join(f'results/strategies/{f}\n' for f in big)
open('.gitignore','w').write(s)
PY
git add -A && git commit -qm "auto-save: $1" 
git bundle create /tmp/mm33_M3_auto.bundle --all 2>/dev/null
meta artifacts.artifact create --file=file:///tmp/mm33_M3_auto.bundle --title="mm33 M3 bundle auto ($1)" --idempotency-key=mm33-m3-auto-$(date +%s) 2>&1 | grep -E "url:"
