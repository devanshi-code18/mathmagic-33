import json, subprocess, os, sys
from concurrent.futures import ThreadPoolExecutor
M = json.load(open(__import__('sys').argv[1])); sh = sorted(M['shards'])
os.makedirs('/tmp/hash', exist_ok=True)
def run(a):
    k, key = a; P, t = key.split('|')
    env = dict(os.environ, HASHOUT=f'/tmp/hash/{k}.bin')
    o = subprocess.run(['./gshard', 'shard', '17', t, P, '20', '700000', '-'], capture_output=True, text=True, env=env)
    return 'FALSE' in o.stdout
with ThreadPoolExecutor(140) as pool: ok = list(pool.map(run, list(enumerate(sh))))
print('shards', len(ok), 'all refuted', all(ok))
