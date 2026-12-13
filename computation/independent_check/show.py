import sys,json
for l in sys.stdin:
  try: r=json.loads(l)
  except: print(l,end=''); continue
  print(r['obj'],r['K'],r['N'],r['value'],r['dec'],r['friedman'],r['cmp'],'states',r['states'],'canon',r['canon_calls'],r['secs'],'s',flush=True)
