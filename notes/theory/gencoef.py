import sys, json; sys.path.insert(0,'.')
from hexpol import run
Nmax=int(sys.argv[1])
res,_=run(Nmax)
json.dump([{str(k):v for k,v in t.items()} for t in res], open(f'k3R_coef_{Nmax}.json','w'))
print('done')
