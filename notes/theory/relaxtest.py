import sys
from three import V, step, PARTS
from fractions import Fraction
# evaluate V at numeric x (as polynomial coefficients); use value at x=1/2 for comparisons (exact Fractions)
def val(m,r,x=Fraction(1,2)):
    return sum(c*x**i for i,c in enumerate(V(tuple(sorted(m,reverse=True)),r)))
def f(a,b,c,r): return val((abs(a),abs(b),abs(c)),r)
r=int(sys.argv[1])
# H1: Dz f(u,v,z) = f(u,v,z+1)-f(u,v,z-1) depends only on u+v (and z) for u>=v>z>=1? test pairs (u+1,v-1) vs (u-1,v+1) i.e. same sum
viol=0; tot=0
for z in range(0,8):
  for v in range(z,14):
    for u in range(v,16):
      if (u-v)%2 or (v-z)%2: continue
      # compare (u+1,v-1) and (u-1,v+1) at third coordinate z+-1  -> exactly C vs D at state (u,v,z)
      C=f(u+1,v-1,z+1,r-1)+f(u-1,v+1,z-1,r-1)
      D=f(u+1,v-1,z-1,r-1)+f(u-1,v+1,z+1,r-1)
      tot+=1
      if C!=D: viol+=1
print('r',r,'C vs D violations',viol,'of',tot)
