from fractions import Fraction
from w3ref import FixedX, exps
from checks import canon_states
PAIRIDX={(0,1):0,(0,2):1,(1,2):2}
bad=0; n=0
for (U,V) in [(11,10),(3,2),(2,1),(5,2),(4,1),(9,1),(1001,1000)]:
    fx=FixedX(U,V); x=Fraction(U,V)
    for d in canon_states(26):
        Z=[sum(x**a for a in exps(d,y)) for y in range(3)]
        order=sorted(range(3),key=lambda y:-Z[y]); a,b,c=order
        got=fx.opt_set(d,1); n+=1
        if x*Z[b] <= Z[a]:
            pred=frozenset({0,1,2})
            if got!=pred: bad+=1; print('all-games case fails',d,U,V,got)
        elif Z[b] > Z[c]:
            pred=frozenset({PAIRIDX[tuple(sorted((a,b)))]})
            if got!=pred: bad+=1; print('unique a-b fails',d,U,V,got)
        else:
            if PAIRIDX[tuple(sorted((a,b)))] not in got: bad+=1; print('a-b not optimal',d,U,V,got)
print('Theorem 2 check: cases',n,'failures',bad)
