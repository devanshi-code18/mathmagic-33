# Root volume (Hamming-ball) bounds for R and W, exact rationals.
from fractions import Fraction as F
from math import comb, factorial
def top(slots, items):  # items: (value, mult)
    s = 0
    for v, m in sorted(items, key=lambda t: -t[0]):
        k = min(m, slots); s += k * v; slots -= k
        if not slots: break
    return s
def vbR(K, N):
    num = top(2**N, [(2**(N-u), factorial(K)*comb(N, u)) for u in range(N+1)])
    return F(num, factorial(K)*3**N)
def vbW(K, N):
    num = top(2**N, [(factorial(K-1)*2**(N-u), K*comb(N, u)) for u in range(N+1)])
    return F(num, factorial(K)*3**N)
FR = {(2,0):'1/2',(3,0):'1/6',(4,0):'1/24',(5,0):'1/120',(6,0):'1/720',
(2,1):'2/3',(3,1):'2/9',(4,1):'1/18',(5,1):'1/90',(6,1):'1/540',
(2,2):'2/3',(3,2):'8/27',(4,2):'2/27',(5,2):'2/135',(6,2):'1/405',
(2,3):'20/27',(3,3):'28/81',(4,3):'8/81',(5,3):'8/405',(6,3):'4/1215',
(2,4):'20/27',(3,4):'88/243',(4,4):'32/243',(5,4):'32/1215',(6,4):'16/3645',
(2,5):'64/81',(3,5):'296/729',(4,5):'112/729',(5,5):'128/3645',(6,5):'64/10935',
(2,6):'64/81',(3,6):'944/2187',(4,6):'352/2187',(5,6):'512/10935',(6,6):'256/32805',
(2,7):'1808/2187',(3,7):'2992/6561',(4,7):'1216/6561',(5,7):'1984/32805',(6,7):'1024/98415'}
if __name__ == '__main__':
    print("R: K N friedman vb  tight?")
    for (K,N),v in sorted(FR.items()):
        b = vbR(K,N); f = F(v)
        print(K, N, v, b, 'TIGHT' if b == f else ('gap %.5f' % float(b-f)))
