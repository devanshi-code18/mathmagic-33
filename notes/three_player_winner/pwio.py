import re, pickle
import flint
from pw import Alg, PW
def parsepoly(s):
    s = s.replace(' ', '')
    terms = re.findall(r'([+-]?)(\(?-?\d*\)?)\*?(x(\^\d+)?)?', s)
    coeffs = {}
    for sign, coef, xx, pw in terms:
        if coef == '' and xx == '': continue
        c = coef.strip('()')
        c = int(c) if c not in ('', '+', '-') else 1
        if sign == '-': c = -c
        k = 0 if xx == '' else (1 if pw == '' else int(pw[1:]))
        coeffs[k] = coeffs.get(k, 0) + c
    n = max(coeffs) + 1
    return flint.fmpz_poly([coeffs.get(i, 0) for i in range(n)])
def alg(t): return None if t is None else Alg(parsepoly(t[0]), t[1])
def toPW(ser): return PW([Alg(parsepoly(f), i) for f, i in ser[0]], [flint.fmpz_poly(c) for c in ser[1]])
def load(R): return pickle.load(open(f'w3pw_R{R}.pkl', 'rb'))
