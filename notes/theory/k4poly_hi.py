import sys
sys.argv=['k4poly.py','4','14']
exec(open('k4poly.py').read().replace("for N in range(1,Nmax+1):","for N in range(13,Nmax+1):"))
