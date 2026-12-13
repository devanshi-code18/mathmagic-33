# Builds RESULTS.md from the recorded values (exact rationals).
from fractions import Fraction as F
from math import factorial
from vbound import vbR
tri = lambda K, N: F(4**N, factorial(K) * 3**N)
R = []  # (K, N, value or None, lb, ub, status)
def r(K, N, v, st): R.append((K, N, F(v), st))
for N in (8, 9): r(6, N, tri(6, N), 'PROVED trivial bound attained')
for N in (10, 11, 12): r(6, N, vbR(6, N), 'PROVED = VB (strategy + VB)')
r(6, 13, '26624/885735', 'CHECKED exact: DP, BB, min-loss agree; < VB')
r(6, 14, '1396736/43046721', 'CHECKED exact: BB, min-loss agree; < VB')
for N in range(8, 12): r(7, N, tri(7, N), 'PROVED trivial (T_7 = 11)')
r(7, 12, '1042432/167403915', 'CHECKED exact: DP, BB, min-loss; < trivial')
for N in (13, 14, 15): r(7, N, vbR(7, N), 'PROVED = VB')
r(7, 16, '27508736/2711943423', 'CHECKED exact: BB, min-loss; 4.84% < VB')
for N in range(12, 15): r(8, N, tri(8, N), 'PROVED trivial (T_8 = 14)')
r(8, 15, '557056/301327047', 'CHECKED exact: BB, min-loss; < VB')
for N in (16, 17, 18): r(8, N, vbR(8, N), 'PROVED = VB')
for N in range(12, 19): r(9, N, tri(9, N), 'PROVED trivial (T_9 = 18)')
for N in (19, 20, 21): r(9, N, vbR(9, N), 'PROVED = VB')
for N in range(14, 22): r(10, N, tri(10, N), 'PROVED trivial (T_10 = 21)')
for N in (22, 23, 24): r(10, N, vbR(10, N), 'PROVED = VB')
W = [  # K, N, LB, UB, note
 (8, 10, '2124434/6200145', None, 'exact (DP)'),
 (8, 11, '784/2187', None, 'exact (DP)'),
 (8, 12, '6897584/18600435', None, 'exact (parallel DP D=N); restricted top-4 strategy attains'),
 (8, 13, '4287424/11160261', '4287424/11160261', 'exact: depth-11 DP+VB bound = strategy value (= M3)'),
 (8, 14, '1193162237/3013270470', '2387663071/6026540940', 'M3 exact 1193268737/3013270470 inside'),
 (8, 15, '204932992/502211745', '6624640/14348907', 'UB = class bound'),
 (8, 16, '379387712/903981141', '2121735124/4519905705', 'UB depth-9 BB'),
 (9, 12, '55917056/167403915', None, 'exact (parallel DP D=N; = M3); top-3 strategy attains'),
 (9, 13, '522534448/1506635235', None, 'exact (parallel DP D=N, E=3); top-3 strategy attains'),
 (9, 14, '539718656/1506635235', '539718656/1506635235', 'exact: LB = M3 exact optimum (my depth-12 UB 1619499506/4519905705)'),
 (9, 15, '5014312048/13559717115', '5014312048/13559717115', 'exact: LB = M3 exact optimum (my depth-12 UB 61190140003/162716605380)'),
 (9, 16, '15498217802/40679151345', '47130771589/122037454035', 'UB depth-13 DP+VB'),
 (9, 17, '143409095299/366112362105', '148651161556/366112362105', 'UB depth-13 DP+VB'),
 (10, 12, '4014031/13286025', None, 'exact (parallel DP D=N; = M3); top-3 strategy attains'),
 (10, 13, '92912/295245', '92912/295245', 'exact: depth-12 DP+VB bound = strategy value (= M3)'),
 (10, 14, '817660418/2511058725', '817660418/2511058725', 'exact: LB = M3 exact optimum (my depth-12 UB 4908353753/15066352350)'),
 (10, 15, '895888/2657205', '373391728867/1084777369200', 'UB depth-12 DP+VB'),
 (10, 16, '23567898224/67798585575', '24750372034/67798585575', 'UB depth-12 DP+VB'),
 (10, 17, '218579542336/610187270175', '235222288148/610187270175', 'UB depth-12 DP+VB'),
 (9, 18, '12629815592/31381059609', '479609742214/1098337086315', 'UB depth-12 DP+VB'),
 (10, 18, '224751374368/610187270175', '297327473711/732224724210', 'UB depth-12 DP+VB'),
]
with open('RESULTS.md', 'w') as f:
    f.write('# M5 results (exact rationals)\n\n## R (ranking)\n| K | N | value | decimal | status |\n|---|---|---|---|---|\n')
    for K, N, v, st in R: f.write(f'| {K} | {N} | {v} | {float(v):.6g} | {st} |\n')
    f.write('\nNot VB-attainable (tightness search, exhaustive): R(6,13), R(6,14), R(7,12), R(7,16), R(8,15), R(8,19), R(9,23). R(8,19): LB 157564928/52301766015 (beam-2 strategy), UB VB - 786432/(8! 3^19) (min-loss search lower bound on the loss).\n')
    f.write('\n## W (winner), K >= 8\n| K | N | LB (strategy, exact) | UB (certified) | gap | note |\n|---|---|---|---|---|---|\n')
    for K, N, lb, ub, note in W:
        L = F(lb); U = F(ub) if (ub and ub != '0') else L
        f.write(f'| {K} | {N} | {L} = {float(L):.6f} | {U} = {float(U):.6f} | {float(U-L):.2g} | {note} |\n')
print(open('RESULTS.md').read())
