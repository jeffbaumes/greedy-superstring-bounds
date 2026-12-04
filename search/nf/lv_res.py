# Resonant loops: the stealing loop's period w_c lies in [o - w_D + 2, o + 1]. Builds instances by hand and runs lv_check.analyse.
import sys
from lv_check import analyse
def R(u, s, t): return ''.join(u[i % len(u)] for i in range(s, t))
def build(u, seg, sep1, sep2):
    # D = strings R(u, s, e); cuts: largest two overlaps. Head stealer X = P sep1 P (P = prefix of b1 of length o1);
    # tail stealer Z = Q sep2 Q (Q = suffix of y2 of length o2).
    S = [R(u, s, e) for s, e in seg]
    return S
def run(name, V, trials=1500):
    try: H, rep = analyse(V, trials=trials)
    except AssertionError: print(name, 'not substring-free'); return
    for r in rep:
        if all(k[2] <= 2 for k in r['key']):
            print(name, '|H|', len(H), r['key'], 'lem', r['lem'], 'LV', r['LV'], 'bad levels', r['bad'])
    if not rep: print(name, 'no open-class run')
# seed D: abcd, strings [0,6) [2,8) [3,9); cut overlaps 5 (b1 = dabcda, P = dabcd) and 5 (y2 = dabcda, Q = abcda)
D = ['abcdab', 'cdabcd', 'dabcda']
for r1 in range(0, 4):
    for r2 in range(0, 4):
        s1 = 'xyz'[:r1] ; s2 = 'uvw'[:r2]
        X = s1 + 'dabcd' + 'X' + s1 + 'dabcd'          # period 6 + r1 (o = 5: window [3, 6])
        Z = 'abcda' + 'Y' + s2 + 'abcda' + s2           # period 6 + r2
        run(f'seed r1={r1} r2={r2} wX={6+r1} wZ={6+r2}', D + [X, Z])
