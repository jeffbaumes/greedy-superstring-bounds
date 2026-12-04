# Top window: shortfall_D = number of target levels (up to o2+1) not covered by GC for open D
# vs the discarded hosting cost OPT(S) - OPT(S_B).
from rank_check import runs, wins
from lv_check import opt_str
import rank_check as rc
def lam(u, H):
    m = len(u); Hw = lambda k: {H[i:i + k] for i in range(len(H) - k + 1)}
    while m + 1 <= len(H) and wins(u, m + 1) <= Hw(m + 1): m += 1
    return m if wins(u, m) <= Hw(m) else 0
import sys, random, string
exec(open('rank_check.py').read().split("if __name__ == '__main__':")[1].split('tally = {}')[0].replace('\n    ', '\n'))
for name, s in inst.items():
    V = s.split()
    try: H = opt_str(V)
    except AssertionError: continue
    seen = set()
    for cyc in runs(V, 600, 1):
        opens = [C for C in cyc if not C['B'] and C['o2'] > max(C['oD'], C['w'])]
        if not opens: continue
        key = tuple(sorted((C['w'], C['oD'], len(C['cut']), C['o2']) for C in cyc))
        if key in seen: continue
        seen.add(key)
        SB = [V[x] for C in cyc if C['B'] for x in C['c']]
        dB = len(H) - (len(opt_str(SB)) if SB else 0)
        sf = sum(max(0, C['o2'] + 1 - max(lam(C['u'], H), C['oD'] + 1)) for C in opens)
        print(f'{name:10s} {key}  shortfall {sf}  OPT-OPT(S_B) {dB}  {"OK" if sf <= dB else "FAIL"}')
