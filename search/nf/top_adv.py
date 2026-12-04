# Adversarial test of the top-window dichotomy: cover the D-only positions of the resonant seed with extra strings.
import random
from rank_check import analyse as rank_an, runs, wins
from lv_check import opt_str
from top_check import lam
base = "abcdab cdabcd dabcda dabcdXdabcd abcdaYabcda".split()
for extra in ([], ['Zcd'], ['abW'], ['Zcd', 'abW'], ['Zc', 'bW'], ['ZZcdab', 'cdabWW'], ['Zcdab', 'dabW']):
    V = base + extra
    try: H, res = rank_an(V)
    except AssertionError: print(extra, 'not substring-free'); continue
    for cyc in runs(V, 600, 1):
        opens = [C for C in cyc if not C['B'] and C['o2'] > max(C['oD'], C['w'])]
        if not opens: continue
        SB = [V[x] for C in cyc if C['B'] for x in C['c']]
        dB = len(H) - (len(opt_str(SB)) if SB else 0)
        sf = sum(max(0, C['o2'] + 1 - max(lam(C['u'], H), C['oD'] + 1)) for C in opens)
        key = tuple(sorted((C['w'], C['oD'], len(C['cut']), C['o2']) for C in cyc))
        print(extra, H, key, 'levels', res.get(key), 'shortfall', sf, 'OPT-OPT(S_B)', dB)
        break
