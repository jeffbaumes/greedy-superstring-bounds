# lv_check on the gadget2.py family of open-class two-cut instances (and variants with a hidden D copy).
import random, string
from lv_check import analyse
rnd = random.Random(7); U = 'ABCDEFGH'; word = lambda n: ''.join(rnd.choice(U) for _ in range(n))
tot = 0; bad = 0; lem_bad = 0
for w, d in ((6, 2), (8, 3), (12, 5)):
    root = (string.ascii_lowercase + string.digits)[:w]; R = lambda s, t: ''.join(root[i % w] for i in range(s, t))
    e1 = 2 * w - d - 1; a = (0, 1, 1 + d)
    for dd in (0, 1, 2):
        e = (e1 + dd, e1 + d + dd, e1 + d + 1 + dd)
        for h in range(0, w):
            S = [R(a[i], e[i]) for i in range(3)]; g = word(max(e[0] - a[1], e[1] - a[2]))
            x = R(a[1], e[0]); z = R(a[2], e[1]); V = S + [g + x + 'X' + g + x, z + g + 'Y' + z + g]
            if h: V.append(R(e[0] - min(w + dd, e[0] - a[1]), e[0] + w + h) + word(5))
            try: H, rep = analyse(V, trials=800, seed=h)
            except AssertionError: continue
            for r in rep:
                tot += 1
                m2 = [l for l in r['lem'] if l[2]]
                if any(l[1] < 2 for l in m2): lem_bad += 1; print('Lemma1 fails', w, dd, h, r['key'], r['lem'])
                if r['bad'] and all(k[2] <= 2 for k in r['key']): bad += 1; print('LV level fails (m<=2)', w, dd, h, r['key'], r['bad'])
print('open-class run shapes', tot, '| Lemma 1 failures (direct steals)', lem_bad, '| per-level failures with all m<=2', bad)
