# Both cut edges resonant: gadget2 family with the loops' gap word g removed (loop period o+1),
# and the seed with both loops of period o+1.
import random, string
from lv_check import analyse
rnd = random.Random(3); U = 'ABCDEFGH'; word = lambda n: ''.join(rnd.choice(U) for _ in range(n))
def show(tag, V, trials=1500):
    try: H, rep = analyse(V, trials=trials, seed=1)
    except AssertionError: print(tag, 'not substring-free'); return 0
    k = 0
    for r in rep:
        if all(c[2] <= 2 for c in r['key']):
            k += 1; print(tag, '|H|', len(H), r['key'], 'lem', r['lem'], 'LV', r['LV'], 'bad', r['bad'])
    if not k: print(tag, 'no m<=2 open run;', len(rep), 'open runs with m>=3')
    return k
show('seed both o+1', ['abcdab', 'cdabcd', 'dabcda', 'dabcdXdabcd', 'abcdaYabcda'])
show('seed both o+1 v2', ['abcdab', 'cdabcd', 'dabcda', 'xdabcdXxdabcd'[1:], 'abcdacYabcdac'[:-1]])
for w, d in ((6, 2), (8, 3), (12, 5)):
    root = (string.ascii_lowercase + string.digits)[:w]; R = lambda s, t: ''.join(root[i % w] for i in range(s, t))
    e1 = 2 * w - d - 1; a = (0, 1, 1 + d)
    for dd in (0, 1, 2):
        e = (e1 + dd, e1 + d + dd, e1 + d + 1 + dd); S = [R(a[i], e[i]) for i in range(3)]
        x = R(a[1], e[0]); z = R(a[2], e[1])
        for gx, gz in (('', ''), ('', 'Q'), ('Q', '')):
            V = S + [gx + x + 'X' + gx + x, z + gz + 'Y' + z + gz]
            show(f'gadget w={w} d={d} dd={dd} gx={gx!r} gz={gz!r} o1={e[0]-a[1]} o2={e[1]-a[2]}', V)
