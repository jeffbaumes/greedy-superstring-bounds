# Lemma (I) check: look for a run where an open cycle is cut exactly twice (cycles all m <= 2) and the per-level
# count (LV2, T = charge) fails at some level, i.e. both cuts absorbed in the optimal H. Hill-climb from seed instances.
import random, sys
from lv_check import analyse
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
seeds = ["abcdab cdabcd dabcda dabcdXdabcd abcdaYabcda", "abcdab cdabcd dabcda xdabcdzxdabcd abcdacyabcdac",
         "abcdab cdabcd dabcda dabcdXdabcd abcdacyabcdac", "cabacaba abacabac bacabaca abacababacaba bacabacYbacabac"]
A = 'abcdXYxyz'
def score(V):
    try: H, rep = analyse(V, trials=250, seed=rnd.random())
    except AssertionError: return -9, None
    best = (-9, None)
    for r in rep:
        if not all(c[2] <= 2 for c in r['key']): continue
        s = max((a - b for _, a, b in r['bad']), default=0) - 0.001 * len(V)
        if s > best[0]: best = (s, r)
    return best
found = []
for it0, s0 in enumerate(seeds * 3):
    V = s0.split(); s, r = score(V)
    for it in range(120):
        W = list(V); i = rnd.randrange(len(W)); w = list(W[i]); op = rnd.random()
        if op < 0.3 and len(w) > 3: del w[rnd.randrange(len(w))]
        elif op < 0.6 and len(w) < 16: w.insert(rnd.randrange(len(w) + 1), rnd.choice(A))
        elif op < 0.9: w[rnd.randrange(len(w))] = rnd.choice(A)
        elif len(W) < 7: W.append(''.join(rnd.choice(A) for _ in range(rnd.randint(4, 9))))
        if op < 0.9: W[i] = ''.join(w)
        if len(set(W)) < len(W) or any(u != v and u in v for u in W for v in W): continue
        s2, r2 = score(W)
        if s2 >= s: V, s, r = W, s2, r2
    print('start', it0, 'best', round(s, 3), V if r else '', (r['key'], r['bad']) if r else 'no m<=2 open run')
    if r and r['bad']: found.append((V, r))
print('runs with LV2 failing for twice-cut cycles:', len(found))
