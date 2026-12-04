# Cycles cut three or more times. Target (THM2): the Theorem with charge_D replaced by o2_D, the second-largest cut overlap:
#   2|G| <= OPT(S_B) + 2W + sum_B o_D + sum_{D not B} o2_D.
# With (LV2) for T_D = o2_D (supplied by the two largest cuts, exactly as for m = 2) this would give 5/2 for all runs.
# Reports the largest excess of THM2 over runs that contain a cycle with m >= 3, and the per-level check of LV with T = o2.
import random, sys
from gadget import ov
from lv_check import opt_str, fcount

def opt_len(V):
    return len(opt_str(V)) if V else 0

def run_once(V, o, rnd):
    n = len(V)
    ed = sorted((-o[i][j], rnd.random(), i, j) for i in range(n) for j in range(n))
    out = [-1] * n; inn = [-1] * n; fs = list(range(n)); ls = list(range(n)); mo = [-1] * n; mi = [-1] * n; pos = {}
    for k, (x, _, a, b) in enumerate(ed):
        pos[a, b] = k
        if mo[a] < 0 and mi[b] < 0: mo[a] = b; mi[b] = a
        if out[a] < 0 and inn[b] < 0 and fs[a] != b:
            out[a] = b; inn[b] = a; s = fs[a]; t = ls[b]; ls[s] = t; fs[t] = s
    G = sum(map(len, V)) - sum(o[a][out[a]] for a in range(n) if out[a] >= 0)
    seen = set(); cyc = []
    for i in range(n):
        if i in seen: continue
        c = []; x = i
        while x not in seen: seen.add(x); c.append(x); x = mo[x]
        last = max(c, key=lambda x: pos[x, mo[x]]); cut = [x for x in c if out[x] != mo[x]]
        s = sorted((o[x][mo[x]] for x in cut), reverse=True)
        cyc.append(dict(c=c, w=sum(len(V[x]) - o[x][mo[x]] for x in c), oD=o[last][mo[last]], m=len(cut),
                        ch=sum(s) - s[0] if s else 0, o2=s[1] if len(s) > 1 else 0, B=len(cut) == 1 and cut[0] == last))
    return G, cyc

def evaluate(V, trials=400, seed=1, H=None):
    n = len(V); o = [[ov(a, b) for b in V] for a in V]; rnd = random.Random(seed)
    H = H or opt_str(V); best = None; cache = {}
    for _ in range(trials):
        G, cyc = run_once(V, o, rnd)
        if not any(C['m'] >= 3 for C in cyc): continue
        SB = tuple(sorted(x for C in cyc if C['B'] for x in C['c']))
        if SB not in cache: cache[SB] = opt_len([V[x] for x in SB])
        W = sum(C['w'] for C in cyc); oB = sum(C['oD'] for C in cyc if C['B'])
        rhs2 = cache[SB] + 2 * W + oB + sum(C['o2'] for C in cyc if not C['B'])
        rhs = cache[SB] + 2 * W + oB + sum(C['ch'] for C in cyc if not C['B'])
        # LV with T = o2 for "open" cycles (o2 > max(oD, w)), oD otherwise
        T = lambda C: max(C['oD'], C['o2']) if C['o2'] > max(C['oD'], C['w']) else C['oD']
        bad = [m for m in range(1, len(H) + 1)
               if sum(1 for C in cyc if C['oD'] >= 1 and C['w'] <= m <= T(C) + 1) > fcount(H, m) - fcount(H, m - 1) + 1]
        lvtot = sum(max(0, T(C) + 2 - C['w']) for C in cyc if C['oD'] >= 1)
        r = (2 * G - rhs2, 2 * G - rhs, G, len(H), tuple(sorted((C['w'], C['oD'], C['m'], C['ch'], C['o2']) for C in cyc)), bad, lvtot)
        if best is None or r[0] > best[0]: best = r
    return best

if __name__ == '__main__':
    fixed = {
        'seed': "abcdab cdabcd dabcda xdabcdzxdabcd abcdacyabcdac",
        'seed-res': "abcdab cdabcd dabcda dabcdXdabcd abcdaYabcda",
        'sm1': "abcdefabc bcdefabcde defabcdef defdfddfbcdefabcddefdfddfbcdefabc defabcdedefdfddfedefabcdedefdfddf fdaaaadc dbeffaeeffabc defffafd",
        'abac': "cabacaba abacabac bacabaca abacababacaba bacabacYbacabac",
    }
    for k, s in fixed.items():
        print(k, evaluate(s.split(), trials=2000))
    # hill climb on random small sets, objective = THM2 excess on runs with an m >= 3 cycle
    rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0); A = 'abc'
    def rand_set():
        while True:
            V = list({''.join(rnd.choice(A) for _ in range(rnd.randint(3, 9))) for _ in range(rnd.randint(5, 8))})
            V = [v for v in V if not any(v != u and v in u for u in V)]
            if 4 <= len(V) <= 8: return V
    def score(V):
        b = evaluate(V, trials=150, seed=rnd.random())
        return (-99, None) if b is None else (b[0], b)
    gbest = (-99, None, None)
    for restart in range(int(sys.argv[2]) if len(sys.argv) > 2 else 30):
        V = rand_set(); s, b = score(V)
        for it in range(60):
            W2 = list(V); i = rnd.randrange(len(W2)); w = list(W2[i]); op = rnd.random()
            if op < 0.4 and len(w) > 2: del w[rnd.randrange(len(w))]
            elif op < 0.8 and len(w) < 11: w.insert(rnd.randrange(len(w) + 1), rnd.choice(A))
            else: w[rnd.randrange(len(w))] = rnd.choice(A)
            W2[i] = ''.join(w)
            if len(set(W2)) < len(W2) or any(u != v and u in v for u in W2 for v in W2): continue
            s2, b2 = score(W2)
            if s2 >= s: V, s, b = W2, s2, b2
        if s > gbest[0]: gbest = (s, V, b)
        if b is not None and (s > -2 or b[5]): print('restart', restart, s, V, b)
    print('best THM2 excess over m>=3 runs:', gbest)
