# Checks for the level form (LV) of the charged cover inequality, on explicit open-class instances.
# Lemma 1: for each cut edge f = (y -> b) of an open cycle, P_f = b[:o(f)] occurs at least twice in an optimal superstring H.
# (LV): sum_c #{m : w_c <= m <= T_c + 1} <= |H|, with T_c = max(o_c, charge_c) for open cycles, o_c otherwise
#       (only cycles with T_c + 1 >= w_c count). Per level: beta_m = f(m) - f(m-1) + 1 vs the number of cycles active at m.
import random, sys
from gadget import ov

def opt_str(V):
    n = len(V); o = [[ov(a, b) if i != j else 0 for j, b in enumerate(V)] for i, a in enumerate(V)]
    d = [[-1] * n for _ in range(1 << n)]; par = [[-1] * n for _ in range(1 << n)]
    for i in range(n): d[1 << i][i] = 0
    for m in range(1 << n):
        for i in range(n):
            if d[m][i] < 0: continue
            for j in range(n):
                if not m >> j & 1 and d[m][i] + o[i][j] > d[m | 1 << j][j]:
                    d[m | 1 << j][j] = d[m][i] + o[i][j]; par[m | 1 << j][j] = i
    m = (1 << n) - 1; j = max(range(n), key=lambda j: d[m][j]); order = []
    while j >= 0: order.append(j); pj = par[m][j]; m ^= 1 << j; j = pj
    order.reverse(); H = V[order[0]]
    for a, b in zip(order, order[1:]): H += V[b][o[a][b]:]
    assert all(s in H for s in V)
    return H

def occ(H, P): return sum(1 for i in range(len(H) - len(P) + 1) if H.startswith(P, i))
def fcount(H, m): return len({H[i:i + m] for i in range(len(H) - m + 1)}) if m > 0 else 1

def analyse(V, trials=3000, seed=1, prefer=None):
    rnd = random.Random(seed); n = len(V); o = [[ov(a, b) for b in V] for a in V]
    assert not any(i != j and V[i] in V[j] for i in range(n) for j in range(n))
    H = opt_str(V); seen_keys = set(); report = []
    for _ in range(trials):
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
            w = sum(len(V[x]) - o[x][mo[x]] for x in c); oD = o[last][mo[last]]
            s = [o[x][mo[x]] for x in cut]; ch = sum(s) - max(s) if s else 0
            cyc.append(dict(c=c, w=w, oD=oD, cut=cut, ch=ch, isB=len(cut) == 1 and cut[0] == last))
        if not any(C['ch'] > max(C['oD'], C['w']) for C in cyc): continue
        key = tuple(sorted((C['w'], C['oD'], len(C['cut']), C['ch']) for C in cyc))
        if key in seen_keys: continue
        seen_keys.add(key)
        # Lemma 1 and the stealing edge of each cut edge of an open cycle
        lem = []
        for C in cyc:
            if C['ch'] <= max(C['oD'], C['w']): continue
            for y in C['cut']:
                b = mo[y]; of = o[y][b]; P = V[b][:of]
                st = []
                if inn[b] >= 0 and pos[inn[b], b] < pos[y, b]: st.append(('head', V[inn[b]], o[inn[b]][b]))
                if out[y] >= 0 and pos[y, out[y]] < pos[y, b]: st.append(('tail', V[out[y]], o[y][out[y]]))
                lem.append((of, occ(H, P), [(k, v) for k, _, v in st]))
        # (LV)
        def T(C): return max(C['oD'], C['ch']) if C['ch'] > max(C['oD'], C['w']) else C['oD']
        lv = sum(max(0, T(C) + 2 - C['w']) for C in cyc if C['oD'] >= 1)
        old = sum(max(0, C['oD'] + 2 - C['w']) for C in cyc if C['oD'] >= 1)
        bad_levels = []
        for m in range(1, len(H) + 1):
            beta = fcount(H, m) - fcount(H, m - 1) + 1
            act = sum(1 for C in cyc if C['oD'] >= 1 and C['w'] <= m <= T(C) + 1)
            if act > beta: bad_levels.append((m, act, beta))
        report.append(dict(key=key, G=G, H=len(H), lem=lem, LV=(lv, len(H)), old=old, bad=bad_levels))
    return H, report

if __name__ == '__main__':
    inst = {
        'seed': "abcdab cdabcd dabcda xdabcdzxdabcd abcdacyabcdac",
        'sm1': "abcdefabc bcdefabcde defabcdef defdfddfbcdefabcddefdfddfbcdefabc defabcdedefdfddfedefabcdedefdfddf fdaaaadc dbeffaeeffabc defffafd",
        'sm2': "abcdefabcd bcdefabcdef defabcdefa cbacacabbbcdefabcdccbacacabbbcdefabcd defabcdefcbacacabbbdefabcdefcbacacabb ddbcdefbcdefacdbcdefbcdef abcdaebfedab abcdecbcdefabfcbcdecbcdefa",
    }
    for name, s in inst.items():
        H, rep = analyse(s.split(), trials=int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
        print(name, '|H| =', len(H), 'open-class run shapes:', len(rep))
        for r in rep[:6]:
            print('  cycles(w,oD,m,charge)', r['key'], 'G', r['G'])
            print('    cut edges (o(f), #occ of P_f in H, stealers):', r['lem'])
            print('    LV sum', r['LV'][0], '<= |H|', r['LV'][1], '(cover_ineq sum', r['old'], ') | levels where active > beta:', r['bad'])
