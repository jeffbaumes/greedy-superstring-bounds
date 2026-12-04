# Independence at each level, by exact rank in the cycle space of R_m(H).
# At level m: Gamma_c for every cover cycle c with w_c <= m whose length-m windows all occur in H (count_level's hypothesis;
# this includes D itself when H has all of D's windows). Extra walks: for each cut f of an open cycle, the closed walks of H
# between consecutive occurrences of P_f. Reports, per level in the target range of each open D:
#   'GammaD' if D's own cycle is present, else 'walk' if some walk is outside the span, else 'absorbed-1' (some walk is a multiple
#   of one Gamma) or 'absorbed-many' (in the span, but of no single Gamma).
import random, sys
from gadget import ov
from lv_check import opt_str

PR = 1000003
def rank(vecs):
    rows = []; piv = []
    for v in vecs:
        v = {k: x % PR for k, x in v.items() if x % PR}
        for p, r in zip(piv, rows):
            if p in v:
                f = v[p]; v = {k: (v.get(k, 0) - f * r.get(k, 0)) % PR for k in set(v) | set(r)}; v = {k: x for k, x in v.items() if x}
        if v:
            p = min(v); inv = pow(v[p], PR - 2, PR); v = {k: x * inv % PR for k, x in v.items()}
            for i, r in enumerate(rows):
                if p in r:
                    f = r[p]; rows[i] = {k: (r.get(k, 0) - f * v.get(k, 0)) % PR for k in set(r) | set(v)}; rows[i] = {k: x for k, x in rows[i].items() if x}
            rows.append(v); piv.append(p)
    return len(rows)

def runs(V, trials, seed):
    n = len(V); o = [[ov(a, b) for b in V] for a in V]; rnd = random.Random(seed); out = []
    for _ in range(trials):
        ed = sorted((-o[i][j], rnd.random(), i, j) for i in range(n) for j in range(n))
        G = [-1] * n; inn = [-1] * n; fs = list(range(n)); ls = list(range(n)); mo = [-1] * n; mi = [-1] * n; pos = {}
        for k, (x, _, a, b) in enumerate(ed):
            pos[a, b] = k
            if mo[a] < 0 and mi[b] < 0: mo[a] = b; mi[b] = a
            if G[a] < 0 and inn[b] < 0 and fs[a] != b:
                G[a] = b; inn[b] = a; s = fs[a]; t = ls[b]; ls[s] = t; fs[t] = s
        seen = set(); cyc = []
        for i in range(n):
            if i in seen: continue
            c = []; x = i
            while x not in seen: seen.add(x); c.append(x); x = mo[x]
            last = max(c, key=lambda x: pos[x, mo[x]]); cut = [x for x in c if G[x] != mo[x]]
            w = sum(len(V[x]) - o[x][mo[x]] for x in c)
            merged = V[c[0]]
            for a, b in zip(c, c[1:]): merged += V[b][o[a][b]:]
            s = sorted((o[x][mo[x]] for x in cut), reverse=True)
            cyc.append(dict(c=c, w=w, u=merged[:w], oD=o[last][mo[last]], cut=cut, o2=s[1] if len(s) > 1 else 0,
                            B=len(cut) == 1 and cut[0] == last, cutP=[(V[mo[x]][:o[x][mo[x]]]) for x in cut]))
        out.append(cyc)
    return out

def wins(u, m):
    w = len(u); T = u * (m // w + 2); return {T[i:i + m] for i in range(w)}

def analyse(V, trials=600, seed=1):
    H = opt_str(V); res = {}; seenk = set()
    for cyc in runs(V, trials, seed):
        opens = [C for C in cyc if not C['B'] and C['o2'] > max(C['oD'], C['w'])]
        if not opens: continue
        key = tuple(sorted((C['w'], C['oD'], len(C['cut']), C['o2']) for C in cyc))
        if key in seenk: continue
        seenk.add(key)
        rep = []
        for m in range(2, len(H)):
            Hw = {H[i:i + m] for i in range(len(H) - m + 1)}
            act = [C for C in cyc if C['w'] <= m and len(C['u']) and wins(C['u'], m) <= Hw]
            gam = [{e: 1 for e in wins(C['u'], m)} for C in act]
            r0 = rank(gam)
            for D in opens:
                M = max(D['oD'], D['w'])
                if not (M + 2 <= m <= D['o2'] + 1): continue
                if any(C is D for C in act): rep.append((m, 'GammaD')); continue
                walks = []
                for P in D['cutP']:
                    if len(P) < m - 1: continue
                    occ = [i for i in range(len(H) - len(P) + 1) if H.startswith(P, i)]
                    for a, b in zip(occ, occ[1:]):
                        v = {}
                        for i in range(a, b): e = H[i:i + m]; v[e] = v.get(e, 0) + 1
                        walks.append(v)
                if rank(gam + walks) > r0: rep.append((m, 'walk')); continue
                single = any(len(set(v) - set(g)) == 0 and len({v[e] for e in v}) == 1 and set(v) == set(g) for v in walks for g in gam)
                rep.append((m, 'absorbed-1' if single else 'absorbed-many'))
            if r0 != len(act): rep.append((m, f'ACTIVE-DEPENDENT {r0}<{len(act)}'))
        res[key] = rep
    return H, res

if __name__ == '__main__':
    import string
    inst = {
        'seed': "abcdab cdabcd dabcda xdabcdzxdabcd abcdacyabcdac",
        'seed-res': "abcdab cdabcd dabcda dabcdXdabcd abcdaYabcda",
        'seed-res1': "abcdab cdabcd dabcda dabcdcxdabcd abcdacabcdac",
        'sm1': "abcdefabc bcdefabcde defabcdef defdfddfbcdefabcddefdfddfbcdefabc defabcdedefdfddfedefabcdedefdfddf fdaaaadc dbeffaeeffabc defffafd",
        'sm2': "abcdefabcd bcdefabcdef defabcdefa cbacacabbbcdefabcdccbacacabbbcdefabcd defabcdefcbacacabbbdefabcdefcbacacabb ddbcdefbcdefacdbcdefbcdef abcdaebfedab abcdecbcdefabfcbcdecbcdefa",
        'abac': "cabacaba abacabac bacabaca abacababacaba bacabacYbacabac",
    }
    rnd = random.Random(7); U = 'ABCDEFGH'; word = lambda n: ''.join(rnd.choice(U) for _ in range(n))
    for w, d in ((6, 2), (8, 3)):
        root = (string.ascii_lowercase + string.digits)[:w]; R = lambda s, t: ''.join(root[i % w] for i in range(s, t))
        e1 = 2 * w - d - 1; a = (0, 1, 1 + d)
        for dd in (0, 1):
            e = (e1 + dd, e1 + d + dd, e1 + d + 1 + dd); S = [R(a[i], e[i]) for i in range(3)]
            x = R(a[1], e[0]); z = R(a[2], e[1])
            for tag, gx, gz in (('long', word(e[0]), word(e[0])), ('resZ', word(e[0]), 'Q'), ('resX', 'Q', word(e[0]))):
                inst[f'g{w}{dd}{tag}'] = ' '.join(S + [gx + x + 'X' + gx + x, z + gz + 'Y' + z + gz])
    tally = {}
    for name, s in inst.items():
        try: H, res = analyse(s.split())
        except AssertionError: print(name, 'not substring-free'); continue
        for key, rep in res.items():
            print(name, key, rep)
            for _, k in rep: tally[k] = tally.get(k, 0) + 1
    print('tally', tally)
