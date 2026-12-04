# Non-trivial resonance: D word 'abac' (w_D = 4), cut overlap word P = 'abacaba' (o = 7) also has period 6,
# so a loop with word 'abacab' (w_c = 6 < o) can host it. Second cut: P' = 'bacabac', loop of period o+1 (trivial) or longer.
from lv_check import analyse
def R(s, t, u='abac'): return ''.join(u[i % len(u)] for i in range(s, t))
D = [R(3, 11), R(4, 12), R(5, 13)]
print('D', D)
loops1 = {'res6': 'abacababacaba', 'res6long': 'abacababacababacaba', 'nonres': 'abacabaXQQQabacaba'}
loops2 = {'triv8': 'bacabacYbacabac', 'nonres': 'bacabacYWWWbacabac', 'nonres2': 'bacabacYWWWWWbacabac'}
for n1, L1 in loops1.items():
    for n2, L2 in loops2.items():
        V = D + [L1, L2]
        try: H, rep = analyse(V, trials=3000, seed=2)
        except AssertionError: print(n1, n2, 'not substring-free'); continue
        got = 0
        for r in rep:
            if all(c[2] <= 2 for c in r['key']):
                got = 1; print(n1, n2, '|H|', len(H), r['key'], 'lem', r['lem'], 'LV', r['LV'], 'bad', r['bad'])
        if not got: print(n1, n2, 'no m<=2 open run;', len(rep), 'open shapes with m>=3:', [r['key'] for r in rep][:3])
