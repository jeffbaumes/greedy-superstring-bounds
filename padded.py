"""Shibata v1 construction with the private letter b replaced by b+Y (Y a fixed common word).
k = 2s + e (e = |Y|). Predicted: greedy/OPT -> 2 + (s-3)/(4s+3e+2)."""
from verify import cyc_kmers, greedy, trail_pref
from constructions import FRESH, walk
from shibata_v1 import X, euler_superstring

def inst(s, e, t):
    k = 2 * s + e
    Y = "z" * e
    S, walks = [], []
    for i in range(t):
        b = FRESH[i] + Y
        U = "xa" + X(s - 3) + b + "xa" + X(s - 3) + "y"
        V = "xa" + X(s - 3) + b
        W = "xa" + X(s - 1) + b
        for w, st in ((U, 3), (V, 1), (W, 5)):
            S += cyc_kmers(w, k)
            walks.append(walk(w, k, st))
    assert len(set(S)) == len(S)
    return S, walks, k

def run(s, e, t):
    S, walks, k = inst(s, e, t)
    base = trail_pref(walks, k)
    km = lambda w: (w[:k], w[-k:])
    U, V = walks[0::3], walks[1::3]
    extra = {(km(V[i])[1], km(U[i])[0]) for i in range(t)}
    extra |= {(km(U[i])[1], km(V[i + 1])[0]) for i in range(t - 1)}
    pref = lambda a, b: 2 * base(a, b) + (1 if (a, b) in extra else 0)
    g, merges = greedy(S, pref)
    h = euler_superstring(S, k)
    assert all(x in g for x in S) and all(x in h for x in S)
    return k, len(S), len(g), len(h)

if __name__ == "__main__":
    for s, e in ((4, 0), (4, 1), (5, 0), (5, 1), (6, 1), (3, 1), (4, 2)):
        for t in (4, 8):
            k, n, g, h = run(s, e, t)
            nb = 4 * s + 3 * e + 2
            print(f"s={s} e={e} k={k} t={t}: n={n} greedy={g} OPT<= {h}  per-block greedy={(g-1)/t:.2f}"
                  f" predicted {2*nb + s - 3}  limit {2*nb+s-3}/{nb}={(2*nb+s-3)/nb:.4f}")
