"""Smaller k=8 instance: Shibata s=4 blocks plus the tail pair z1.gamma, gamma.z2 at the hub gamma=xaxyxax.
Greedy 37t+10, OPT 18t+9  ->  ratio > 2 iff t >= 9 (164 strings)."""
from padded import inst
from verify import greedy, trail_pref, ov
from shibata_v1 import euler_superstring

def build(t):
    S, walks, k = inst(4, 0, t)
    g = "xaxyxax"
    sig, tau = "Z" + g, g + "W"          # Z, W: new letters
    return S + [sig, tau], walks, sig, tau

def run(t):
    S, walks, sig, tau = build(t)
    k = 8
    base = trail_pref(walks, k)
    km = lambda w: (w[:k], w[-k:])
    U, V = walks[0::3], walks[1::3]
    extra = {(km(V[i])[1], km(U[i])[0]) for i in range(t)}
    extra |= {(km(U[i])[1], km(V[i + 1])[0]) for i in range(t - 1)}
    extra |= {(sig, tau)}
    pref = lambda a, b: 2 * base(a, b) + (1 if (a, b) in extra else 0)
    out, merges = greedy(S, pref)
    H = "Z" + "xaxyxax" + "".join("bxaxbxaxyxbxaxyxax".replace("b", c) for c in
                                   [w[0] for w in walks[0::3]]) + "W"
    assert all(s in out for s in S) and all(s in H for s in S) and len(set(S)) == len(S)
    return len(S), len(out), len(H)

if __name__ == "__main__":
    for t in (8, 9, 10):
        n, g, h = run(t)
        print(f"t={t}: n={n} greedy={g} (37t+10={37*t+10}) superstring={h} (n+7={n+7}) ratio={g/h:.4f}")
