"""Re-check of Shibata (arXiv:2609.01365v1) fixed-length construction: rho_k >= (9k+2)/(4k+4), even k>=10."""
from verify import cyc_kmers, report
from constructions import FRESH, walk

def X(n):  # (yx)^{n/2} or x(yx)^{(n-1)/2}
    return "yx" * (n // 2) if n % 2 == 0 else "x" + "yx" * ((n - 1) // 2)

def inst(k, t):
    s = k // 2
    S, walks = [], []
    for i in range(t):
        b = FRESH[i]
        U = "xa" + X(s - 3) + b + "xa" + X(s - 3) + "y"
        V = "xa" + X(s - 3) + b
        W = "xa" + X(s - 1) + b
        assert (len(U), len(V), len(W)) == (k, s, s + 2)
        for w, st in ((U, 3), (V, 1), (W, 5)):   # CSubstr start (1-indexed 4,2,6)
            S += cyc_kmers(w, k)
            walks.append(walk(w, k, st))
    # OPT: Eulerian circuit length n + k - 1 (verified by Hierholzer below)
    return S, walks

def euler_superstring(S, k):
    from collections import defaultdict
    out = defaultdict(list)
    for e in S:
        out[e[:-1]].append(e)
    start = S[0][:-1]
    stack, path = [start], []
    ptr = {v: list(es) for v, es in out.items()}
    estack = []
    cur = start
    # Hierholzer on edges
    stack = [(start, None)]
    res = []
    while stack:
        v, e = stack[-1]
        if ptr.get(v):
            f = ptr[v].pop()
            stack.append((f[1:], f))
        else:
            stack.pop()
            if e is not None:
                res.append(e)
    res.reverse()
    assert len(res) == len(S), "not Eulerian/connected"
    return res[0][:-1] + "".join(e[-1] for e in res)

if __name__ == "__main__":
    for k in (10, 12, 14):
        S, walks = inst(k, 6)
        h = euler_superstring(S, k)
        s = k // 2
        report(f"Shibata v1 k={k} t=6 (limit (9k+2)/(4k+4)={(9*k+2)/(4*k+4):.4f})", S, h, walks, k, trials=10)

def planned(k, t):
    """Preference = level-(k-1) walks + Shibata's later merges (Vhat_i->Uhat_i, then M_i->M_{i+1})."""
    from verify import greedy, trail_pref
    S, walks = inst(k, t)
    base = trail_pref(walks, k)
    km = lambda w: (w[:k], w[-k:])                 # first, last k-mer of a walk string
    U = [walks[3 * i] for i in range(t)]
    V = [walks[3 * i + 1] for i in range(t)]
    extra = {(km(V[i])[1], km(U[i])[0]) for i in range(t)}
    extra |= {(km(U[i])[1], km(V[i + 1])[0]) for i in range(t - 1)}
    pref = lambda a, b: 2 * base(a, b) + (1 if (a, b) in extra else 0)
    g, merges = greedy(S, pref)
    return S, g, merges

if __name__ == "__main__":
    for k in (10, 12):
        t = 6
        S, g, merges = planned(k, t)
        h = euler_superstring(S, k)
        s = k // 2
        from collections import Counter
        print(k, "planned greedy len", len(g), "claimed", t * (9 * s + 1) + 1, "OPT", len(h),
              "low-level merges", sorted(Counter(m for m in merges if m < k - 1).items()))
