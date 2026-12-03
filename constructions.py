"""Lower-bound constructions for rho_k (greedy on strings of length k).

Framework (dense instances): strings = edges of a connected Eulerian subgraph of
the de Bruijn graph of order d = k-1, so OPT = n + d.  Greedy may first merge
along a decomposition into closed walks with pairwise distinct base vertices;
afterwards it behaves like greedy on the set V of base vertices, so
|greedy| = n + G(V) with G(V) <= d|V|.
"""
from verify import cyc_kmers, report

FRESH = [chr(c) for c in range(0x100, 0x2000)]   # block letters


def walk(word, k, start=0):
    """closed walk string of the cycle (word)^inf starting at rotation `start`:
    length |word| + k - 1, its k-mers are exactly the cycle's edges."""
    w = word[start:] + word[:start]
    return (w * (k // len(w) + 2))[:len(w) + k - 1]


def family_A(k, r):
    """Connector x.c of length d+1 through the common vertex c, plus d-1 hosted
    d-cycles x.(c with c_j deleted).  Ratio -> (2d^2+1)/(d^2+1)."""
    d = k - 1
    c = ("ab" * d)[:d]                       # no two adjacent letters equal
    S, walks, h = [], [], c
    for i in range(r):
        x = FRESH[i]
        cycles = [x + c] + [x + c[:j] + c[j + 1:] for j in range(d - 1)]
        for w in cycles:
            S += cyc_kmers(w, k)
            walks.append(walk(w, k))           # based at the x-first vertex
        # Euler tour of the block from c: go round the connector, detouring
        # into each hosted cycle when we reach its attachment vertex.
        tour = c
        conn = (x + c) * 3
        pos = len(c)        # tour currently ends at vertex c; next letter x
        for step in range(d + 1):
            tour += conn[(step) % (d + 1)]
            v = tour[-d:]
            for w in cycles[1:]:
                rots = [w[t:] + w[:t] for t in range(len(w))]
                if v in rots:
                    t = rots.index(v)
                    tour += (w[t:] + w[:t])  # go once around the hosted cycle
                    cycles = [q for q in cycles if q != w]
                    break
        h += tour[len(c):]
    return S, h, walks


def k4_plus(r):
    """k=4: family_A block (c = aba) plus the 2-cycle (xa) at vertex axa.
    n = 12 per block, greedy 23 per block -> 23/12."""
    k, c = 4, "aba"
    S, walks, h = [], [], c
    for i in range(r):
        x = FRESH[i]
        cyc = {"conn": x + "aba", "h1": x + "aa", "h2": x + "ba", "two": x + "a"}
        for w in cyc.values():
            S += cyc_kmers(w, k)
        walks += [walk(cyc["conn"], k), walk(cyc["h1"], k), walk(cyc["h2"], k),
                  walk(cyc["two"], k)]          # base xax for the 2-cycle
        # tour from aba: x(bax: detour xba cycle: b a x)(a)(axa: detours) b a
        h += "x" .replace("x", x) + "bax".replace("x", x) + "a" \
             + "axa".replace("x", x) + "xa".replace("x", x) + "ba"
    return S, h, walks


def k5_plus(r):
    """k=5: hub abac, connector x.abac, 3-cycle (acx) based at xacx (costs one
    overlap of 1), and 4-cycles [xabc],[xbac],[xacc],[xaac] based at their
    x-first rotations.  n = 24 per block, greedy 47 per block -> 47/24."""
    k, hub = 5, "abac"
    S, walks, h = [], [], hub
    for i in range(r):
        x = FRESH[i]
        X = lambda s: s.replace("x", x)
        cyc = [X("xabac"), X("xac"), X("xabc"), X("xbac"), X("xacc"), X("xaac")]
        for w in cyc:
            S += cyc_kmers(w, k)
        walks += [walk(w, k) for w in cyc]
        # Euler tour from abac: x -> bacx: detour [xbac] (bacx->acxb->cxba->xbac->bacx)
        tour = "x" + "bacx"
        # -> acxa (letter a): detour 3-cycle (acxa->cxac->xacx->acxa): c x a
        #    at cxac detour [xacc]: cxac->xacc->accx->ccxa->cxac : c x a c
        tour += "a" + "c" + "cxac" + "x" + "a"
        # still at acxa: detour [xaac]: acxa->cxaa->xaac->aacx->acxa : a c x a
        tour += "acxa"
        # -> cxab (b): detour [xabc]: cxab->xabc->abcx->bcxa->cxab : c x a b
        tour += "b" + "cxab"
        # -> xaba (a) -> abac (c)
        tour += "a" + "c"
        h += X(tour)
    return S, h, walks


if __name__ == "__main__":
    for k in (3, 4, 5, 6):
        d = k - 1
        S, h, walks = family_A(k, 8)
        report(f"family_A k={k} r=8 (limit {(2*d*d+1)}/{d*d+1}={(2*d*d+1)/(d*d+1):.4f})",
               S, h, walks, k)
    S, h, walks = k4_plus(8)
    report("k4_plus r=8 (limit 23/12=1.9167)", S, h, walks, 4)
    S, h, walks = k5_plus(8)
    report("k5_plus r=8 (limit 47/24=1.9583)", S, h, walks, 5)
