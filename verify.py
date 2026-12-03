"""Verifier for hand-designed greedy-SCS lower-bound instances.

Not a search: given an instance S (strings), a claimed short superstring, and a
preference order for greedy's tie-breaking, it runs the greedy algorithm
(always merging a pair with the current maximum overlap, ties broken by the
preference), and reports |greedy| / |superstring|.  Overlaps are computed
directly on the current merged strings, so no structural lemma is assumed.
"""
from __future__ import annotations
import random


def ov(a: str, b: str) -> int:
    m = min(len(a), len(b)) - 1
    for l in range(m, 0, -1):
        if a.endswith(b[:l]):
            return l
    return 0


def greedy(strings, pref=None, seed=None):
    """pref(a_last_orig, b_first_orig) -> number, larger = preferred among ties.
    Returns final string and list of merge overlaps."""
    rng = random.Random(seed)
    cur = {i: s for i, s in enumerate(strings)}
    first = {i: s for i, s in enumerate(strings)}   # first original string
    last = {i: s for i, s in enumerate(strings)}
    O = {(i, j): ov(cur[i], cur[j]) for i in cur for j in cur if i != j}
    nxt = len(strings)
    merges = []
    while len(cur) > 1:
        best = max(O.values())
        cands = [p for p, v in O.items() if v == best]
        if pref is not None:
            top = max(pref(last[i], first[j]) for i, j in cands)
            cands = [(i, j) for i, j in cands if pref(last[i], first[j]) == top]
        i, j = rng.choice(cands) if seed is not None else min(cands)
        c = cur[i] + cur[j][best:]
        merges.append(best)
        f, l = first[i], last[j]
        for x in (i, j):
            del cur[x], first[x], last[x]
        O = {p: v for p, v in O.items() if i not in p and j not in p}
        for x in cur:
            O[(x, nxt)] = ov(cur[x], c)
            O[(nxt, x)] = ov(c, cur[x])
        cur[nxt], first[nxt], last[nxt] = c, f, l
        nxt += 1
    return next(iter(cur.values())), merges


def check_superstring(S, h):
    missing = [s for s in S if s not in h]
    assert not missing, f"superstring misses {missing[:5]}"


def cyc_kmers(word: str, k: int):
    """length-k substrings of word^infinity (one full period)."""
    w = word * (k // len(word) + 2)
    return [w[i:i + k] for i in range(len(word))]


def trail_pref(walks, k):
    """Preference that makes greedy follow the given closed walks at overlap k-1:
    pair (e, f) is preferred iff f follows e on one of the walks."""
    succ = set()
    for w in walks:
        ks = [w[i:i + k] for i in range(len(w) - k + 1)]
        succ.update(zip(ks, ks[1:]))
    return lambda a, b: 1 if (a, b) in succ else 0


def report(name, S, h, walks, k, trials=20):
    assert len(set(S)) == len(S), "duplicate strings"
    assert all(len(s) == k for s in S)
    check_superstring(S, h)
    pref = trail_pref(walks, k)
    lens = []
    for t in range(trials):
        g, _ = greedy(S, pref, seed=t)
        check_superstring(S, g)
        lens.append(len(g))
    print(f"{name}: n={len(S)} |h|={len(h)} greedy in [{min(lens)},{max(lens)}] "
          f"ratio(max)={max(lens)/len(h):.4f}")
    return max(lens), len(h)
