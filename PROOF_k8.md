# Theorem: ρ₈ ≥ 37/18

**Theorem.** For every t ≥ 1 there is a set S of 18t distinct strings of length 8 such that

- OPT(S) = 18t + 7, and
- the greedy algorithm may output a common superstring of length 37t + 1.

Hence ρ₈ ≥ lim_{t→∞} (37t+1)/(18t+7) = 37/18 ≈ 2.056. The ratio is exactly 2 at t = 13 and above 2 for
every t ≥ 14. For example, at t = 14 the instance has 252 strings and the ratio is 519/259 ≈ 2.004.

The instance is Shibata's (arXiv:2609.01365v1, §3) with s = 4. That paper requires s ≥ 5; the proof
below handles s = 4 directly.

Here "may output" means that some execution of the greedy algorithm produces this output: at each step
it merges an ordered pair of distinct current strings whose overlap is maximum, with ties broken
arbitrarily. This is the definition of ρ_k used in arXiv:2608.20018 and 2609.01365.

## 0. Conventions

- ov(s, t) is the longest string q with s = pq and t = qr for **nonempty** p and r. It is a proper
  overlap, so |ov(s, t)| < min(|s|, |t|). We write ov for its length too.
- s ⊙ t = p·t is the overlap merge, so |s ⊙ t| = |s| + |t| − ov(s, t).
- A set of strings is *substring-free* if no element is a substring of another element.

## 1. The instance

The alphabet is {a, x, y, b₁, …, b_t}. In block i, write b = b_i and define

```
U = x a x b x a x y      (length 8)
V = x a x b              (length 4)
W = x a x y x b          (length 6)
```

Block i consists of the length-8 windows of the periodic words U^∞, V^∞ and W^∞, one window starting
at each position of one period: 8 + 4 + 6 = 18 strings. Windows are numbered by their start position:

| name | string | b's at | name | string | b's at |
|---|---|---|---|---|---|
| U1 | x a x b x a x y | 4 | V1 | x a x b x a x b | 4, 8 |
| U2 | a x b x a x y x | 3 | V2 | a x b x a x b x | 3, 7 |
| U3 | x b x a x y x a | 2 | V3 | x b x a x b x a | 2, 6 |
| U4 | b x a x y x a x | 1 | V4 | b x a x b x a x | 1, 5 |
| U5 | x a x y x a x b | 8 | W1 | x a x y x b x a | 6 |
| U6 | a x y x a x b x | 7 | W2 | a x y x b x a x | 5 |
| U7 | x y x a x b x a | 6 | W3 | x y x b x a x y | 4 |
| U8 | y x a x b x a x | 5 | W4 | y x b x a x y x | 3 |
|  |  |  | W5 | x b x a x y x b | 2, 8 |
|  |  |  | W6 | b x a x y x b x | 1, 7 |

S is the union of the t blocks, so |S| = 18t.

**The 18t strings are distinct.**

- *Different blocks.* Every string in block i contains b_i and no other b_j, so strings from different
  blocks differ.
- *Within a block:*
  - The U-strings contain exactly one y. The V-strings contain no y. W1, W2, W5 and W6 contain exactly
    one y. W3 and W4 contain two y's.
  - Within each of the U, V and W groups, the positions of b differ.
  - Comparing W-strings with U-strings: W5 and W6 have two b's while every U-string has one. W3 and W4
    have two y's. W1 (b at 6) differs from U7 (b at 6) in position 2. W2 (b at 5) differs from U8
    (b at 5) in position 1.

Since the strings are distinct and all have length 8, the set S is substring-free.

## 2. The optimum: OPT(S) = 18t + 7

**Lower bound.** A string of length L has at most L − 7 substrings of length 8. Every one of the 18t
distinct strings of S must occur in a common superstring, so OPT ≥ 18t + 7.

**Upper bound.** Let γ = x a x y x a x; note that γ does not depend on i. For block i (b = b_i) let

```
B_i = b x a x  b x a x  y x  b x a x y x  a x      (18 letters)
```

and let H = γ · B₁ · B₂ ⋯ B_t, which has length 18t + 7.

Read H one letter at a time. Every new letter, together with the 7 letters before it, forms a length-8
window. While H passes through γ·B_i, these windows are, in order:

- U5 U6 U7 U8 (the 7-letter suffix is now x a x b x a x);
- V1 V2 V3 V4 (back to x a x b x a x);
- U1 U2 (suffix x b x a x y x);
- W5 W6 W1 W2 W3 W4 (back to x b x a x y x);
- U3 U4 (suffix back to γ).

Each letter can be checked directly against the table above. Block i therefore ends with suffix γ, so
block i+1 starts in the same state. So H contains all 18t strings, and OPT ≤ 18t + 7.

## 3. The tool: overlaps of merged strings

Every string produced by a greedy merge has the form ⟨t₁, …, t_m⟩ = t₁ ⊙ ⋯ ⊙ t_m with original
strings t_j. Call t₁ its **first** string and t_m its **last** string.

**Lemma A.** For strings A, B, C: if ov(A ⊙ B, C) < |B| then ov(A ⊙ B, C) = ov(B, C). Symmetrically,
if ov(C, A ⊙ B) < |A| then ov(C, A ⊙ B) = ov(C, A).

*Proof.* B is a suffix of A ⊙ B. A suffix of A ⊙ B shorter than |B| is therefore a suffix of B. So the
candidate overlaps of (A ⊙ B, C) shorter than |B| are exactly the overlaps of (B, C). The second claim
is symmetric, since A is a prefix of A ⊙ B. ∎

**Lemma B.** Run greedy steps starting from a substring-free set. Each step merges two distinct current
strings X and Y with ov(X, Y) maximum. Then at every time:

- (i) the current set is substring-free;
- (ii) for distinct current strings P and Q, ov(P, Q) = ov(last(P), first(Q)).

*Proof.* The proof is by induction on the number of steps; both claims hold at the start. Suppose the
step merges X and Y into Z = X ⊙ Y with m = ov(X, Y), and let A be any other current string.

Claim (i):
- Z is not a substring of A, because its prefix X is not.
- Suppose A were a substring of Z = X₀ C Y₀ with |C| = m. A is not inside X or inside Y, so the
  occurrence starts in X₀ and ends in Y₀. Then a prefix of A of length > m is a suffix of X, which
  gives ov(X, A) > m. This contradicts the maximality of m.

Claim (ii):
- First, ov(Z, A) < |Y|. Otherwise Y would be a suffix of the overlap, hence a substring of A,
  contradicting (i).
- By Lemma A, ov(Z, A) = ov(Y, A). By induction this equals ov(last(Y), first(A)), and last(Z) = last(Y).
- Symmetrically, ov(A, Z) = ov(A, X) = ov(last(A), first(X)), and first(Z) = first(X).
- Pairs not involving Z are unchanged. ∎

**Consequence.** Every original string lies in exactly one current string. So for distinct current
strings P and Q, the strings last(P) and first(Q) are *distinct* original strings. All overlaps the
algorithm can see are therefore overlaps between two distinct length-8 strings of S, and they can be
read off directly.

## 4. A greedy execution

### Stage 1: overlap 7

Consecutive windows of a periodic word overlap by 7. For each block, merge in this order:

```
Û = ⟨U4, U5, U6, U7, U8, U1, U2, U3⟩ = b x a x y x a x b x a x y x a     (15 letters)
V̂ = ⟨V2, V3, V4, V1⟩                 = a x b x a x b x a x b             (11 letters)
Ŵ = ⟨W6, W1, W2, W3, W4, W5⟩         = b x a x y x b x a x y x b         (13 letters)
```

Each merge joins the partial string ending in some window w with the separate string w⁺ (the next
window). By Lemma B(ii) its overlap is ov(w, w⁺) = 7. By the Consequence, every overlap between
distinct current strings is an overlap of two distinct length-8 strings, so it is at most 7. Every
merge in this stage therefore uses a maximum overlap. The closing pairs (U3,U4), (V1,V2) and (W5,W6)
are never merged.

This stage makes 7 + 3 + 5 = 15 merges of overlap 7 per block.

### Overlaps after Stage 1

The current strings are Û_i, V̂_i and Ŵ_i for each block i:

| string | first | last |
|---|---|---|
| Û | U4 | U3 |
| V̂ | V2 | V1 |
| Ŵ | W6 | W5 |

Take distinct current strings P and Q. ov(last(P), first(Q)) = 7 would require the 7-letter suffix of
last(P) to equal the 7-letter prefix of first(Q). These suffixes and prefixes are:

| | 7-letter suffix of last(·) | 7-letter prefix of first(·) |
|---|---|---|
| Û_i | U'_i = b_i x a x y x a | U'_i |
| V̂_i | V'_i = a x b_i x a x b_i | V'_i |
| Ŵ_i | W'_i = b_i x a x y x b_i | W'_i |

The suffix of last(P) equals the prefix of first(Q) only when P = Q. So for P ≠ Q the overlap is at
most 6, and it equals the overlap of the two 7-letter strings. Checking all suffix/prefix pairs of
length 1 to 6 gives:

| ov(P, Q) | Q = Û_j | Q = V̂_j | Q = Ŵ_j |
|---|---|---|---|
| **P = Û_i** | 0 | **1** (every j) | 0 |
| **P = V̂_i** | **1** if j = i, else 0 | 0 (j ≠ i) | **1** if j = i, else 0 |
| **P = Ŵ_i** | **1** if j = i, else 0 | 0 | 0 (j ≠ i) |

The checks behind each entry:

- **Row Û_i** (suffixes a, xa, yxa, xyxa, axyxa, xaxyxa of U'_i):
  - None contains a b, so nothing matches a prefix of U'_j or W'_j; those prefixes start with b_j.
  - Against V'_j: "a" matches. The longer suffixes fail at the first or third letter (y or x versus b_j).
- **Row V̂_i** (suffixes b_i, xb_i, axb_i, xaxb_i, b_ixaxb_i, xb_ixaxb_i of V'_i):
  - Against U'_j and W'_j: length 1 matches if and only if j = i. Lengths 2–6 fail, because xb ≠ bx,
    axb ≠ bxa, xaxb ≠ bxax, bxaxb ≠ bxaxy and xbxaxb ≠ bxaxyx.
  - Against V'_j with j ≠ i: the only candidate is axb_i versus axb_j, which fails.
- **Row Ŵ_i** (suffixes b_i, xb_i, yxb_i, xyxb_i, axyxb_i, xaxyxb_i of W'_i):
  - Against U'_i: length 1 matches. Lengths 2–6 fail, because xb ≠ bx, yxb ≠ bxa, xyxb ≠ bxax,
    axyxb ≠ bxaxy and xaxyxb ≠ bxaxyx.
  - Against V'_j: only axyxb_i starts with a, and it differs from axb_jxa.
  - Against W'_j with j ≠ i: those prefixes start with b_j, which does not occur in W'_i.

So after Stage 1 the maximum overlap is 1.

### Stage 2: overlap 1

**Step 2a.** For i = 1, …, t, merge V̂_i into Û_i, giving M_i = ⟨V̂_i, Û_i⟩ (first V2_i, last U3_i).
Before each merge, Lemma B(ii) says every current overlap is one of the table entries for the current
first/last strings, so it is at most 1. The pair (V̂_i, Û_i) has overlap ov(V1_i, U4_i) = 1, so it is
a maximum.

**Step 2b.** For i = 1, …, t−1, merge the current string ⟨M₁, …, M_i⟩ (last U3_i) with M_{i+1}
(first V2_{i+1}). The overlap is ov(U'_i, V'_{i+1}) = 1, and again all current overlaps are at most 1.

The result is M = ⟨M₁, …, M_t⟩, with first(M) = V2₁ and last(M) = U3_t.

### Stage 3: overlap 0

The current strings are M, Ŵ₁, …, Ŵ_t. Their overlaps are:

- ov(M, Ŵ_j) = ov(U'_t, W'_j) = 0;
- ov(Ŵ_j, M) = ov(W'_j, V'₁) = 0;
- ov(Ŵ_i, Ŵ_j) = 0 for i ≠ j.

Later merges keep the same set of possible ends: a last string is U3_t or some W5_j, and a first string
is V2₁ or some W6_j. The only end pairs with positive overlap are (U3_t, V2₁) and (W5_j, W6_j). In each
of these, both strings lie in the same current string. So every overlap between distinct current
strings stays 0, and greedy concatenates the t+1 strings, for example as g = M·Ŵ₁⋯Ŵ_t.

## 5. Length of the output

All input strings together have length 18t · 8 = 144t. The merges remove:

- Stage 1: 15t merges of overlap 7, total 105t;
- Stage 2: t merges plus t−1 merges of overlap 1, total 2t − 1;
- Stage 3: nothing.

So |g| = 144t − 105t − (2t − 1) = 37t + 1. Directly: t(|Û| + |V̂| + |Ŵ|) − t − (t−1) = 39t − 2t + 1.

Together with OPT = 18t + 7,

  |g| / OPT = (37t + 1)/(18t + 7) → 37/18.

The ratio exceeds 2 exactly when 37t + 1 > 36t + 14, that is, when t ≥ 14. ∎

## Computational check

`padded.py` builds this instance (s = 4, e = 0) and runs greedy with overlaps computed directly,
breaking ties toward the execution above. It also confirms H and g are superstrings. For
t = 4, 8, 13, 14 and 20 the output length is exactly 37t + 1, and the Euler-tour superstring has length
18t + 7. At t = 13 the ratio is 482/241 = 2; at t = 14 it is 519/259 ≈ 2.004.

---

# Addendum: a smaller instance (t = 9, 164 strings)

**Modification.** Let γ = x a x y x a x, the common vertex. Take two new letters Z and W and add the
two strings

  σ = Z x a x y x a x = Z·γ,  τ = x a x y x a x W = γ·W.

Now n = 18t + 2.

**Claim.** OPT = 18t + 9 = n + 7, and greedy may output a string of length 37t + 10. The ratio is
(37t + 10)/(18t + 9). It equals 2 at t = 8 and exceeds 2 for every t ≥ 9. At t = 9 the instance has
**164 strings, OPT = 171 and greedy = 343**, a ratio of about 2.0058.

## Proof changes

1. **Distinctness and substring-freeness.** σ and τ contain the new letters Z and W, so they differ
   from every other string. All strings still have length 8, so the set is still substring-free.

2. **OPT.** The lower bound n + 7 holds as before. For the upper bound, take Z·H·W, where
   H = γB₁⋯B_t is the string from §2. It has length 18t + 9. It contains σ as its first 8 letters
   and τ as its last 8 letters, since H begins and ends with γ.

3. **Greedy, Stage 1.** In addition to the block merges, merge σ with τ. Their overlap is 7: the
   7-letter suffix of σ is γ, which is the 7-letter prefix of τ. All overlaps between distinct
   strings are still at most 7 (Consequence of Lemma B), so this merge is valid. It produces
   R = Z·γ·W, with 9 letters.

4. **R never overlaps anything.**
   - By Lemma B(ii), ov(R, Q) = ov(τ, first(Q)). A nonempty overlap would be a suffix of τ, so it
     would end in W. No other string contains W.
   - Likewise ov(P, R) = ov(last(P), σ). The overlap would begin with Z, which occurs nowhere else.
   So Stages 2 and 3 proceed exactly as before, and R is concatenated with overlap 0.

5. **Length.** |g| = (37t + 1) + 9 = 37t + 10.

## Why it helps

Count the *surplus* |g| − 2·OPT + 14, which must exceed 14 for the ratio to exceed 2:

- each block contributes 1;
- the original run adds 1;
- the pair (σ, τ) contributes 9 − 2·2 = 5. It adds 9 to |g| and only 2 to OPT, because OPT's
  Euler circuit becomes an Euler path from Z to W at no extra cost.

The total is t + 6 > 14, so t ≥ 9 is needed.

## What did not help

These are hand heuristics, not proofs:

- **Shared short cycles through γ**, namely (xaxy)^∞ and (xaxyxa)^∞. Every possible base vertex
  overlaps the U-border bxaxyxa, or the V/W prefixes, by as much as the cycle gains. By hand estimate they are neutral at best.
- **Period-6 gadgets inside a block.** For example (xyxaxb)^∞ at vertex xyxaxbx. Their bases are
  bordered by letters whose ends stay free, so they also look neutral.
- **Other base vertices for U, V, W: not settled.** An earlier version claimed Shibata's choice is the
  unique minimiser. The diagnostic behind it sampled random tie-breaks and was unreliable, so a
  smaller instance from other bases is not excluded.
- **A second tail pair.** It would create a second source and sink. OPT would then need an extra
  break of 7, which costs more than the pair gains.

Verification: `k8_small.py` gives greedy = 37t + 10 and superstring = 18t + 9 for t = 8, 9, 10, with
all containments checked.
