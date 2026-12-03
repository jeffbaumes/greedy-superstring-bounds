# Proofs of the improved lower bounds

| Theorem | statement | previous best |
|---|---|---|
| A | ρ₄ ≥ 23/12 ≈ 1.917 | 7/4 |
| B | ρ₅ ≥ 47/24 ≈ 1.958 | 9/5 |
| C | for s ≥ 4 and e ∈ {0,1}, with k = 2s + e: ρ_k ≥ (9s+6e+1)/(4s+3e+2) | |

Theorem C has two special cases:

- **e = 0 (even k = 2s):** (9k+2)/(4k+4). This is Shibata's v1 bound, which was stated for k ≥ 10;
  here it also covers k = 8.
- **e = 1 (odd k = 2s+1):** (9k+5)/(4k+6). This is new: k=9 gives 43/21, k=11 gives 52/25,
  k=13 gives 61/29.

Together they give **ρ_k > 2 for every k ≥ 8**.

ρ_k is the supremum, over sets of length-k strings and over executions of the greedy algorithm, of
|output| / OPT. An execution always merges an ordered pair of distinct current strings with maximum
overlap, and ties may be broken arbitrarily. All three proofs follow one template (§0). PROOF_k8.md is
the special case s = 4, e = 0 written out in full, plus a smaller instance.

---

## 0. Common tools

**Conventions.**
- ov(s, t) is the longest proper suffix–prefix overlap. It has length < min(|s|, |t|), and we use ov
  for its length too.
- s ⊙ t is the overlap merge.
- For a merged string P = ⟨t₁, …, t_m⟩: first(P) = t₁ and last(P) = t_m.
- d = k − 1.

**Lemma A.**
- If ov(A⊙B, C) < |B|, then ov(A⊙B, C) = ov(B, C).
- If ov(C, A⊙B) < |A|, then ov(C, A⊙B) = ov(C, A).

*Proof.* B is a suffix of A⊙B, so the suffixes of A⊙B shorter than |B| are exactly the suffixes of B.
The second claim is symmetric. ∎

**Lemma B.** Start greedy from a substring-free set. At every time:

- (i) the current strings form a substring-free set;
- (ii) for distinct current strings P and Q, ov(P, Q) = ov(last(P), first(Q)).

*Proof.* By induction. Suppose a step merges X and Y into Z = X⊙Y with maximum overlap m, and let A
be another current string.

(i):
- Z is not a substring of A, because its prefix X is not.
- If A were a substring of Z = X₀CY₀ with |C| = m, the occurrence would start in X₀ and end in Y₀.
  Then ov(X, A) > m, contradicting the maximality of m.

(ii):
- ov(Z, A) < |Y|. Otherwise Y would be a substring of A.
- So ov(Z, A) = ov(Y, A) by Lemma A, and this equals ov(last(Y), first(A)) by induction.
- Symmetrically, ov(A, Z) = ov(A, X).
- Finally, last(Z) = last(Y) and first(Z) = first(X). ∎

Each original string lies in exactly one current string. So in (ii), last(P) and first(Q) are distinct
originals.

**Lemma C (OPT lower bound).** If S consists of n distinct strings of length k, then OPT(S) ≥ n + d.

*Proof.* A string of length L has at most L − d substrings of length k. ∎

**Dense template.** All three instances have the same shape:

- S is the edge set of a union of cycles in the order-d de Bruijn graph. A cycle is given by a
  primitive cyclic word w with |w| ≤ k. Its edges are the |w| length-k windows of w^∞, one starting at
  each position of a period.
- For each cycle, fix a vertex β_w, its *base*: a length-d window of w^∞. The bases are pairwise
  distinct.
- The *closed walk string* ŵ is the window of w^∞ of length |w| + d that starts at β_w. Its length-k
  windows are exactly the |w| edges of the cycle, and consecutive windows overlap by d.

**Lemma D (template run).**

1. *Stage 1.* Greedy may first build every closed walk string ŵ, merging the edges of each cycle in
   walk order. Each of these merges has overlap d, which is maximum by Lemma B and distinctness.
2. After Stage 1, consider later current strings P and Q (distinct), each a merge of closed walk
   strings. Let β_P be the base of the walk containing last(P), and β_Q the base of the walk
   containing first(Q). Then ov(P, Q) = ov(β_P, β_Q).

*Proof of 2.*
- By Lemma B, ov(P, Q) = ov(e, f), where e = last(P) is an edge whose last d letters are β_P, and
  f = first(Q) is an edge whose first d letters are β_Q.
- If ov(e, f) = d, then β_P = β_Q, so P and Q contain the same walk. That would make them the same
  string, which is impossible.
- So ov(e, f) ≤ d − 1. A suffix of e of length ≤ d − 1 is a suffix of β_P, and a prefix of f of that
  length is a prefix of β_Q. Hence ov(e, f) = ov(β_P, β_Q).
- (The bases also have length d, so ov(β_P, β_Q) ≤ d − 1.) ∎

So after Stage 1, greedy on the closed walk strings behaves exactly like greedy on the set of base
vertices. Every remaining overlap can be read from a table of overlaps between bases.

**Length bookkeeping.** If the run performs merges with total overlap Σ, the output has length
Σ_{s∈S} |s| − Σ. Equivalently, it has length

  Σ over walks (|w| + d) − (total overlap after Stage 1).

---

## 1. Theorem A: ρ₄ ≥ 23/12

Here k = 4 and d = 3. The alphabet is {a, b, x₁, …, x_r}.

**Instance.** Block i (write x = x_i) has four cycles:

| cycle word w | edges (4-windows of w^∞) | base β_w | closed walk ŵ |
|---|---|---|---|
| xaba | xaba, abax, baxa, axab | xab | xabaxab (7) |
| xaa | xaax, aaxa, axaa | xaa | xaaxaa (6) |
| xba | xbax, baxb, axba | xba | xbaxba (6) |
| xa | xaxa, axax | xax | xaxax (5) |

So n = 12r.

**Distinctness.**
- Every edge of block i contains x_i, and no other x_j.
- The 12 edges listed for one block are visibly pairwise distinct.
- Each cycle word contains x once, so it is primitive.

**OPT = 12r + 3.**
- The lower bound is Lemma C.
- For the upper bound, let H = aba · B₁ ⋯ B_r with B_i = x b a x a a x a x a b a (x = x_i), of length
  12r + 3.
- Read H from the hub vertex aba. Each new letter, together with the 3 letters before it, gives in
  order:
  - abax, baxb, axba, xbax (the cycle xba);
  - baxa;
  - axaa, xaax, aaxa (the cycle xaa);
  - axax, xaxa (the cycle xa);
  - axab, xaba.
- Block i ends again at aba, so H contains all 12r strings.

**Greedy.**

*Stage 1.* Per block, 3 + 2 + 2 + 1 = 8 merges of overlap 3.

*Base overlaps.* The bases are xab, xaa, xba and xax, with x = x_i in block i.
- Every base starts with its block letter x_i, and x_i occurs nowhere else in a base except as the
  last letter of xax.
- A positive overlap ov(β, β') needs a proper suffix of β that starts with x_j. The only such suffix
  is the final "x_i" of x_i a x_i.
- So the only positive base overlaps are xax_i → xab_i, xaa_i, xba_i, each of length 1.

*Stage 2.* For each i, merge the closed walk of xa (base xax) into the closed walk of xaba (base
xab), with overlap 1. This is a maximum by Lemma D2 and the base-overlap list.

*Stage 3.* After Stage 2, the only overlaps that were ever positive start at the end of the xa-walk.
That end is now internal, so all overlaps are 0. Greedy concatenates the remaining strings.

**Length.** |g| = r(7 + 6 + 6 + 5) − r·1 = 23r. So |g|/OPT = 23r/(12r+3) → 23/12. The ratio
already exceeds the old bound 7/4 at r = 3, where it is 69/39. ∎

---

## 2. Theorem B: ρ₅ ≥ 47/24

Here k = 5 and d = 4. The alphabet is {a, b, c, x₁, …, x_r}.

**Instance.** Block i (x = x_i) has six cycles:

| cycle word | edges | base | ŵ |
|---|---|---|---|
| xabac | xabac, abacx, bacxa, acxab, cxaba | xaba | xabacxaba (9) |
| acx | acxac, cxacx, xacxa | xacx | xacxacx (7) |
| xabc | xabcx, abcxa, bcxab, cxabc | xabc | xabcxabc (8) |
| xbac | xbacx, bacxb, acxba, cxbac | xbac | xbacxbac (8) |
| xacc | xaccx, accxa, ccxac, cxacc | xacc | xaccxacc (8) |
| xaac | xaacx, aacxa, acxaa, cxaac | xaac | xaacxaac (8) |

So n = 24r.

**Distinctness.**
- Every edge contains x_i.
- The 24 edges in a block are pairwise distinct. For example, the ones starting with acx are acxab,
  acxac, acxba and acxaa, and those starting with cx are cxaba, cxacx, cxabc, cxbac, cxacc and cxaac.
- Each cycle word contains x exactly once, so it is primitive.

**OPT = 24r + 4.**
- Let H = abac · B₁ ⋯ B_r with B_i = x b a c x a c c x a c x a a c x a b c x a b a c (x = x_i).
- Reading from the hub vertex abac, the new 5-windows are, in order:
  - abacx;
  - bacxb, acxba, cxbac, xbacx (the cycle xbac);
  - bacxa, acxac;
  - cxacc, xaccx, accxa, ccxac (the cycle xacc);
  - cxacx, xacxa;
  - acxaa, cxaac, xaacx, aacxa (the cycle xaac);
  - acxab;
  - cxabc, xabcx, abcxa, bcxab (the cycle xabc);
  - cxaba, xabac.
- These are all 24 edges, and each block ends again at abac.

**Greedy.**

*Stage 1.* Per block, 4 + 2 + 4·3 = 18 merges of overlap 4.

*Base overlaps.* The bases are xaba, xacx, xabc, xbac, xacc and xaac, all starting with x_i.
- The only occurrence of x_i in a base other than at its first position is the last letter of xacx.
- So the only positive base overlaps are xacx_i → (another base of block i), of length 1.
  (The suffixes cx and acx of xacx do not start with x.)

*Stage 2.* For each i, merge the acx-walk into the xabac-walk, with overlap 1.

*Stage 3.* All overlaps are now 0, and greedy concatenates.

**Length.** |g| = r(9 + 7 + 4·8) − r = 47r. So |g|/OPT = 47r/(24r+4) → 47/24. The ratio exceeds the
old bound 9/5 from r = 2 on, where it is 94/52. ∎

---

## 3. Theorem C: k = 2s + e, s ≥ 4, e ∈ {0, 1}

**Notation.**
- X_n is the alternating word of length n over {x, y} that ends in x: X_n = (yx)^{n/2} for n even,
  and x(yx)^{(n−1)/2} for n odd. Note that X_{n+2} = X_n·yx, and the suffix of length m of X_n is X_m.
- P = x a X_{s−3}, which has length s − 1 and contains a only at position 2.
- Y = z^e, where z is a common letter.
- The alphabet is {x, y, a, z, b₁, …, b_t}, and d = k − 1 = 2s − 1 + e.

**Instance.** Block i has three cycles (write b = b_i):

  U = P b Y P y,  V = P b Y,  W = P y x b Y = x a X_{s−1} b Y,

with lengths k, s + e and s + 2 + e. The edges are their length-k windows, giving
n_b = 4s + 3e + 2 per block and n = t·n_b.

**Bases** (verified for s = 4…9, both e):

| cycle | base |
|---|---|
| U | U' = X_{s−4} b Y x a X_{s−1} a |
| V | V' = a X_{s−3} b Y x a X_{s−3} b |
| W | W' = X_{s−4} b Y x a X_{s−1} b |

Each of these is a length-d window of its periodic word, and they are pairwise distinct:
- U' and W' differ in the last letter.
- V' starts with a, while U' and W' start with X_{s−4} or with b.

### 3.1 Distinctness of the n strings

**Different blocks.** Every edge contains b_i (each cycle word contains b once and has length ≤ k).
No b_j with j ≠ i occurs, so edges from different blocks differ.

**Same cycle.** U, V and W contain b once, so they are primitive. Hence windows of length ≥ |w|
starting at different phases are different.

**Different cycles of one block.** Count the b's in a window of length k.
- A U-window has exactly one b.
- A V-window has b at positions p and p + s + e. It contains two b's iff p ≤ s.
- A W-window has b at positions p and p + s + 2 + e. It contains two b's iff p ≤ s − 2.

*Two-b windows.* The two b's are at distance s + e in V-windows and s + 2 + e in W-windows, so these
windows are distinct.

*One-b windows.* Write the window as L b R. Reading away from b in each periodic word:

| cycle | L is a suffix of | R is a prefix of | lengths |
|---|---|---|---|
| U | Y P y P | Y P y P | any |
| V | Y P | Y P | |L|, |R| ≤ s − 1 + e |
| W | Y P y x | Y P y x | |L| ≥ s − 2 |

Since |L| + |R| = d, a one-b V-window exists only when e = 1. It is then Y P b Y P, with |L| = s.

- **U versus V.** The U-window with |L| = s has L = y P, which differs from z P.
- **V versus W** (e = 1). A W-window with |L| = s has L equal to the length-s suffix of z P y x,
  which is a X_{s−3} y x. It starts with a, while z P starts with z.
- **U versus W.** Look at the letter at distance s − 3 from the right end of L. This position exists
  because |L| ≥ s − 2.
  - In a U-window, L ends with P, and P has a at exactly that distance.
  - In a W-window, L ends with P y x. The letter at that distance is X_{s−3}[2] if s ≥ 5, or y if
    s = 4. In either case it is not a.

### 3.2 OPT = t·n_b + d

The hub vertex is γ = Y P y P, the window of U^∞ that avoids b. Let H = γ · B₁ ⋯ B_t with

  B_i = [b Y P] [b Y P] [y x] [b Y P y x] [a X_{s−3}]   (b = b_i).

The segments have lengths (s+e) + (s+e) + 2 + (s+2+e) + (s−2) = n_b. Starting from γ:

1. **First [b Y P]** follows U^∞ and ends at α = P b Y P. This vertex is a window of both U^∞ and
   V^∞, since P b Y P = (P b Y)·P.
2. **Second [b Y P]** follows V^∞ for one full period, so its s + e windows are all the V-edges, and
   it returns to α.
3. **[y x]** follows U^∞ to β = X_{s−3} b Y P y x. This vertex is a window of U^∞ and also of W^∞,
   because the suffix of length s − 3 of P y x = x a X_{s−1} is X_{s−3}.
4. **[b Y P y x]** follows W^∞ for one period, giving all W-edges, and returns to β.
5. **[a X_{s−3}]** follows U^∞ back to γ.

Steps 1, 3 and 5 contribute (s+e) + 2 + (s−2) = k windows of U^∞ at consecutive phases, which are all
the U-edges. So H is a common superstring of length t·n_b + d. With Lemma C, OPT = t·n_b + d.
(Checked by computer for s = 4…9 and both values of e.)

### 3.3 The base-overlap table

**Claim.** For distinct bases A and B:

| A → B | ov(A, B) |
|---|---|
| U'_i → V'_j | 1, for every i and j |
| V'_i → U'_i | s − 3 |
| V'_i → W'_i | s − 3 |
| W'_i → U'_i | s − 3 |
| all other pairs | 0 |

*Proof.* Index each base 1..d. The relevant positions are:

| base | b at | a at | last letter |
|---|---|---|---|
| U' | s − 3 | s − 1 + e, and d | a |
| V' | s − 1, and d | 1, and s + 1 + e | b |
| W' | s − 3, and d | s − 1 + e | b |

A positive overlap of length ℓ needs A[d] = B[ℓ]. Moreover ℓ < d, since the overlap is proper.

**A = U' (last letter a).** Candidates are the positions of a in B.
- B = U'_j or W'_j, ℓ = s − 1 + e: the prefix contains b_j at position s − 3. The suffix of U' of that
  length occupies positions s+1..d, which contain no b. So there is no overlap; the result is 0.
- B = V'_j, ℓ = 1: a = a, so the overlap is at least 1.
- B = V'_j, ℓ = s + 1 + e: the prefix contains b_j, but the suffix of U' occupies positions s−1..d,
  which contain no b. So ov(U'_i, V'_j) = 1.

**A = V'_i (last letter b_i).** Only block-i bases contain b_i.
- B = U'_i or W'_i, ℓ = s − 3: the suffix of V' of length s − 3 is X_{s−4} b. This equals the common
  prefix X_{s−4} b of U' and W'. So the overlap is s − 3, and this is the only candidate below d.
- B = V'_j with j ≠ i: b_i is absent, so 0.

**A = W'_i (last letter b_i).**
- B = U'_i, ℓ = s − 3: the suffix of W' of length s − 3 is X_{s−4} b (the end of X_{s−1}, then b),
  which equals U'_i's prefix. So the overlap is s − 3.
- B = V'_i, ℓ = s − 1: the prefix is a X_{s−3} b, which starts with a. The suffix of W' of that length
  starts with X_{s−1}[2] ∈ {x, y}. So 0.
- B = W'_j with j ≠ i: b_i is absent, so 0. ∎

(The table was also checked by computer for s = 4…9 and both e.)

### 3.4 The greedy run

**Stage 1.** Build Û_i, V̂_i and Ŵ_i (Lemma D1). Per block this is
(k − 1) + (s + e − 1) + (s + 1 + e) merges of overlap d.

**Stage 2a.** For i = 1, …, t, merge V̂_i → Û_i with overlap s − 3.
- By Lemma D2 every current overlap is a table entry between current end bases, so it is at most
  s − 3. This merge is therefore a maximum. When s = 4, all positive entries equal 1, so this is a tie.
- After the merge, the other two (s − 3)-entries of block i are no longer available: V'_i → W'_i
  needs V̂_i's out-end, and W'_i → U'_i needs Û_i's in-end. Both ends are now internal.

**Stage 2b.** All current overlaps are now at most 1. For i = 1, …, t − 1, merge the current string
ending in Û_i with M_{i+1} = ⟨V̂_{i+1}, Û_{i+1}⟩, using the entry U'_i → V'_{i+1} = 1. This gives M,
with first base V'₁ and last base U'_t.

**Stage 3.** The remaining overlaps are:
- ov(M, Ŵ_j) = ov(U'_t, W'_j) = 0;
- ov(Ŵ_j, M) = ov(W'_j, V'₁) = 0;
- ov(Ŵ_i, Ŵ_j) = 0 for i ≠ j.

The only positive entry left, U'_t → V'₁, joins two ends of the same string M. So greedy concatenates
the t + 1 strings with overlap 0.

### 3.5 Length and ratio

The closed walk strings have lengths

  |Û| = k + d = 4s + 2e − 1,  |V̂| = 3s + 2e − 1,  |Ŵ| = 3s + 2e + 1.

So

  |g| = t(10s + 6e − 1) − t(s − 3) − (t − 1) = t(9s + 6e + 1) + 1,
  OPT = t(4s + 3e + 2) + 2s − 1 + e,

and |g|/OPT → (9s + 6e + 1)/(4s + 3e + 2). This limit is larger than 2 exactly when s > 3.
- For e = 0 (k = 2s) the limit is (9k+2)/(4k+4).
- For e = 1 (k = 2s+1) it is (9k+5)/(4k+6). ∎

### Computational cross-check

Running the planned execution through the simulator, which computes all overlaps directly, reproduced
the predicted lengths exactly:

| instance | script | cases run |
|---|---|---|
| Theorem A | `constructions.py` (k4_plus) | r = 8 |
| Theorem B | `constructions.py` (k5_plus) | r = 8 |
| Theorem C | `padded.py`, `shibata_v1.py` | s = 4, 5, 6 and both e (s = 6 only for e = 1), t up to 8; s = 4, e = 0 also for t = 13, 14, 20 |

Theorems A, B and C are also formalized in Lean (lean/README.md), Theorem C for every e ≥ 0.
