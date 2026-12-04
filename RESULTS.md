# Greedy shortest-superstring: worst-case bounds — results of this session (2026-12-01)

ρ_k = sup over sets of length-k strings and over greedy executions of |greedy| / OPT
(same definition as Chukhin–Gajjala–Harviainen–Kulikov–Mihajlin–Shibata–Smal).

## 1. State of the art before this session

| setting | lower | upper | source |
|---|---|---|---|
| general greedy | 12/5 | 3 | arXiv:2609.01365 v2 (Nov 2026) — conjecture "= 2" refuted |
| TGREEDY | 12/5 | 5/2 | same |
| MGREEDY | 3 | 3 | same |
| ρ_3 | 9/5 | 9/5 | arXiv:2608.20018 / 2609.01365 |
| ρ_4 | 7/4 | 5/2 | Cazaux–Rivals |
| ρ_5 | 9/5 | 3 | Cazaux–Rivals |
| ρ_k, k ≥ 6 | 2 | 3 | 2609.01365 v2 |
| ρ_k, even k ≥ 10 | (9k+2)/(4k+4) | 3 | Shibata, 2609.01365 **v1** only (not restated in v2) |

## 2. New results

| | before | now | instance |
|---|---|---|---|
| ρ_4 | ≥ 7/4 = 1.75 | **≥ 23/12 ≈ 1.917** | `constructions.py: k4_plus` |
| ρ_5 | ≥ 9/5 = 1.8 | **≥ 47/24 ≈ 1.958** | `constructions.py: k5_plus` |
| ρ_8 | ≥ 2 | **≥ 37/18 ≈ 2.056** | Shibata v1 block, s = 4 (v1 needs k ≥ 10); smallest explicit instance with ratio > 2: 164 strings (`k8_small.py`, PROOF_k8.md) |
| ρ_k, odd k ≥ 9 | ≥ 2 | **≥ (9k+5)/(4k+6)** (k=9: 43/21, k=11: 52/25, …) | `padded.py` |

**Improved later by block search (section 7):** ρ_5 ≥ 51/26, ρ_8 ≥ 25/12, ρ_9 ≥ 29/14, and a ratio
above 2 at k = 8 with 122 strings. Where section 7 differs from the table above, section 7 is better.

Corollary: **ρ_k > 2 for every k ≥ 8.** The published v2 statement is only ρ_k ≥ 2 for k ≥ 6.
I also checked Shibata's v1 bound (9k+2)/(4k+4) for even k ≥ 10 and it holds
(`shibata_v1.py`).

No exact value was settled: the upper bounds are unchanged.

## 3. Main tool: the dense reduction

**Lemma (dense reduction).** Let S be a set of n distinct strings of length k that form the edge set of a
connected balanced subgraph of the order-d de Bruijn graph, with d = k−1. Then:
- OPT = n + d. It is at least n + d because S consists of distinct k-mers, and an Euler circuit achieves it.
- Let S be split into closed walks C_1..C_m whose base vertices v_1..v_m are pairwise distinct. Greedy
  may first merge every C_j into w_j = (closed walk read from v_j), with |w_j| = |C_j| + d.
- For i ≠ j, ov(w_i, w_j) = ov(v_i, v_j). An overlap of length ≥ k would put one edge in two walks, and
  an overlap of exactly d would force v_i = v_j.
- From then on greedy behaves exactly like greedy on V = {v_j}. Merged strings overlap as their end
  pieces do (Lemma 2.1 of the papers).

Hence **|greedy| = n + G(V)**, where G(V) = d·m − Ov and Ov is the total overlap of a greedy run on V.
Conversely, after the overlap-d phase, every vertex has #starts = #ends ≤ 1, so every greedy run has
this form.

**Deficit form.** Write D = n − G(V) = Σ_j (|C_j| − d) + Ov. A family of identical blocks hung on a
common hub vertex then has ratio → 2 − D_b / n_b. This splits into three kinds of contribution:
- a connector cycle of length d+1 through the hub costs +1;
- a d-cycle whose base vertex overlaps no other base is neutral;
- a short cycle of length p < d, which sits at a vertex of period p, gains d − p minus whatever its
  base overlaps cost.

The known constructions all fit this form:
- ρ_3 ≥ 9/5: D_b = 1, n_b = 5.
- ρ_k ≥ 2 for k ≥ 6: one short cycle of length k−3, D_b = 0.
- Shibata v1: D_b = 3 − s < 0.

## 4. Constructions and proofs

**Family A (any k, d = k−1).**
- Hub c is a string of d common letters with no two adjacent letters equal. Block i has a private letter x.
- The block has the connector x·c and the d−1 cycles x·(c with c_j deleted), j < d.
- Every base vertex begins with x and contains no other x, so Ov = 0, D_b = 1 and n_b = d² + 1.
- Ratio → (2d²+1)/(d²+1): k=3 gives 9/5 (the known tight value), k=4 gives 19/10, k=5 gives 33/17.

**Theorem A: ρ_4 ≥ 23/12.**
- Block i (x = x_i): the 12 four-letter windows of the cycles (xaba), (xaa), (xba) and (xa).
- Base vertices: xab, xaa, xba, xax.
- Only xax ends in x, so the only overlaps among bases are xax → (one x-first base of its own block),
  of length 1. Ov = 1 per block.
- |g| = 12r + (12r − r) = 23r. OPT ≤ 12r + 3: the hub is aba and the per-block tour is
  `x bax a axa xa ba`.

**Theorem B: ρ_5 ≥ 47/24.**
- Block i: the windows of the cycles (xabac), (acx), (xabc), (xbac), (xacc), (xaac): 5+3+16 = 24 strings.
- Hub: abac. Base vertices: xaba, xacx, xabc, xbac, xacc, xaac.
- The only overlap among bases is xacx → (an x-first base of its own block), of length 1.
- |g| = 47r, OPT = 24r + 4.

**Theorem C: odd k ≥ 9.**
- Construction: Shibata's v1 instance with the private letter b_i replaced by b_i z, where z is common.
- Each cycle's period grows by 1. The gains (s−1, s−3), the connector cost 1 and the base-overlap table
  (V'→U' = V'→W' = W'→U' = s−3, U'_i→V'_j = 1) stay the same, so D_b = 3 − s and n_b = 4s+5.
- Shibata's merge order goes through unchanged and gives ratio (9s+7)/(4s+5) with k = 2s+1.
- s = 4 with no padding gives k = 8 and 37/18.

**Verification.** `verify.py` runs greedy with overlaps computed directly on the current strings,
always merging a maximum-overlap pair, with ties broken toward the planned run. It also checks that both
superstrings contain every input. Theorems A and B were run at r = 8 only. Theorem C was run at t = 4 and 8 for several s, and at
t = 13, 14, 20 for k = 8. The greedy length matched the formula every time. 

**Lean.** The limiting bounds of Theorems A, B and C are formalized with exact OPT, for every number of
blocks: ρ₄ ≥ 23/12, ρ₅ ≥ 47/24, ρ₈ ≥ 37/18, the even and odd k formulas, and ρ_k > 2 for all k ≥ 8
(lean/README.md). The formal Theorem C covers every s ≥ 4 and every e ≥ 0, not only e ∈ {0, 1}.

## 5. Heuristic obstacles (none of these is a proved barrier)

- **(Partly superseded, see section 7.) k = 4, 5 single-hub blocks.** One private letter per connector allows at most one short cycle
  (gain 1). That cycle's base is bordered either by the private letter or by a common letter, and
  either way it costs an overlap of at least 1. So D_b ≥ 1 and the ratio stays below 2.
- **(REFUTED, see section 7.) One short cycle per connector, any k.** Take hub U z U with |U| = m. A phase argument (period m+1)
  gives Ov ≥ m − 1, matching the gain, for the connector bases next to z; my sketch suggests the
  same for the other base choices, but I have not proved it. So D_b ≥ 0 for these. Exceeding 2 needs two or more short cycles
  whose base overlaps block each other. That is Shibata's trick.
- **Shibata's block (claim withdrawn).** I earlier said Shibata's base vertices are the unique
  minimiser of Ov. The diagnostic sampled only a few random tie-breaks and overestimated Ov (2.0
  instead of 5/3 at s = 4, t = 3), so it supports no such conclusion. Whether other bases do better is open.

## 6. Leads for next time

1. **Dense limit.** For dense instances, ratio ≤ 1 + d·m/n. With m short cycles of period ≈ d/2 per
   connector and blocked overlaps of total cost c·d, the ratio would be 2 + m(1/2 − c)/(1 + m/2). That
   is 5/2 for c = 1/4, m → ∞, and 3 for c → 0. If it can be achieved for fixed large k, it beats 12/5
   for the general problem.
2. **Pattern in the published general lower bounds.** 9/4, 7/3, 19/8, 12/5 are exactly
   (5n+4)/(2n+2) for n = 1..4. That suggests a one-parameter family tending to 5/2. If the same
   instances work for TGREEDY (as 12/5 does), TGREEDY would be exactly 5/2. The 12/5 construction can
   be read as a dense token-level instance whose pads act as wildcard ends; this reading is in NOTES.md.
3. **Upper bounds for ρ_4 and ρ_5** (currently 5/2 and 3). By the reduction lemma, dense instances
   reduce to greedy on the base vertices, a set of (k−1)-strings. Combined with the trail-cover method
   used for ρ_3, this is the natural route.

Full proofs: PROOFS.md (Theorems A, B and C for general s ≥ 4, e ∈ {0,1}). PROOF_k8.md covers the
k = 8 case in full and gives the smallest instance found (164 strings).

## 7. Block search: new bounds and what did not work

General greedy is **not** known to be tight: the best known lower bound is 12/5 and the best upper bound
is 3 (section 1).

### New bounds (Lean: NewBounds.lean, exact OPT, every number r of blocks)

B is the block's private letter. Each entry is cycle word @ base vertex.

| | before | now | block | strings / OPT / greedy |
|---|---|---|---|---|
| ρ_5 | 47/24 | **51/26 ≈ 1.9615** | hub abaa: Babaa@Baba, BBa@BBaB, Baa@aBaa, Bba@BbaB, BBaa@BBaa, Bbaa@Bbaa, Bbba@Bbba | 26r / 26r+4 / 51r |
| ρ_8 | 37/18 | **25/12 ≈ 2.0833** | hub abababa: abababaB@bababaB, Baba@BabaBab | 12r / 12r+7 / 25r |
| ρ_9 | 43/21 | **29/14 ≈ 2.0714** | hub aacbaacc: aacbaaccB@Baacbaac, Baacc@ccBaaccB | 14r / 14r+8 / 29r |

With the tail pair of PROOF_k8.md, the k = 8 block exceeds 2 at r = 10: 122 strings, greedy 259,
superstring 129 (search/tail8.py; simulated, not formalized). The earlier record was 164 strings.

### The two new ideas

1. **Closing trick (k = 8, 9; one short cycle).** If U' and V' overlap both ways, greedy taking one merge
   inside the block makes the other one cycle-closing, so only one is paid. With hub w z w the two lengths
   add up to s = d − 1 − p, so a balanced split costs ⌈s/2⌉ and the block has D = ⌈s/2⌉ − s. This
   needs s ≥ 2, hence k ≥ 8. The limit as k grows is only 2 + 1/6, and the formula loses to Theorem C
   from k = 10 on. It refutes the "one short cycle per connector" obstacle in section 5.
2. **Two private letters in one cycle (k = 5).** BBa and BBaa add strings at no net cost.

### Searches with no improvement (evidence, not proofs)

- k = 4: every run ended at 23/12 (n = 12, D = 1), with up to 4 common letters or 2 private letters.
- k = 5: several seeds all ended at 51/26.
- k = 6, 7: exactly 2, also with multi-B cycles and (k = 6) two private letters.
- k = 10 to 16 and 18: nothing above the formulas of Theorem C. Wherever m = 3 or 4 short cycles were tried (m = 3: all but k = 11; m = 4: k = 12, 14) they came out lower.
  Searches were one minute or less.

### The 5/2 question

- The dense limit of section 6, lead 1, with m = 2q and c = 1/4 equals (5q+4)/(2q+2), the published
  sequence of lead 2. This is an arithmetic match only.
- In an integer model that ignores letters (search/tree.cpp), tree-shaped blocks beat Theorem C: 2.232
  vs 2.209 at d = 41. Each pair has a cycle X on the connector and a cycle Y on X; Y's base uses more left
  context than X shares with anything else, so each pair pays half its gain, independently of other pairs.
  Any number of pairs would give 5/2.
- On actual words it fails in every run so far (search/words.cpp, m = 3, 4): hosting the cycles at similar
  lengths forces a nearly periodic word, which reopens the overlaps. **There is no 5/2 result here.**
- Gap words and unequal string lengths were tried next; see section 8. No improvement on 12/5.

Scripts: search/block.cpp, neutral.cpp (cycle sets), model.cpp, tree.cpp (integer models), words.cpp
(generic words), verify_hits.py, tail8.py. words.cpp crashes (division by zero) in some small-d runs
(seen at d = 5 and 7); those k were also covered by block.cpp.

## 8. Gap words (general greedy): no improvement on 12/5

**Nothing here beats 12/5.** Everything below except the first bullet is either an observation or search
evidence, not a theorem.

### What was learned

- **A barrier for this kind of instance (immediate from 2609.01365).** An execution in which greedy closes
  every cycle and then joins the leftovers is also a TGREEDY execution whenever TGREEDY may extract those
  same cycles. Then the ratio is at most 5/2. This route can only ever move 12/5 up to 5/2.
- **Accounting (leading order, checked on examples, not proved in general).** Let greedy leave one piece per
  cycle, of length w + o: w is the period, o the overlap at the junction left open. Per block let W = sum
  of w and O = sum of o. If W = OPT per block, the 5/2 proof gives ratio <= 1 + O/W - (O - W)/(2W).
  It is 5/2 only if O = 2W and the second stage recovers exactly half of the possible compression.
- **Where 12/5 sits.** Its block is the chain hub (M) - C = (MMp) - A = (Mp), with periods 1, 3, 2 and
  overlaps 4 = 3+1 and 5 = 2+3. Both links are as long as Fine-Wilf allows. So O = 9, W = 5 and the ceiling
  is exactly 12/5, which the instance attains. For a tight chain the ceiling is
  5/2 - (w_leaf - w_hub)/(2W).
- **Constraint on deeper chains.** Inserting a child at a factor shorter than its parent's overlap destroys
  windows of the parent. So overlaps cannot decrease with depth, i.e. w(child) >= w(grandparent) in a tight
  chain. The chains that would make W large with a small leaf violate this.
- **The published sequence.** The pair of cycles (pN), (p) with gap ratio k = p/N has ceiling
  (5k+2)/(2k+1) for k = 1/2, 1, 3/2, 2: that is 9/4, 7/3, 19/8, 12/5. In the model, 7/3 and 19/8 are
  attained. With a single private gap, k = 2, 5/2 and 3 gave only 2.0; 12/5 replaces the gap p by the
  two gaps (M p). This is a reading of the pattern in lead 2, not evidence that it continues.

### Searches

- **search/gap.cpp, full instances** (real gap words, exact greedy, free tie-breaking, OPT <= |H|). It
  rediscovers 12/5 from the bare host MMpMp. Hosts over {M, p} with T = 6 and 7 tokens (all 48 words
  that start with M and end with p): best 16/7. Seeded from the 12/5 block for 500 s twice: never above 12/5.
  *Weak*: 60-100 s per host, and the best value was often hit only once or twice. Host rotation matters and
  only one form was covered. Weighted runs were stopped early and count for nothing.
- **search/rep.cpp, pieces only.** 409 blocks of up to 6 cycles over two or three gap types, with some unequal weights.
  The host is built explicitly and every window needed must occur in it. It reproduces 12/5, 7/3 and 16/7.
  146 blocks were discarded because the sampled ceiling was <= 12/5, 258 were searched, and 6 had no valid
  start. **Nothing strict exceeded 12/5.** 22 of the searched blocks had a single best hit, so those are weak.
  Most were searched with a slightly more permissive pad rule; the hits above 12/5 under it are below.

### Withdrawn values

Scores above 12/5 appeared and were all model errors: 2.6-2.7 (link lengths taken only to leading order),
17/7 for {(p),(pN),(pppN)} and {(p),(pN),(pNpM)} (children attached where the parent does not occur in the
host), 2.5 for {(p),(pN),(pppN),(ppppN)} (window check stopped at five gaps), and 29/12, 17/7, 32/13 for
relatives of it (pads extended beyond what the host allows; about 2.08 when corrected). 2.71 for
w = 2,2,1 (AB B D) became 16/7 under the strict rule. check_reps.py is the independent check that caught
several of these.

### Limits and what is left

- The piece model assumes every cycle is closed by dense windows and one open junction. It is not proved
  to be general, and instances of another shape are not covered.
- Unexplored: blocks that use many private letters with several pairs, where the ceiling would be 5/2 but the second
  stage was never close to half (best 7/3 on the ceiling-5/2 blocks).

Scripts: gap.cpp, rep.cpp, gensets.py, gensets2.py, gensets3.py (candidate blocks), check_reps.py; outputs
in search/gruns (all_rep.txt is the block table).

## 9. Runs TGREEDY cannot follow (search/nf)

**Nothing here beats 12/5 and nothing here is proved**, except where a line says so.

### Structure
- Level view: greedy differs from the cycle-allowed (MGREEDY) matching only through *stuck events* (a path whose end and
  start overlap, both free, so the merge is blocked). Checked on 3459 random sets (level_test.py): the MGREEDY open-path
  counts are tie-independent, and greedy's excess at level l is at most the number of stuck events at overlap >= l. The
  excess can be negative at some levels (261 cases), so there is no lower bound of 0.
- TGREEDY-unfollowable runs exist on small sets, e.g. 18 against 14 on {aabab, baabaaba, ababaab, baabb, bba} (gvt.cpp, exact
  over all tie-breaks). Mechanism: closed loop t and string s form a nested loop t -> s -> t, stealing s's usual successor.

### Conjecture (JM)
2|G| <= 2W + O_M + OPT - 2, with W the minimum cycle-cover weight and O_M the total overlap at MGREEDY's closing edges
(max over ties). TGREEDY satisfies the leading-order form (half-compression and OPT(T) <= OPT + W). With O_M <= OPT + W it would give greedy <= 5/2.
- Exact small sets (jm.cpp): about 23 million hill-climbing steps (2-4 letters, up to 11 strings, lengths up to 22, 12 greedy
  runs each): never violated; slack exactly 2 occurs, on tiny sets. O_M is a maximum over 30 sampled tie-breaks.
- Gap words (nf6.cpp): 20 hosts, 2-5 minutes each: supremum exactly 0, never above.
- 12/5, 7/3 meet it with equality (12 = 5 + (9+5)/2, 7 = 3 + (5+3)/2).
- False relatives: replacing MGREEDY's cycles by greedy's culprits fails, e.g. {babababa, bbbababa, bababaa, aaa}: the culprit
  bound gives 2|G| <= 12+12+2+6 = 32 but |G| = 18.
- The known |G| <= 2 OPT + O_c - W_c was never violated (same runs).
- Where a proof attempt by exchange stops: a MGREEDY cycle e cut twice by closed loops c1, c2, each half absorbed in its own
  nested loop. Leading-order accounting allows loops w, helper 2w, overlaps 3w: |G| = 10w, OPT = 4w. Then Fine-Wilf forces e = c1 c2
  (Christoffel triple), hosts c1 c1 c2 c2. Tested BBDD, B2B2D2D2, ABABBB, AAABAB, AABAABBB, ABBABBBB, ABABAABAAB, ABABABBABB,
  4.5 min each, two objectives: best 13/6, no violation of (JM). The longer hosts are weakly searched.
- With K helper arcs on one cycle, K >= 3 equally spaced arcs are contradictory (s_i -> s_k or s_i -> t_k wins first), by hand argument only.

### Search engine
nf4.cpp: incremental exact greedy, 60-300k evals/s, plus a bonus for at least 2 open paths per block at mid level. It finds 9/4
(A2BB), 7/3 (ABB), 19/8 (A2B3B3) and 12/5 (AABAB) from bare hosts; the plain objective mostly stays at 2.0. Sweep: jobs4.txt
(953 hosts, incl. zero-weight separators, third common gaps, unequal weights), results in runs4/out.txt. At 316 of 953 hosts:
2.4 only for AABAB and AABAD, and the AABAD hit has B = D, so it is AABAB again. The independent real-string checker (hit.py)
did not reproduce that hit (1.70; only 150 tie-break steps, r = 4), so it confirms nothing either way.
False alarm: A2BAB = 2.4 and AB2BB2 = 2.333 in runs3/out.txt are a host-parser bug (A2 and A merged, weight miscounted).

### Partial proof (PROOF_52.md)
Run MGREEDY in the same edge order as the greedy run. Then 2|G| <= OPT(S_B) + 2W + sum_B o_D + sum_D charge_D, for every greedy run, where charge_D is the total of the cut
overlaps of D minus the largest. Hence |G| <= 5/2 OPT (using the cited O <= OPT + W) unless some cycle has charge_D > max(o_D, w_D). In particular all cycles cut once, and
cycles cut twice where the last edge is cut or the smaller cut overlap is at most w_D. Hand proof, not formalized; 155 million small runs, no violation. Open: the remaining class (non-empty).

Second attempt on the open class: not closed. For runs with every cycle cut at most twice, |G| <= 5/2 OPT + (1/2) sum_{open} min(o_D, w_D). The shortcut (O') is false. Small isolated tests are weak there (slack about W_B). See PROOF_52.md.

Hub-sharing attack: the same-order form of (JM) is FALSE (ABBDB blocks, confirmed on expanded strings); (JM) with O_M maximised over ties survives, supremum 0, best -0.042 in the open class, where ratios stay <= 2.1.
Proved bounds unaffected. hit.py gap bug fixed; 12/5 and 19/8 hits now reproduce on expanded strings. Host sweep finished: 953 of 953, nothing above 12/5.

Lean: machine-checked end to end with no outside assumption (`SCS.FH.greedy_five_halves`): greedy <= 5/2 for every execution without open cycles; the published cycle-cover inequality is proved too (`cover_ineq`).

Third attempt on the open class (PROOF_52.md, last section): new target (SHARP), each cycle that is not B costs 2w + min(charge, w). It implies 5/2 with no exception; attack on hub-sharing blocks: supremum 0, at most -0.40 with open cycles.
A credit version of the potential proves it when all cuts of a cycle are made at once (one extra lap of D), and leaves one sub-case when a cycle is cut exactly twice (hand argument, not complete).

Fourth attempt (PROOF_52.md, last section): the leftover two-cut sub-case closes by hand (under one condition), but the mirror-image split costs 2w + charge, so the credit plan fails. At the node level (loops taken as single strings) the proved cost 2w + charge is tight even for open cycles cut twice, also when D's own strings are in the
starting path (8 explicit strings, two independent programs). A proof of 5/2 for the open class must use how the loops' strings are hosted. Hub attack extended with weightless cycles (nf11.cpp): sup of (SHARP) still exactly 0; the open-class ties come from one harmless global light cycle (next paragraph). No ratio above 12/5.

Hub attack with light cycles, common and private to a block (nf12, nf13): (SHARP) supremum exactly 0, best ratio exactly 12/5 (the published block). With a private light cycle cut, the best score per block is at most minus one token on all 27 hosts and the best ratio 1.83 (362 million evaluations). The earlier open-class ties come from one harmless global light cycle. Nothing above 12/5.

Fifth attempt (PROOF_52.md, last section): the slack goes into the cover inequality, level by level on Rauzy graphs of H. If each open cycle cut twice yields one extra independent cycle at each level up to its charge, then greedy <= 5/2 for all runs with every cycle cut at most twice.
Proved by hand: a cut edge split directly makes its overlap word occur twice in every superstring (one degenerate exception), and that closed walk cannot be absorbed by one other cycle unless that cycle's period is in [o(f) - w_D + 2, o(f) + 1].
Open: the degenerate stealer, wrap-split cuts, independence across several cycles, and m >= 3 (where the per-level form provably falls short). Checks: lv_check.py, lv_gadgets.py.
Resonant loop (same section): for cycles cut twice one non-absorbed cut suffices, so only both-absorbed levels matter, and single-cycle absorption of both is impossible below level min(o) - w_D + 2. In every doubly resonant instance built, greedy inserts both loops and cuts D a third time (greedy = OPT on the seed variant); m = 2 never occurred. The m >= 3 class is now the main gap. Scripts: lv_res.py, lv_res2.py, lv_res3.py.
Cut three or more times (same section): charging only the second-largest cut overlap (THM2) was never violated in the checks (m3_check.py). With it, the per-level cover count fails exactly in the doubly absorbed runs, where greedy = OPT and the ledger has the slack. A proof must combine the two sides in one potential.
Combined potential (same section): without paying the absorbed top levels the Rauzy route only reproduces the second attempt's bound. The payment reduces to (I) "both cuts absorbed in H => greedy inserts both loops" plus a local slack lemma (II). (I) unrefuted (ins_check.py), not proved.
Toward (I) (same section): proved by hand that two perfectly matched "clean hubs" (strings ending/starting with the cut's overlap word) force greedy to bridge both junctions and cut D a third time, and that D itself can never block a hub edge by a cycle. (I) now reduces to: absorption at both cuts => clean, perfectly matched hubs. Open: interference, cross loops, unclean hubs.
Independence (same section): Lean's count_level already counts any cover cycle at every level where all its windows occur in H. So an open cycle is counted for free up to level L_D - w_D + 1, and only a top window of fewer than w_D levels remains. Rank check (rank_check.py): 81/89 target levels have D's own cycle present, 6 have an independent walk, 2 are single-loop absorbed, none multi-loop absorbed.
Top window (same section): proved OPT(S_B) <= OPT - (positions of H covered only by D). The conjecture that absorbed levels are paid by those positions is FALSE (top_adv.py: padded resonant seed, OPT - OPT(S_B) = 0); they are paid by ledger slack from greedy inserting the loops (greedy = OPT there), i.e. lemmas (I) and (II).
