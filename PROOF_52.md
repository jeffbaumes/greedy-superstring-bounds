# Greedy <= 5/2 outside one class of runs (partial result)

The theorem below is machine-checked in Lean for actual greedy executions (lean/Superstring/FiveHalves, `greedy_five_halves`), including the cited inequality (O). Everything after "What is left" is by hand. S is substring-free. ov(a,b) is the longest proper overlap (a = b allowed); for
nodes (merged strings) ov(X,Y) = ov(last(X), first(Y)). A path's length is the sum of its node lengths minus the overlaps of consecutive nodes. Used:
- (T) ov(p,q) >= ov(p,s) + ov(s,q) - |s|.
- (Mo) if ov(a,b) >= ov(a,d) and ov(a,b) >= ov(c,b), then ov(a,d) + ov(c,b) <= ov(a,b) + ov(c,d).
- MGREEDY gives a minimum-weight cycle cover, so W <= OPT.
- (O) total closing overlap <= OPT + W for MGREEDY cycles (TR26-157 / 2609.01365, cited, not rechecked; corollary only).

## Set-up
Fix a greedy run G. Order all ordered pairs, self-pairs included, by overlap, largest first; inside a tie put the edges G takes first, in the order it
takes them. Scanning with "take if both ends are free and no cycle closes" reproduces G. Scanning without the cycle condition gives an
MGREEDY run M. "Earlier/later" means this order. For a cycle D of M:
- w_D is its weight, o_D the overlap of its last edge, R_D = D \ G (the *cut* edges), m_D = |R_D| >= 1.
- B is the set of D with m_D = 1 whose cut edge is the last edge of D ("closing").
- charge_D = sum over R_D of o(f), minus max over R_D of o(f). So charge = 0 if m = 1; for m = 2 it is the smaller cut overlap.
E2 = G \ M. S_B is the set of strings on cycles of B. OPT(empty) = 0.

## Theorem
2|G| <= OPT(S_B) + 2W + sum_{B} o_D + sum_D charge_D.

**Corollary.** If charge_D <= max(o_D, w_D) for every D, then |G| <= (5/2) OPT. This covers: all cycles cut once; cycles cut twice whose last edge
is one of the cut ones; cycles cut twice whose smaller cut overlap is <= w_D.
*Proof.* Let U = {D : m_D >= 2, w_D > o_D} and C the other D with m_D >= 2. Then charge <= w_D on U and <= o_D on C. Apply (O) to the strings on B and C (M
restricted to them is an MGREEDY run): 2|G| <= OPT + 2W + (OPT + W_{B+C}) + W_U <= 2 OPT + 3W <= 5 OPT.

## Structure
A *node* is a path of strings; its links are edges of G and *virtual* links, i.e. cut edges not yet split. N is the set of nodes. Start:
N holds, for each D in B, the path D minus its cut edge. Any other D *enters* at its first incident E2 edge. Process E2 in order.

**(1)** If m_D >= 2 and f in R_D is rejected before any E2 edge touches D, contradiction: both ends of f are free when scanned, so f would close a real
path inside D, which needs all other edges of D. If m_D = 1 and this happens, then all other edges of D are earlier, so D is in B.
Hence for D not in B the entering edge e_D is earlier than every edge of R_D.
**(2)** Let e = (y -> b) be in E2. M rejected e, so the M-edge out of y or the M-edge into b is earlier than e; both are cut edges (y and b are used by e in G).
**(3)** e_D joins D to a string of a cycle already in N, at an outer end (an end of a node). By (2) and (1) the M-edge on the other side is earlier than e_D.
Apply (1) to its cycle D': D' is in B or was touched before. (D' = D is impossible, by (1).) For the outer end see (4),(5).
**(4)** A virtual link f that is unsplit when e is processed is later than e. Otherwise f was rejected earlier. If an end had been used by an E2 edge, f was split
then. So a real path b..y closed it, through E2 edges; all its cycles had entered, so a node would contain that path and the link y -> b: a
cycle, but nodes are paths.
**(5)** Each e in E2 has at least one end that is outer (or is at the cut of an entering cycle's partner). By (2) one side has its cut edge f' earlier than e; by (4) f' is not an unsplit link, and its
cycle has entered or is in B by (1). So that end is outer.
**(6)** When e is processed, distinct nodes X, q of N have ov(X,q) <= ov(e): outer ends are free, and real paths lie inside nodes. Also o(f) <= ov(e) for each
unsplit link f, by (4). Below v = ov(e).

## Potential Psi = ||N|| + OPT(N)
(OPT(N) is the shortest path length over all orders of N. Missing neighbours count as overlap 0.)

**Start.** Psi <= OPT(S_B) + sum_B (2 w_D + o_D): in an optimal path on S_B delete by (T) all strings except the first string b_D of each node, replace b_D by the closed walk
b_D ... b_D (cost w_D), delete the last copy by (T).

**(a) Merge of two nodes X -> Y: no increase.** ||N|| drops by v. With X -> q and p -> Y in an optimal path (q = Y: nothing changes):
 X before Y: excise q..p, join X -> Y, put the segment at the end; change <= ov(X,q) + ov(p,Y) - v <= v.
 Y before X: cut Y..X at any edge g, join X -> Y, put the piece at the end, link p -> q; by (Mo) the change is <= ov(g) <= v.

**(b) Entry X -> b_D (or mirror): increase <= 2 w_D + o - v**, where o = o(f), f = (y_D -> b_D) is the cut edge there and v >= o. All other cut edges of D become virtual links. The inserted path T
has length w_D + o, so ||N|| rises by w_D + o - v. With X -> q before, the length rises by w_D + o - v + ov(X,q) - ov(y_D,q), and
ov(X,q) - ov(y_D,q) <= v - o. Put k = ov(X,q) <= v. If k <= v - o this is clear. Otherwise q starts with b_D[v-k..v) and y_D ends with b_D[0..o), so b_D[v-k..o) is an
overlap of y_D with q, of length k - (v-o). So OPT(N) rises by at most w_D.

**(c) e joins the end t of a node Q to its own start s: increase <= o(f)** for any unsplit link f in Q (one exists, as e closes no real cycle). Q = s..y | b..t becomes
b..t s..y. ||N|| changes by o - v <= 0. Put the new node at the end and link p -> q; by (Mo) ov(p,q) + v >= ov(p,s) + ov(t,q), so OPT(N) rises by <= o.

**(d) e joins the outer end of X to b, where f = (y -> b) is a virtual link of Q = Q1|Q2, Q != X (or mirror): increase <= o(f).** ||N|| changes by o - v.
 X before Q (X -> z, p -> Q -> q): take X Q2 -> q, and put z..p Q1 at the end. Lost: ov(X,z) + o (p -> Q1 is kept), gained v. Change <= ov(X,z) + o - v <= o.
 X after Q (X -> z): take p Q1 -> z, and put q..X Q2 at the end. By (Mo) ov(X,z) + o <= v + ov(y,z), so the change is <= ov(Q2,q) <= v.
   With o - v from ||N||, the total is <= o.
**(e) as (d) with Q = X:** e joins the end t of Q = Q1|Q2 to b, the start of Q2. Since e closes no real cycle, Q2 has an unsplit link f2; split both. New nodes Q1 and (Q2'' Q2'). ||N|| changes by
o + o2 - v. Link Q1 -> q, put the other at the end; by (Mo) o + ov(t,q) <= v + ov(y,q), so OPT(N) rises by <= o2. Total <= o + 2 o2 - v <= o + o2, as o2 <= v by (6).

**Count.** Each cut edge of a cycle not in B is either at its entry or is split exactly once later, at cost <= o(f). Entry has v >= every o(f) in R_D by (6). So D costs
at most 2 w_D + sum_{R_D} o - max_{R_D} o = 2 w_D + charge_D. At the end N is one node of length |G| and Psi = 2|G|. QED

## What is left
Runs in which some cycle has charge_D > max(o_D, w_D). With m = 2: both cut overlaps exceed the weight and the closing overlap. This class is not empty: D = {abcdab, cdabcd, dabcda} (w = 4,
cut overlaps 5, 5, last edge 4) with loops xdabcdzxdabcd and abcdacyabcdac. (JM), 2|G| <= 2W + O_M + OPT - 2, is the stronger statement; it is open also when
o_D < charge_D <= w_D. In step (d) the loss is one full overlap. It cannot simply be replaced by w_D because Q2 may have grown after entry.

## Checks (search/nf/thm3.cpp, thm3b.cpp, thm3c.cpp; small instances, exact OPT, random ties)
About 155 million runs. The node structure (claims 3-6, one end outer, links later than e, a link available in (c)/(e), final node = G) was simulated in every run, and the theorem evaluated:
0 violations (best excess -1). (JM) with the coupled O_M: 0 violations. 1.73 million of the runs have m = 2 in the open class (seeded by hand; plain random search never
reached it); there (JM) has slack >= 16.

## The open class, second attempt (no closure)
**(O) re-read.** arXiv 2609.01365v2, Theorem 3.1 (read from the HTML through a summary; its cited lemmas not checked) is stated for the greedy cycle cover and the closing edge, as used
above. Its Rauzy-graph/Lyndon proof gives more: sum over cycles with o_D + 1 >= w_D of (o_D - w_D + 2) <= OPT, so sum max(o_D, w_D) <= OPT + W. This is another way to see the corollary's condition.

**Size of the gap when every m_D <= 2.** Order the strings of D along D^inf: starts and ends both increase and gain w_D per turn, so any two edge overlaps of D differ by less than w_D. Hence
charge_D < o_D + w_D, and charge_D - max(o_D, w_D) < min(o_D, w_D). So such runs satisfy
 |G| <= (5/2) OPT + (1/2) sum_{open D} min(o_D, w_D) <= (5/2) OPT + (1/2) W_open.
This is below 3 OPT unless the open cycles carry all of OPT, but it is not a uniform improvement on 3.

**A false shortcut.** (O') "sum of one arbitrary edge overlap per cycle <= OPT + W" would settle m <= 2. It passed 310 million small evaluations and is FALSE: on gap-word blocks (nf7.cpp, r = 4, leading
order, not checked on expanded strings) the largest edges sum to 2.67 W per block (ABB), 2.6 W (AABAB), with OPT <= W per block. The closing edges never exceeded 2 W in the same search.
With two edges per cycle it already fails on {aabaaabaaaba, baaabaaabaaa, abaaabaaabaa, aaaa} (excess 4).

**Split cost <= w_D, partly.** For m = 2, if f_1's end y2 is still outer when D is split, or if y2 -> Y and the split are consecutive, reconnecting through D^inf bounds the total cost by w_D. If other merges happen in between, the junction
needed may be gone. Scenario not covered: X1 -> b1 and y1 -> Z1 with Z1 ... X1 in this order in the optimal path, and B2 left with free ends; the cost is 2w + g with g up to o. There D also costs w in OPT(S), which
the bound ignores (it uses OPT(S_B)). A proof must use OPT(S) - OPT(S_B).

**(SHARP)** "replace charge_D by min(charge_D, w_D)" would give 5/2 for all runs. thm4.cpp: 0 violations, 1.35 million runs with w_D < charge_D, best excess -3. The scenario above suggests it may be FALSE with
OPT(S_B) in place of OPT(S) when the loops are hung on a hub; weak evidence only.

**Warning on all the small tests.** An isolated loop is not shared with anything, so OPT(S_B) is not small and the bounds carry slack of about W_B. The slack of 16 reported for (JM) in the open class is mostly this effect. Small isolated instances cannot test the
extremal regime; blocks sharing a hub are needed.

**Designs in this class.** By leading-order accounting the two shapes I worked through (two helper arcs; X1 B1 Z1 with B2 free) give at most 5/2, and less once D must be long enough to host its loops (9/4 in the second). Hand estimates, not proofs.


## Hub-sharing attack (search/nf/core.h, nf8.cpp, nf8b.cpp, nf9.cpp; independent checkers viol.py, viol2.py, hit2.py, cmp.py)
**Coupled (JM) is FALSE.** With MGREEDY run in the greedy run's own edge order, 2|G| <= 2W + O_M + OPT fails on hub-sharing blocks: host ABBDB, 8 strings per block, leading order per block G = 9, W = 5,
O_M = 2 to 2.25, |H| = 5. Confirmed on expanded binary strings by separate code (vv1.db, P = 1000, r = 10, 80 strings): 2G - 2W - O_M - |H| = +1.75 P, with H an actual common superstring. At r = 9, P = 1500: +2.19 P.
Cause: ties. The coupled MGREEDY joins many blocks through the hub into one long cycle with a small closing overlap. The same instance has an MGREEDY tie-breaking with O_M = 48.7 P (30.9 P suffices), so (JM) with O_M
maximised over ties survives there. The theorem and its corollary use the coupled run and are unaffected; |G| <= OPT + 1.5 W holds with a margin of 44 P.
Where the notes above say "(JM) with the coupled O_M: 0 violations", that was small instances only.

**Verifier bug fixed.** hit.py wrote a gap g as g zeros instead of g - 1; this caused the earlier failure to reproduce 12/5 (1.70) and spurious substring hits. Overlaps now agree with the engine on every pair (cmp.py), and
hit2.py reproduces 2.4 (2.512, 2.429 at P = 1000, 4000) and 2.375 (2.451, 2.406 at P = 800, 2000).

**(JM) with maximised O_M: no violation.** nf9.cpp takes O_M as the better of the coupled run and an own-block-first tie rule (a lower estimate of the maximum, so it over-reports violations).
28 hosts in open-class mode and 12 in plain mode, 100-110 s each: supremum exactly 0 over everything, reached outside the open class. Inside it (6.9 million evaluations) the best is -0.042 per unit host
(ABABBB, ABCBAB), and the best ratio is 1.83. In the earlier coupled-objective attack (52 runs, 40 million open-class evaluations) the best open-class ratio was 2.1 (BBBDD), so the open class and large ratios did not occur together.
Limits: at most 11 strings per block, hosts of 2-7 tokens, 4-block slopes; the search re-finds 7/3 and 9/4 in this time but not 12/5, so it is not exhaustive.


## Lean status
`SCS.FH.greedy_five_halves` (lean/Superstring/FiveHalves, no sorry, standard axioms) proves, for every greedy execution on a substring-free set and every common superstring H: if every cycle of the
MGREEDY cover for greedy's own edge order is B or has charge at most its closing overlap or its weight, then 2|g| <= 5|H|. The cycle-cover inequality is also proved (`cover_ineq`), so nothing outside is assumed.
`greedy_end_to_end` part 2 is the unconditional bound. Any one cut edge of a non-B cycle may be subtracted. The word argument in step (b) is the Monge inequality.
The proof of the inequality follows the published idea (as read from a summary), with changes to avoid libraries: minimal windows under a base-(|H|+1) key instead of Lyndon words, connectivity by one induction
on the key instead of deleting edges in order, and distinct primitive cycle words from minimality of the cover. Not formalized: everything after "What is left".

## The open class, third attempt: credits (2026-12-02; not closed)
**Target.** (SHARP) 2|G| <= OPT + sum_B (2 w_c + o_c) + sum_{other} (2 w_c + min(charge_c, w_c)), cover taken for greedy's own edge order.
It implies 5/2 for every execution: the right side is at most OPT + 2W + sum_B o_c + W_A, and sum_B o_c <= OPT + W_B, so it is at most 2 OPT + 3W. Unlike (JM) it is not refuted for the coupled cover.
Attack on hub-sharing blocks (nf10.cpp, core2.h): 12 hosts in open-class mode and 8 in plain mode, 70-80 s each, 4.7 million evaluations with an open cycle: supremum exactly 0 over everything, at most -0.40 in the open class (an artefact of the search space: see the fourth attempt).
Same limits as before (<= 11 strings per block, 4-block slopes).

**Credits.** Let the arrangement be a set of links between nodes, each node with at most one in-link and one out-link; *cycles of links are allowed*, self-links are not. A link X -> Y has a credit
0 <= c <= ov(X,Y). Psi = 2||N|| - sum of credits. Start: an optimal path. End: no links, Psi = 2|g|. Let v be the current overlap; credits between different nodes are <= v.
 - Merge X -> Y: links X -> q, p -> Y (credits c1, c2) become p -> q with credit max(0, c1 + c2 - v) (Monge). Change <= -v, unless a self-link is dropped; then <= 0. So most merges release slack v.
 - Entry: change <= 2 w_D - (v - o).
 - Split of f (overlap o <= v) in Q = Q1|Q2 by X -> Q2: X -> z becomes Q1 -> z with credit max(0, c + o - v). Change <= o - v <= 0, unless (alpha) z = Q, so Q1 would link to itself, or (beta) Q's out-link goes to X.
So splits cost something only when a self-link appears. (a), (b), (d) were re-derived by hand in this form; the Lean proof uses paths, not credits.

**One extra lap pays for all cuts made at once.** Suppose X_1..X_m take all arcs of D at the same moment, at overlap exactly the cut overlaps. The arcs' ends y_i have the phase of X_{i+1}'s old end, so linking y_i to
X_{i+1}'s old successor loses nothing, but may leave several components. Every component has a link whose overlap is a factor of D^inf. Adding one lap of D (forward distances w in total) makes the graph connected and Eulerian, so the
pieces can be joined in one path with total credit loss at most w. Total for D: w (strings) + w (lengths in the arrangement) + w (lap) = 3w, for any m. This needs all these links to have comparable overlap lengths.

**Exactly two cuts.** Let the entry be X0 -> b_1 and the split X -> b_2, o = o(f_2), y_2 the outer end of Q after entry.
 - If y_2 is still the outer end at the split, re-linking through D costs at most w in every case, alpha, beta or both: Q1 and X Q2 have ends of phases u_2 and u_1, and the two forward distances add up to w.
 - If y_2 has merged by a merge that dropped a self-link, Q has no in-link and no out-link left on those sides, so alpha and beta cost nothing until a later end-merge, which releases slack.
 - If y_2 has merged without a drop, that merge released slack >= v >= o, which pays alpha alone or beta alone.
 - NOT COVERED: alpha and beta together after such a merge (cost up to o beyond the slack). There the link p -> q' made by that merge has a factor of D^inf as overlap, and re-linking Q1 into it would cost at most w, but only if the overlap lengths are comparable;
   credits can have shrunk by then. Also not written out: the mirror-image entry and split, and the moves (c) and (e).
So this is a plan for m = 2, not a proof.

## The open class, fourth attempt: the remaining cases (2026-12-02; the credit plan fails)
**Closed by hand: the sub-case "NOT COVERED" above.** Notation there: A_1 = b_1..t_1, A_2 = b_2..t_2, cut edges f_1 = (t_2 -> b_1), f_2 = (t_1 -> b_2), o = o(f_2), entry at b_1. First t_2 -> Y at overlap u (links Q -> z credit c,
p -> Y credit c2, p != z, become p -> z), later X -> b_2 at v <= u with alpha (X -> Q, credit ca) and beta (Q -> X, credit cb <= v). Replace p -> z by p -> Q1 and Q1 -> z. Let d = |A_2| - o(f_2), so |A_1| - o(f_1) = w - d. By (T) through A_2,
ov(t_1,z) >= c - d. X -> s(Q) has credit ca, so t_1 has an overlap ca + o - v with s(Q); by (T) through A_1 t_2 has one of length ca + o - v - (w-d) <= u; since p and t_2 share the first c2 letters of Y, ov(p,s(Q)) >= c2 + (ca + o - v - (w-d)) - u.
Adding up, merge and split together cost at most o - v + cb - u + w <= w. No assumption on comparable lengths. (Algebra brute-forced: 242,760 parameter sets, maximum exactly w.) Condition: the link p -> z is untouched between the two moves.

**The mirror split is a real obstruction; the plan fails.** Entry X0 -> A -> (rest of D), then A's other end t -> X, while X -> X0 is a link of the arrangement. The node X0 A X drops that link; nothing in D repays it. Cost 2w + (cut overlap), not 3w. Checked on explicit strings
(gadget.py; 2 cuts, w = 2, all overlaps 12: excess over the ledger 2|G| <= ||N0|| + OPT(N0) + sum(2w + min(charge,w)) is 10, and 8 with OPT(N0 u S_D); N0 = paths of the cycles in B, S_D = strings of the other cycles).
So (SHARP) has no proof by this ledger, with or without S_D in the starting path. (SHARP) as a statement about strings is NOT refuted: these instances have isolated loops, hence starting slack. That gadget is not in the open class (charge = o_D), so 5/2 is proved there.

**In the open class the proved bound is tight at the step level.** gadget2.py: D = {s1,s2,s3}, X0 -> s2 -> X, s3 -> s1 made last, X -> X0 rejected; w = 6, 8, 12, 16. 2|G| = ||N0|| + OPT(N0) + 2w + charge exactly (excess 0). Hence also
2w + min(charge, max(o_D,w)) fails from N0, by 2, 3, 5, 7. In this shape the excess of charge over max(o_D,w) is at most about w/2, because s1 -> s3 must not beat the closing edge. With S_D in the start the same runs have excess -4 to -9.

**(SM), also FALSE.** The next candidate was 2|G| <= ||N0|| + OPT(N0 u S_D) + sum_{other D} (2 w_D + min(charge_D, max(o_D, w_D))), which would imply 5/2 for every execution (OPT(N0 u S_D) <= OPT + W_B).
Random and gadget-started searches (thm5, thm6) never exceeded -4 in the open class; a search started from the gadget2 instances (thm7.cpp, 500 s x 4 settings, about 2.8 million open evaluations) did: 32 open runs with positive excess, best +2. Example with m = 2, w = o_D = 6, charge 8:
{abcdefabc, bcdefabcde, defabcdef, defdfddfbcdefabcddefdfddfbcdefabc, defabcdedefdfddfedefabcdedefdfddf, fdaaaadc, dbeffaeeffabc, defffafd}, |G| = 99, W = 67, OPT = 85. The extra strings let an optimal path contain D's strings at no cost
(OPT(N0 u S_D) = OPT(N0)), and then 2|G| = ||N0|| + OPT(N0) + 2w + charge exactly. Confirmed by separate code (sm_check.py).

**Consequence.** Among bounds of the form 2|G| <= ||N0|| + OPT(N0 [u S_D]) + sum of a cost per cycle depending on (w, o, charge), the proved cost 2w + charge cannot be lowered to 2w + min(charge, max(o,w)) even for m = 2. No argument that treats the loops as single strings (nodes)
can prove 5/2 in the open class; it must use how the loops' own strings are hosted (the start: OPT(N0) <= OPT(S_B) + W_B being loose, or the cover inequality being loose, when an open cycle exists). Conversely, nothing here comes near 5/2: these runs have |G|/OPT about 1.2, because the loops are isolated.
Whether both can be tight together, i.e. whether 5/2 fails, is open in both directions; (SHARP) and (JM) with maximal O_M as statements about strings remain unrefuted.

**Many cuts do not add up (heuristic, checked on one instance).** The free ends and starts of D-phase that remain after the first cuts overlap each other up to a lap, so greedy merges them; only one pair per cycle can stay blocked. Four cuts, w = 4, overlaps 24 (gadget with two mirror splits): charge 72,
excess for min(charge, max(o_D,w)) is -1, i.e. the actual cost is about one overlap, not three.

**Attack with weightless cycles (nf11.cpp).** Earlier hub attacks could not represent a cycle of weight << overlap, so "at most -0.40 in the open class" was an artefact of the search space. nf11 adds filler strings (phases of one global run). 14 hosts x 4 settings x 40 s, 6.6 million evaluations with an open cycle (outputs in fl/), plus a 60 s calibration run on AABAB: J for (SHARP) has supremum exactly 0,
now also reached inside the open class (ABAB; AABAB in the calibration run; leading order, 4-block slopes, not checked on expanded strings; only through a harmless global light cycle, see the next section), never above. Best ratio 2.33, best open ratio 2.0 (2.2 in the calibration run). Only one global run is modelled, not a separate one per block.

## Hub attack with light cycles (2026-12-02; nf12.cpp, nf13.cpp + core3.h, chk12.py; no violation, nothing above 12/5)
Model: hub blocks of gap words as before, plus filler strings (phases of a run of small period; weight 0 to leading order). Runs may be common, a second common kind, or private to the block; a private run needs a host gap that no string contains closed. chk12.py expands instances to real strings and checks
containment in H, substring-freeness and the overlap of every merge against the engine: no mismatch on the eight instances tried (two of them private-cut ones from nf13), lower-order terms allowed for.
1. nf12, 25 hosts x 4 settings x 100 s, 181 million evaluations with an open cycle: supremum of (SHARP) exactly 0, best ratio exactly 2.4 (AABAB; the published 12/5 block: from saved seeds in three settings, without seeds in one). Every open-class instance with score 0 that was dumped uses a common run only:
 a tight instance plus one global light cycle, which is harmless. So "supremum 0 reached inside the open class" (also in the fourth attempt, nf11) does NOT say that open cycles can be tight per block.
2. nf13, private light cycles forced to be cut, 27 hosts x 4 settings x 60 s: 362 million evaluations with a private light cycle cut, 39 million with one in the open class. On every host the best (SHARP) score per block is at most -(one token), most often exactly minus the weight of one run
 (-1 token on 24 hosts, -2 on AABPP and A2BPP, -3 on A2P3P3, whose runs have weight 3). Best ratio 1.83, open 1.67. Observation, not proved: a private light cycle seems to cost the block at least its run length, since OPT must contain the run while W gains nothing.
 Weak point: the best instances found do not contain the mirror-split gadget working inside tightly hosted loops; they are a tight part and an unconnected light part. At most 11 strings per block, 4-block slopes. Cycles with w comparable to o are only covered through ordinary gap words.
