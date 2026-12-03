# Greedy SCS worst case — working notes

## Literature state (checked 2026-12-01)

- **Greedy conjecture is FALSE.** Chukhin, Gajjala, Harviainen, Kulikov, Mihajlin, Shibata, Smal,
  "The Greedy Superstring Conjecture Is False", arXiv:2609.01365 v2 (Nov 2026):
  binary instances with greedy/OPT -> 12/5; greedy <= 3 (via O <= OPT + W, tight constant);
  MGREEDY exactly 3; TGREEDY <= 5/2; SCS 7/3-approx. (v1, Shibata alone: 9/4.)
- ECCC TR26-157 (Chukhin, Kulikov, Mihajlin, Smal): tight cycle-cover inequality, greedy <= 3, SCS 7/3.
- Fixed length k (rho_k = worst greedy/OPT over inputs in Sigma^k), arXiv:2608.20018:
  - rho_2 = 3/2, rho_3 = 9/5 (exact), rho_k >= 2 for k >= 6 (two dBG cycles of lengths k, k-3 sharing
    a vertex; all blocks share a common vertex). Disproves Cazaux–Rivals rho_k = 2 - 1/k.
  - Open: 7/4 <= rho_4 <= 5/2, 9/5 <= rho_5 <= 3, 2 <= rho_k <= 3 (k >= 6).
- So overall: 12/5 <= greedy ratio <= 3.

## Basic identities (strings of length k, d = k-1)

- |g| = n + sum_{j=1}^{d} kappa_j, kappa_j = #strings left after the overlap-j phase.
- Merged strings: ov(<t1..ta>, <t'1..t'b>) = ov(t_a, t'_1)  (greedy keeps substring-freeness).

## Reduction for dense instances (new, this session)

S = edge set of a connected Eulerian subgraph of the order-d de Bruijn graph (d=k-1). Then OPT = n + d.
After greedy's overlap-d phase, each vertex has (#trails starting) = (#trails ending) <= 1, and if 1 it
is the same closed trail. So greedy may realize ANY decomposition of S into closed walks with pairwise
distinct base vertices, and after that phase the merged strings overlap exactly as their base vertices
do. Hence  |greedy| = n + G(V),  V = set of base vertices (strings of length d), G = greedy on V.
Define deficit D = n - G(V) = sum_T (len(T) - d) + Ov  (Ov = total overlap greedy takes on V).
Ratio of r blocks with deficit D_b and n_b edges each -> 2 - D_b/n_b.
  * a "connector" cycle of length d+1 through a hub costs +1;
  * a d-cycle with clean base is neutral (0);
  * a short cycle of length p<d (vertex with period p) gains d-p minus its base-overlap cost.

## New lower bounds (verified with verify.py / constructions.py)

- family_A(k): connector x.c (c = hub of d common letters, no two adjacent equal) + d-1 hosted
  d-cycles x.(c minus c_j). All bases x-first, no overlaps. n_b = d^2+1, D_b = 1:
  rho_k >= (2d^2+1)/(d^2+1):  k=3: 9/5 (= known tight value), k=4: 19/10, k=5: 33/17.
- k4_plus: family_A(4) with hub aba + 2-cycle (xa) at vertex axa, base xax (costs 1, gains 1).
  n_b = 12, D_b = 1  =>  rho_4 >= 23/12 ~ 1.9167   (previous best 7/4).
- k5_plus: hub abac, connector xabac, 3-cycle (acx) based xacx (gain 1, cost 1), 4-cycles
  [xabc],[xbac],[xacc],[xaac].  n_b = 24, D_b = 1  =>  rho_5 >= 47/24 ~ 1.9583 (previous best 9/5).

## Shibata v1 (arXiv:2609.01365v1) fixed-length result — checked, and extended

- v1 (Shibata alone) proves rho_k >= (9k+2)/(4k+4) for even k >= 10 with a DENSE instance:
  per block a connector cycle U (length k) + short cycles V (period s) and W (period s+2), k = 2s.
  Deficit view: gains (s-1) + (s-3), connector cost 1, Ov = (s-3) + 1  =>  D = 3 - s < 0.
  Key trick: the three potential overlaps of length s-3 (V'->U', V'->W', W'->U') share ends, so
  greedy can take only one of them.  v2 dropped this result (v2 only claims rho_k >= 2, k >= 6).
  Verified with shibata_v1.py: greedy follows the planned run and gives t(9s+1)+1 exactly.
- NEW: works for k = 8 too (s = 4): rho_8 >= 37/18 ~ 2.056.
- NEW (padded.py): replace the private letter b by b.z^e (z common). Periods grow by e, gains and
  overlap costs unchanged, so D = 3 - s with n_b = 4s+3e+2.  Odd k = 2s+1 (e=1):
      rho_k >= (9s+7)/(4s+5) = (9k+5)/(4k+6):  k=9: 43/21, k=11: 52/25, k=13: 61/29.
  Verified for s = 4,5,6, t = 4,8 (greedy per block exactly 2 n_b + s - 3).
  => rho_k > 2 for EVERY k >= 8.  (k = 6,7 give exactly 2 with this family.)

## Reading of the 12/5 construction (for the next attack)
Gap words [L | g1..gn | R] with pads ~ P and gaps ~ P behave like strings "* g1..gn *" whose end
letters are wildcards. An overlap is (#shared gaps) + (#pads that fit), measured in units of P. The
O(r) offsets in the pads and gaps decide which pads fit and how ties break. In this reading the 12/5
instance is dense at the token level (n = 4 gaps):
  X: pMp->MpM, Y: MpM->pMp (a 2-cycle), U: MMp->MpM, V: MpM->pMM. Z = MMp is a "vertex string" that
  sits for free over the break V_i -> U_{i+1}.
  OPT per index: 4 edges + 1 break = 5. Greedy: A = XY (closed 2-cycle), C = (UV)Z, A->C pads only: 12.
Published sequence 9/4, 7/3, 19/8, 12/5 = (5n+4)/(2n+2) for n = 1..4  ->  conjecturally 5/2.
Naively lengthening Z breaks it: Z's alternating suffix overlaps A's prefix (C->A > A->C).
