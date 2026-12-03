# Lean formalization: greedy shortest-superstring lower bounds

This uses plain Lean 4 (v4.36.0) with core only, no Mathlib, because the machine has too little free
memory to import Mathlib comfortably.

## What is proved

### Limiting bounds

| theorem | statement | file |
|---|---|---|
| `SCS.rho4_ge` | ρ₄ ≥ 23/12 | SmallK.lean |
| `SCS.rho5_ge` | ρ₅ ≥ 47/24 | SmallK.lean |
| `SCS.rho8_ge` | ρ₈ ≥ 37/18 (superseded by `rho8_ge'`) | LargeK.lean |
| `SCS.rho5_ge'` | ρ₅ ≥ 51/26 | NewBounds.lean |
| `SCS.rho8_ge'` | ρ₈ ≥ 25/12 | NewBounds.lean |
| `SCS.rho9_ge'` | ρ₉ ≥ 29/14 | NewBounds.lean |
| `SCS.rho_even_ge` | ρ_k ≥ (9k+2)/(4k+4) for even k ≥ 8 | LargeK.lean |
| `SCS.rho_odd_ge` | ρ_k ≥ (9k+5)/(4k+6) for odd k ≥ 9 | LargeK.lean |
| `SCS.C.rhoC_ge` | ρ_{2s+e} ≥ (9s+6e+1)/(4s+3e+2) for every s ≥ 4 and every e | LargeK.lean |
| `SCS.rho_gt_two` | ρ_k > 2 for every k ≥ 8 | LargeK.lean |

They follow from exact statements about the families, valid for every number of blocks r, t ≥ 1:

| theorem | strings | OPT (proved exactly) | greedy output |
|---|---|---|---|
| `SCS.theoremA` (k = 4) | 12r | 12r + 3 | 23r |
| `SCS.theoremB` (k = 5) | 24r | 24r + 4 | 47r |
| `SCS.k5n_exact` (k = 5) | 26r | 26r + 4 | 51r |
| `SCS.k8n_exact` (k = 8) | 12r | 12r + 7 | 25r |
| `SCS.k9n_exact` (k = 9) | 14r | 14r + 8 | 29r |
| `SCS.C.theoremC` (k = 2s+e) | (4s+3e+2)t | (4s+3e+2)t + k − 1 | (9s+6e+1)t + 1 |

Theorem C is proved for every e ≥ 0; PROOFS.md states it only for e ∈ {0, 1}.

### Single instances (Certificates.lean)

| theorem | statement | instance | check |
|---|---|---|---|
| `SCS.rho4_gt_seven_fourths` | 36 distinct strings of length 4, a greedy output `g` and a superstring `H` with `7·|H| < 4·|g|` (69 vs 39) | 3 blocks of the 23/12 construction | `decide +kernel` |
| `SCS.rho5_gt_nine_fifths` | 48 distinct strings of length 5, `9·|H| < 5·|g|` (94 vs 52) | 2 blocks of the 47/24 construction | `decide +kernel` |
| `SCS.rho8_gt_two` | 164 distinct strings of length 8, `2·|H| < |g|` (343 vs 171) | 9 Shibata blocks (s = 4) plus the tail pair | `decide +kernel` |

Axioms used everywhere: `propext`, `Classical.choice`, `Quot.sound` (printed by Tests.lean). There is
no `sorry` and no `native_decide`. A clean build takes about 30 s. Tests.lean has negative tests,
including `not_rhoGe`: the statement `RhoGe k (k+1) 1` is false, so `RhoGe` is not vacuous.

## Greedy ≤ 5/2 outside an open class (FiveHalves/)

Formalizes the argument of ../PROOF_52.md. About 4700 lines, core Lean only.

| theorem | content | file |
|---|---|---|
| `SCS.ov_monge`, `SCS.ov_tri` | Monge and triangle inequalities for the project's `ov`, for all strings | Overlap.lean |
| `SCS.FH.move_*` (Potential, Blocks, Blocks2, Entry) | every move (a)-(e), its mirror image, and entry of a cycle | |
| `SCS.FH.Run.Inv.cut_entered`, `cut_not_adj`, `outer`, `avail` | structural claims (1), (4), (5), (6) | Main.lean, Step.lean |
| `SCS.FH.Run.Inv.step` | one linking edge, all cases | Step.lean |
| `SCS.FH.Run.main` | `2|g| ≤ |σ| + Σ cost c` for every `Run` | Final.lean |
| `SCS.FH.Run.five_halves` | `2|g| ≤ 5 OPT` under explicit hypotheses | Corollary.lean |
| `SCS.FH.exRun` | a concrete `Run` on abc, bbab, abbcabb with one `B` cycle and one cycle cut twice | Corollary.lean |
| `SCS.FH.exists_run` | every `GreedyOutput S g` on a substring-free `S` gives a `Run` with `|g|` its path length | EndToEnd.lean |
| `SCS.FH.exists_cover` | the MGREEDY cover exists for any injective order | Scan.lean |
| `SCS.FH.Run.W_le` | the cover weighs at most any path through all strings (MGREEDY covers are minimum) | Cover.lean |
| `SCS.FH.exists_order` | a common superstring `H` gives an order of the strings of path length ≤ `|H|` | Order.lean |
| `SCS.FH.greedy_end_to_end` | the final statement, below | EndToEnd.lean |
| `SCS.FH.connected_count`, `count_level` | Rauzy-graph counting lemma, with minimal windows in place of Lyndon words | Rauzy.lean, Count.lean |
| `SCS.FH.unroll`, `arrange`, `Run.W_min` | cycles as periodic words; minimality of the cover gives primitive, pairwise distinct words | Unroll.lean, CoverIneq.lean |
| `SCS.FH.cover_ineq` | the cycle-cover inequality `Σ max(o_c - w_c, 0) ≤ |H|` (Theorem 3.1 of arXiv 2609.01365) | CoverIneq.lean |
| `SCS.FH.greedy_five_halves` | `2|g| ≤ 5|H|` when every cycle is `B` or `chargeOK`; no outside assumption | CoverIneq.lean |

**`greedy_end_to_end`.** Let `S` be substring-free, `GreedyOutput S g` and `IsSuperstring S H`. There is a run `R` (greedy's own order, and an MGREEDY cover for the same edge order) with:
1. `W ≤ |H|`;
2. `2|g| ≤ |H| + Σ cost c`, unconditionally;
3. `2|g| ≤ 5|H|` if `R.CoverIneq |H|` and every cycle is `B` (cut only at its last edge) or satisfies `chargeOK`.

Definitions to trust here: `SubstringFree` (EndToEnd.lean), `isB`, `R`, `cost`, `base`, `wt`, `closing`, `chargeOK`, `CoverIneq`, plus `GreedyOutput` and `IsSuperstring` above.

`greedy_five_halves` discharges `CoverIneq` by `cover_ineq`, so it has no hypothesis beyond the substring-free set, the execution, the superstring and the condition on the cycles.

Nothing is claimed for the open class (a cycle whose charge exceeds both its weight and its closing overlap).
Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.

## Definitions

These are what a reader has to trust. The first six are in Basic.lean, the rest in Runs.lean.

- `ov s t` is the proper suffix–prefix overlap. `ov_spec` proves that it is the largest `m` with
  `m < |s|`, `m < |t|`, and the length-`m` suffix of `s` a prefix of `t`.
- `merge s t = s ++ t.drop (ov s t)`.
- `IsMaxPair cur i j`: `i ≠ j` are positions in `cur`, and `ov cur[i] cur[j]` is at least the overlap
  of every ordered pair of distinct positions.
- `GreedyStep`: replace `cur[i]` and `cur[j]` by their merge, for any maximum pair. This allows all
  tie-breaking rules.
- `GreedyOutput S g`: the reflexive–transitive closure of `GreedyStep` leads from `S` to `[g]`.
- `IsSuperstring S H`: every `s ∈ S` is a contiguous sublist (`<:+:`) of `H`.
- `OptLen S n`: some common superstring of `S` has length `n`, and none is shorter.
- `Instance k S opt g`: `S` is a list of distinct strings of length `k` over `Nat`, `OptLen S opt`, and
  `GreedyOutput S g`.
- `RhoGe k p q` (ρ_k ≥ p/q): every rational u/v < p/q satisfies `u·opt < v·|g|` for some instance.
  `rhoGe_iff` restates it: any u/v that bounds `|g|/opt` on all instances is at least p/q.
- `RhoGt k p q` (ρ_k > p/q): one instance has `p·opt < q·|g|`.

The real number ρ_k itself is not defined (no reals without Mathlib). `RhoGe` says the same thing
through rationals.

Supporting lemmas:

- `Inv.step` (Monotone.lean): merging a pair whose overlap equals the current bound keeps the set
  substring-free and the bound valid, and the pair is a maximum pair. This is Lemma B(i) of
  ../PROOFS.md plus monotonicity of the maximum overlap.
- `greedy_of_levels`: the certificate checker built on it, used for the three single-instance theorems.
- `runTrace_sound`: a simpler checker that compares all pairs at every step. It is too
  memory-hungry for k = 8 (over 6 GB) and the final theorems do not use it.
- `infixB_sound`: the Boolean substring test is sound.
- `substringFree_of_nodup_length`: distinct equal-length strings form a substring-free set, which is
  the papers' standing assumption.

Lemmas behind the limiting bounds:

- `GreedyOutput.perm`: greedy does not depend on the listing order.
- `Local`: merges at one overlap level, valid inside any context, so blocks can be treated one by one.
- `local_windows`: Lemma D1 (stage 1). `superstring_length`: Lemma C. `hub_chain`: gluing of the tours.
- `C.T`: the three cycle words U, V, W of Theorem C are prefixes of one word `b z^e P y P`.
  `C.edge_inj` is §3.1 (distinctness), `C.edge_in_tour` is §3.2 (the tour used is hub·V·W·U),
  `C.table` is §3.3 (base overlaps), and `C.theoremC` is the run of §3.4.

## What is not formalized

- Upper bounds on ρ_k. All results here are lower bounds.
- The dense reduction lemma in general form, and Family A for general k (RESULTS.md §3–4).
- The tail-pair family (37t+10)/(18t+9) for general t. Only its t = 9 instance is checked.

## Reproduce

```bash
cd lean && lake build              # or: lake env lean Superstring/Certificates.lean
python3 gen_certs.py               # regenerates Superstring/Data.lean
python3 gen_new.py                 # regenerates Superstring/NewBounds.lean
```
