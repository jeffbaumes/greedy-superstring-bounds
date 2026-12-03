import Superstring.FiveHalves.Final
import Superstring.FiveHalves.Overlap
/-! # Real strings, the 5/2 corollary, and a concrete run -/
namespace SCS.FH

/-- The overlap system of a family of strings. -/
def ofStrings {ι β : Type} [DecidableEq β] (s : ι → List β) : OvSys ι where
  len i := (s i).length
  ov i j := (ov (s i) (s j) : Nat)
  nonneg _ _ := Int.natCast_nonneg _
  le_left i j := by have := ov_le_left (s i) (s j); omega
  le_right i j := by have := ov_le_right (s i) (s j); omega
  monge a b c d h1 h2 := by
    have := ov_monge (s a) (s b) (s c) (s d) (by omega) (by omega); omega
  tri p q r := by have := ov_tri (s p) (s q) (s r); omega

namespace Run
variable {α : Type} [DecidableEq α] (S : Run α)

/-- **5/2 corollary.** `OPT` is any number with the three listed properties: some order of the strings on `B` cycles has path length at
most `OPT`; the cycle weights sum to at most `OPT`; and `Σ max (o c - w c) 0 ≤ OPT` (the published cycle-cover inequality, an
ASSUMPTION here). `o c` is the closing overlap of `c`: for a `B` cycle it is its cut overlap. If every other cycle has
(cut overlaps) - (one cut overlap) at most `max (o c) (w c)`, then `2|g| ≤ 5 OPT`. -/
theorem five_halves (mx o : List α → Int) (OPT : Int)
    (hmx : ∀ c ∈ S.cycles, ¬ S.isB c → ∃ x y, S.R x y ∧ x ∈ c ∧ mx c = S.O.ov x y)
    {σ : List α} (hσ : σ.Perm S.Bs.flatten) (h1 : plen S.O σ ≤ OPT)
    (h2 : tl (wt S.O) S.cycles ≤ OPT)
    (h3 : tl (fun c => max (o c - wt S.O c) 0) S.cycles ≤ OPT)
    (hB : ∀ c ∈ S.cycles, S.isB c → base S c = 2 * wt S.O c + o c)
    (hA : ∀ c ∈ S.cycles, ¬ S.isB c → base S c - mx c - 2 * wt S.O c ≤ max (o c) (wt S.O c)) :
    2 * plen S.O S.g ≤ 5 * OPT := by
  have m := S.main mx hmx hσ
  have key : ∀ L : List (List α), (∀ c ∈ L, c ∈ S.cycles) →
      tl (S.cost mx) L ≤ 3 * tl (wt S.O) L + tl (fun c => max (o c - wt S.O c) 0) L := by
    intro L
    induction L with
    | nil => intro _; simp [tl]
    | cons c L ih =>
      intro h
      have i := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      have j : S.cost mx c ≤ 3 * wt S.O c + max (o c - wt S.O c) 0 := by
        by_cases hb : S.isB c
        · have := hB c (h c (by simp)) hb
          simp only [cost, hb, ite_true]; omega
        · have := hA c (h c (by simp)) hb
          simp only [cost, hb, ite_false]; omega
      simp only [tl, List.map_cons, List.sum_cons] at i ⊢; omega
  have k := key S.cycles (fun _ h => h)
  omega

end Run

/-! ## A concrete run: `abc`, `bbab`, `abbcabb`, greedy output `bbab → abbcabb → abc`. One cycle is `B`, the other is cut twice. -/
section Example
def exStr : Fin 3 → List Nat
  | 0 => [0, 1, 2]
  | 1 => [1, 1, 0, 1]
  | 2 => [0, 1, 1, 2, 0, 1, 1]
def exRank : Fin 3 → Fin 3 → Nat
  | 2, 2 => 0 | 1, 2 => 1 | 1, 0 => 2 | 2, 1 => 3 | 1, 1 => 4 | 2, 0 => 5 | 0, 1 => 6 | 0, 0 => 7 | 0, 2 => 8

def exG : List (Fin 3) := [1, 2, 0]
def exC : List (List (Fin 3)) := [[2], [1, 0]]

theorem exG12 : adjL exG 1 2 := Or.inl ⟨rfl, rfl⟩
theorem exG20 : adjL exG 2 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
theorem exM22 : ∃ c ∈ exC, cAdj c 2 2 := ⟨[2], by simp [exC], Or.inr ⟨rfl, rfl⟩⟩
theorem exM10 : ∃ c ∈ exC, cAdj c 1 0 := ⟨[1, 0], by simp [exC], Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
theorem exM01 : ∃ c ∈ exC, cAdj c 0 1 := ⟨[1, 0], by simp [exC], Or.inr ⟨rfl, rfl⟩⟩

def exRun : Run (Fin 3) where
  O := ofStrings exStr
  cycles := exC
  g := exG
  rank := exRank
  ne := by decide
  nodup := by decide
  perm := by decide
  all := by decide
  anti := by
    have h : ∀ x y z w : Fin 3, exRank x y ≤ exRank z w → ov (exStr z) (exStr w) ≤ ov (exStr x) (exStr y) := by decide
    intro x y z w hr
    have := h x y z w hr
    simp only [ofStrings]; omega
  inj := by decide
  greedy := by
    intro x y hn
    match x, y with
    | 0, 0 => exact Or.inr (Or.inr (.refl _))
    | 1, 1 => exact Or.inr (Or.inr (.refl _))
    | 2, 2 => exact Or.inr (Or.inr (.refl _))
    | 1, 2 => exact absurd exG12 hn
    | 2, 0 => exact absurd exG20 hn
    | 1, 0 => exact Or.inl ⟨2, exG12, by decide⟩
    | 2, 1 => exact Or.inr (Or.inr (.step exG12 (by decide) (.refl _)))
    | 0, 1 => exact Or.inr (Or.inr (.step exG12 (by decide) (.step exG20 (by decide) (.refl _))))
    | 0, 2 => exact Or.inr (Or.inl ⟨1, exG12, by decide⟩)
  mgreedy := by
    intro x y hn
    match x, y with
    | 2, 2 => exact absurd exM22 hn
    | 1, 0 => exact absurd exM10 hn
    | 0, 1 => exact absurd exM01 hn
    | 1, 2 => exact Or.inr ⟨2, exM22, by decide⟩
    | 2, 1 => exact Or.inl ⟨2, exM22, by decide⟩
    | 1, 1 => exact Or.inl ⟨0, exM10, by decide⟩
    | 2, 0 => exact Or.inl ⟨2, exM22, by decide⟩
    | 0, 0 => exact Or.inl ⟨1, exM01, by decide⟩
    | 0, 2 => exact Or.inr ⟨2, exM22, by decide⟩

/-- Its output has length 12, so the hypotheses of the main theorem are satisfiable on a run that TGREEDY cannot follow. -/
example : plen exRun.O exRun.g = 12 := by decide

end Example
end SCS.FH

#print axioms SCS.FH.Run.main
#print axioms SCS.FH.Run.five_halves
#print axioms SCS.FH.exRun
