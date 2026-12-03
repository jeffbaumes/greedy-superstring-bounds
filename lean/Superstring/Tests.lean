import Superstring.Certificates
import Superstring.SmallK
import Superstring.LargeK
import Superstring.NewBounds
/-! Negative tests: the checkers reject bad certificates. -/
open SCS SCS.Data
-- wrong first merge (overlap is not 7)
example : runLevel 7 k8_S [(0, 2)] = none := by decide +kernel
-- overlaps of length 1 are still available after stage 1
example : ¬ ovLE 0 k8_st0 := by decide +kernel
-- a pair that is not of maximum overlap is not a legal greedy step
example : ¬ IsMaxPair [[1,2,3],[2,3,4],[4,5,6]] 1 2 := by decide +kernel
example : IsMaxPair [[1,2,3],[2,3,4],[4,5,6]] 0 1 := by decide +kernel
-- `ov` is a proper overlap
example : ov [1,2,1,2,1] [2,1,3] = 2 ∧ ov [1,2,1] [1,2,1] = 1 := by decide +kernel

/-! ### The statement `RhoGe` is not vacuous

Greedy never outputs more than the total input length, and OPT is at least the number of strings, so
`ρ_k ≥ k + 1` is false. -/

theorem greedy_length_le {S : List (List Nat)} {g : List Nat} (h : GreedyOutput S g) :
    g.length ≤ S.flatten.length := by
  suffices ∀ {a b : List (List Nat)}, Reaches GreedyStep a b → b.flatten.length ≤ a.flatten.length by
    simpa using this h
  intro a b h
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih =>
    refine Nat.le_trans ih ?_
    cases hs with
    | mk i j hm =>
      rename_i c _
      have hp := (perm_eraseTwo hm.1 hm.2.1 hm.2.2.1).flatten.length_eq
      rw [hp]
      simp only [List.flatten_cons, List.length_append, merge, List.length_drop]
      omega

theorem not_rhoGe (k : Nat) : ¬ RhoGe (k + 1) (k + 2) 1 := by
  intro h
  obtain ⟨S, opt, g, hI, hg⟩ := h (k + 1) 1 (by omega)
  have h1 := greedy_length_le hI.greedy
  have h2 : S.flatten.length = (k + 1) * S.length := by
    have : ∀ L : List (List Nat), (∀ s ∈ L, s.length = k + 1) →
        L.flatten.length = (k + 1) * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons x L ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        rw [ih fun s hs => hL s (by simp [hs]), hL x (by simp), Nat.mul_succ, Nat.add_comm]
    exact this S hI.length
  have h3 : S.length ≤ opt := by
    obtain ⟨⟨H, hH, hl⟩, -⟩ := hI.opt
    by_cases hne : S = []
    · simp [hne]
    · have := superstring_length hne hI.nodup hI.length hH
      omega
  have := Nat.mul_le_mul_left (k + 1) h3
  omega

/-! ### The parametric instance agrees with the hand-written one for `k = 8` -/

-- closed walks `bxaxyxaxbxaxyxa`, `axbxaxbxaxb`, `bxaxyxbxaxyxb` of PROOF_k8.md, with `b = 4`
example : C.walk 4 0 4 .U = [4,0,2,0,1,0,2,0,4,0,2,0,1,0,2] := by decide +kernel
example : C.walk 4 0 4 .V = [2,0,4,0,2,0,4,0,2,0,4] := by decide +kernel
example : C.walk 4 0 4 .W = [4,0,2,0,1,0,4,0,2,0,1,0,4] := by decide +kernel
-- the hub `xaxyxax`
example : C.hub 4 0 = [0,2,0,1,0,2,0] := by decide +kernel
-- a padded (odd `k`) walk, `k = 9`: `V = xax b z`, base `a x b z x a x b`
example : C.walk 4 1 4 .V = [2,0,4,3,0,2,0,4,3,0,2,0,4] := by decide +kernel

/-! ### Axioms -/

#print axioms theoremA
#print axioms theoremB
#print axioms C.theoremC
#print axioms rho4_ge
#print axioms rho5_ge
#print axioms rho8_ge
#print axioms rho_even_ge
#print axioms rho_odd_ge
#print axioms rho_gt_two
#print axioms rhoGe_iff
#print axioms rho4_gt_seven_fourths
#print axioms rho5_gt_nine_fifths
#print axioms rho8_gt_two
#print axioms k5n_exact
#print axioms k8n_exact
#print axioms k9n_exact
#print axioms rho5_ge'
#print axioms rho8_ge'
#print axioms rho9_ge'
