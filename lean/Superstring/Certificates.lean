import Superstring.Monotone
import Superstring.Data

namespace SCS
open SCS.Data

/-- **ρ₄ > 7/4.** 36 strings of length 4; |g| = 69, |H| = 39 (3 blocks of the 23/12 construction).
OPT ≤ |H|, so greedy/OPT > 7/4 here. -/
theorem rho4_gt_seven_fourths :
    ∃ (S : List (List Nat)) (g H : List Nat),
      S.Nodup ∧ (∀ s ∈ S, s.length = 4) ∧ GreedyOutput S g ∧ IsSuperstring S H ∧
      7 * H.length < 4 * g.length := by
  have hnd : k4_S.Nodup := by decide +kernel
  have hlen : ∀ s ∈ k4_S, s.length = 4 := by decide +kernel
  refine ⟨k4_S, k4_g, k4_H, hnd, hlen, ?_,
    isSuperstring_of_check (by decide +kernel), by decide +kernel⟩
  exact greedy_of_levels (m := 3) (tr := k4_tr0) (out := k4_st0)
    (rest := [(1, k4_tr1, k4_st1), (0, k4_tr2, k4_st2)]) hnd hlen
    (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- **ρ₅ > 9/5.** 48 strings of length 5; |g| = 94, |H| = 52 (2 blocks of the 47/24 construction). -/
theorem rho5_gt_nine_fifths :
    ∃ (S : List (List Nat)) (g H : List Nat),
      S.Nodup ∧ (∀ s ∈ S, s.length = 5) ∧ GreedyOutput S g ∧ IsSuperstring S H ∧
      9 * H.length < 5 * g.length := by
  have hnd : k5_S.Nodup := by decide +kernel
  have hlen : ∀ s ∈ k5_S, s.length = 5 := by decide +kernel
  refine ⟨k5_S, k5_g, k5_H, hnd, hlen, ?_,
    isSuperstring_of_check (by decide +kernel), by decide +kernel⟩
  exact greedy_of_levels (m := 4) (tr := k5_tr0) (out := k5_st0)
    (rest := [(1, k5_tr1, k5_st1), (0, k5_tr2, k5_st2)]) hnd hlen
    (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- **ρ₈ > 2.** 164 strings of length 8; |g| = 343, |H| = 171 (9 Shibata blocks with s = 4 plus the
tail pair). -/
theorem rho8_gt_two :
    ∃ (S : List (List Nat)) (g H : List Nat),
      S.Nodup ∧ (∀ s ∈ S, s.length = 8) ∧ GreedyOutput S g ∧ IsSuperstring S H ∧
      2 * H.length < 1 * g.length := by
  have hnd : k8_S.Nodup := by decide +kernel
  have hlen : ∀ s ∈ k8_S, s.length = 8 := by decide +kernel
  refine ⟨k8_S, k8_g, k8_H, hnd, hlen, ?_,
    isSuperstring_of_check (by decide +kernel), by decide +kernel⟩
  exact greedy_of_levels (m := 7) (tr := k8_tr0) (out := k8_st0)
    (rest := [(1, k8_tr1, k8_st1), (0, k8_tr2, k8_st2)]) hnd hlen
    (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

end SCS
