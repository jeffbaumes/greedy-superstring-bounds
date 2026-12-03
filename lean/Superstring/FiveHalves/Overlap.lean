import Superstring.Monotone
/-!
# Two inequalities for proper overlaps

`ov_monge`: if `ov a b` is at least `ov a d` and `ov c b`, then `ov a d + ov c b ≤ ov a b + ov c d`.
`ov_tri`: `ov p s + ov s q ≤ ov p q + |s|`. Neither needs a substring-free set; arguments may coincide.
-/
namespace SCS
variable {α : Type} [DecidableEq α]

theorem ov_lt_left {s t : List α} (h : 0 < ov s t) : ov s t < s.length := by
  rcases (ov_spec s t).1 with h0 | h1
  · omega
  · exact h1.1

theorem ov_lt_right {s t : List α} (h : 0 < ov s t) : ov s t < t.length := by
  rcases (ov_spec s t).1 with h0 | h1
  · omega
  · exact h1.2.1

/-- A nonempty common suffix/prefix that is proper on both sides is at most the overlap. -/
theorem le_ov {s t x : List α} (h0 : 0 < x.length) (hs : x.length < s.length)
    (ht : x.length < t.length) (h1 : x <:+ s) (h2 : x <+: t) : x.length ≤ ov s t := by
  refine (ov_spec s t).2 x.length h0 hs ht ?_
  rw [← List.suffix_iff_eq_drop.mp h1]; exact h2

theorem take_ov_suffix (s t : List α) : t.take (ov s t) <:+ s := by
  rw [← drop_eq_take]; exact List.drop_suffix _ _

theorem ov_monge (a b c d : List α) (h1 : ov a d ≤ ov a b) (h2 : ov c b ≤ ov a b) :
    ov a d + ov c b ≤ ov a b + ov c d := by
  by_cases hk : ov a d + ov c b ≤ ov a b
  · omega
  have hb : ov a b ≤ b.length := ov_le_right a b
  have hd : ov a d ≤ d.length := ov_le_right a d
  -- `d.take k` is the suffix of length `k` of `b.take v`
  have hsuf : d.take (ov a d) = (b.take (ov a b)).drop (ov a b - ov a d) := by
    have s1 := take_ov_suffix a b
    have s2 := take_ov_suffix a d
    have s3 : d.take (ov a d) <:+ b.take (ov a b) := by
      refine List.suffix_of_suffix_length_le s2 s1 ?_
      simp only [List.length_take]; omega
    have := List.suffix_iff_eq_drop.mp s3
    rw [this]; congr 1
    simp only [List.length_take]; omega
  let x := (b.take (ov c b)).drop (ov a b - ov a d)
  have hxlen : x.length = ov c b - (ov a b - ov a d) := by
    simp only [x, List.length_drop, List.length_take]; omega
  have hx1 : x <:+ c := (List.drop_suffix _ _).trans (take_ov_suffix c b)
  have hx2 : x <+: d := by
    have e : x = (d.take (ov a d)).take (ov c b - (ov a b - ov a d)) := by
      rw [hsuf]
      simp only [x]
      rw [List.take_drop, List.take_take]
      congr 2; omega
    rw [e]
    exact (List.take_prefix _ _).trans (List.take_prefix _ _)
  have hc : ov c b < c.length := ov_lt_left (by omega)
  have hd' : ov a d < d.length := ov_lt_right (by omega)
  have := le_ov (s := c) (t := d) (x := x) (by omega) (by omega) (by omega) hx1 hx2
  omega

theorem ov_tri (p s q : List α) : ov p s + ov s q ≤ ov p q + s.length := by
  by_cases hk : ov p s + ov s q ≤ s.length
  · omega
  have hs1 : ov p s ≤ s.length := ov_le_right p s
  have hs2 : ov s q ≤ s.length := ov_le_left s q
  let x := (s.take (ov p s)).drop (s.length - ov s q)
  have hxlen : x.length = ov p s - (s.length - ov s q) := by
    simp only [x, List.length_drop, List.length_take]; omega
  have hx1 : x <:+ p := (List.drop_suffix _ _).trans (take_ov_suffix p s)
  have hx2 : x <+: q := by
    have e : x = (q.take (ov s q)).take (ov p s - (s.length - ov s q)) := by
      rw [← drop_eq_take]
      simp only [x]
      rw [List.take_drop]
      congr 2; omega
    rw [e]
    exact (List.take_prefix _ _).trans (List.take_prefix _ _)
  have h1 : ov p s < p.length := ov_lt_left (by omega)
  have h2 : ov s q < q.length := ov_lt_right (by omega)
  have := le_ov (s := p) (t := q) (x := x) (by omega) (by omega) (by omega) hx1 hx2
  omega

end SCS
