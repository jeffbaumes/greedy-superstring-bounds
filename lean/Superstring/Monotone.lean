import Superstring.Basic

/-!
# The greedy invariant

Merging a maximum-overlap pair keeps the strings substring-free and never raises the maximum
overlap (Lemma 3 of Shibata, arXiv:2609.01365v1; Lemma B(i) of ../PROOFS.md). This justifies a
checker that does not recompare all pairs at every step.
-/

namespace SCS
section
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem getD_eq_getElem' [DecidableEq α] (l : List (List α)) (n : Nat) (h : n < l.length) :
    l.getD n [] = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem ov_suffix_prefix (s t : List α) : s.drop (s.length - ov s t) <+: t := by
  rcases (ov_spec s t).1 with h | h
  · simp [h]
  · exact h.2.2

theorem ov_le_left (s t : List α) : ov s t ≤ s.length := by
  rcases (ov_spec s t).1 with h | h <;> omega

theorem ov_le_right (s t : List α) : ov s t ≤ t.length := by
  rcases (ov_spec s t).1 with h | h <;> omega

/-- The overlap really is shared: the last `ov` letters of `s` are the first `ov` letters of `t`. -/
theorem drop_eq_take (s t : List α) : s.drop (s.length - ov s t) = t.take (ov s t) := by
  have h := List.prefix_iff_eq_take.1 (ov_suffix_prefix s t)
  have hl : (s.drop (s.length - ov s t)).length = ov s t := by
    have := ov_le_left s t
    simp only [List.length_drop]; omega
  rw [hl] at h; exact h

/-- `merge X Y` starts with `X` … -/
theorem prefix_merge (X Y : List α) : X <+: merge X Y := List.prefix_append _ _

/-- … and ends with `Y`. -/
theorem merge_eq (X Y : List α) : merge X Y = X.take (X.length - ov X Y) ++ Y := by
  have h := drop_eq_take X Y
  calc merge X Y
      = (X.take (X.length - ov X Y) ++ X.drop (X.length - ov X Y)) ++ Y.drop (ov X Y) := by
        rw [List.take_append_drop]; rfl
    _ = X.take (X.length - ov X Y) ++ Y := by
        rw [h, List.append_assoc, List.take_append_drop]

theorem suffix_merge (X Y : List α) : Y <:+ merge X Y := by
  rw [merge_eq]; exact List.suffix_append _ _

/-- If `Y` is not inside `A`, overlaps from `merge X Y` into `A` are overlaps from `Y`. -/
theorem ov_merge_left_le {X Y A : List α} (hYA : ¬ Y <:+: A) : ov (merge X Y) A ≤ ov Y A := by
  rcases (ov_spec (merge X Y) A).1 with h | ⟨h1, h2, h3⟩
  · omega
  · have hsuf : (merge X Y).drop ((merge X Y).length - ov (merge X Y) A) <:+ merge X Y :=
      List.drop_suffix _ _
    have hlen : ((merge X Y).drop ((merge X Y).length - ov (merge X Y) A)).length
        = ov (merge X Y) A := by simp only [List.length_drop]; omega
    by_cases hlt : ov (merge X Y) A < Y.length
    · by_cases h0 : ov (merge X Y) A = 0
      · omega
      · have hs : (merge X Y).drop ((merge X Y).length - ov (merge X Y) A) <:+ Y :=
          List.suffix_of_suffix_length_le hsuf (suffix_merge X Y) (by omega)
        have he := List.suffix_iff_eq_drop.1 hs
        rw [hlen] at he
        exact (ov_spec Y A).2 _ (by omega) hlt h2 (he ▸ h3)
    · exfalso
      have hs : Y <:+ (merge X Y).drop ((merge X Y).length - ov (merge X Y) A) :=
        List.suffix_of_suffix_length_le (suffix_merge X Y) hsuf (by omega)
      exact hYA (hs.isInfix.trans h3.isInfix)

/-- Symmetric statement for overlaps into `merge X Y`. -/
theorem ov_merge_right_le {X Y A : List α} (hXA : ¬ X <:+: A) : ov A (merge X Y) ≤ ov A X := by
  rcases (ov_spec A (merge X Y)).1 with h | ⟨h1, h2, h3⟩
  · omega
  · have hlen : (A.drop (A.length - ov A (merge X Y))).length = ov A (merge X Y) := by
      simp only [List.length_drop]; omega
    by_cases hlt : ov A (merge X Y) < X.length
    · by_cases h0 : ov A (merge X Y) = 0
      · omega
      · have hp : A.drop (A.length - ov A (merge X Y)) <+: X :=
          List.prefix_of_prefix_length_le h3 (prefix_merge X Y) (by omega)
        exact (ov_spec A X).2 _ (by omega) h1 hlt hp
    · exfalso
      have hp : X <+: A.drop (A.length - ov A (merge X Y)) :=
        List.prefix_of_prefix_length_le (prefix_merge X Y) h3 (by omega)
      exact hXA (hp.isInfix.trans (List.drop_suffix _ _).isInfix)

/-- No other string becomes a substring of the merge of a maximum-overlap pair. -/
theorem not_infix_merge {X Y A : List α} (hAX : ¬ A <:+: X) (hAY : ¬ A <:+: Y) (hXA : ¬ X <:+: A)
    (hmax : ov X A ≤ ov X Y) : ¬ A <:+: merge X Y := by
  rintro ⟨p, e, hpe⟩
  have hpA : p ++ A <+: merge X Y := ⟨e, hpe⟩
  have hAe : A ++ e <:+ merge X Y := ⟨p, by rw [← List.append_assoc]; exact hpe⟩
  have hlm : (merge X Y).length = X.length - ov X Y + Y.length := by
    rw [merge_eq, List.length_append, List.length_take]; omega
  have hle : p.length + A.length + e.length = (merge X Y).length := by
    rw [← hpe]; simp only [List.length_append]
  by_cases h1 : p.length + A.length ≤ X.length
  · have : p ++ A <+: X :=
      List.prefix_of_prefix_length_le hpA (prefix_merge X Y) (by simp only [List.length_append]; omega)
    exact hAX ((List.suffix_append p A).isInfix.trans this.isInfix)
  · by_cases h2 : X.length - ov X Y ≤ p.length
    · have : A ++ e <:+ Y :=
        List.suffix_of_suffix_length_le hAe (suffix_merge X Y)
          (by simp only [List.length_append]; omega)
      exact hAY ((List.prefix_append A e).isInfix.trans this.isInfix)
    · -- `A` starts strictly inside `X` before the overlap and ends after `X`
      have hX : X <+: p ++ A :=
        List.prefix_of_prefix_length_le (prefix_merge X Y) hpA
          (by simp only [List.length_append]; omega)
      have hdrop : X.drop p.length <+: A := by
        obtain ⟨r, hr⟩ := hX
        refine ⟨r, ?_⟩
        have := congrArg (List.drop p.length) hr
        rw [List.drop_append_of_le_length (by omega)] at this
        simpa using this
      by_cases hp0 : p.length = 0
      · rw [hp0, List.drop_zero] at hdrop
        exact hXA hdrop.isInfix
      · have hb := (ov_spec X A).2 (X.length - p.length) (by omega) (by omega) (by omega)
          (by rw [show X.length - (X.length - p.length) = p.length by omega]; exact hdrop)
        omega

/-- The pairwise relation maintained: neither string is inside the other, and both overlaps are at
most `m`. -/
def Rel (m : Nat) (s t : List α) : Prop :=
  ¬ s <:+: t ∧ ¬ t <:+: s ∧ ov s t ≤ m ∧ ov t s ≤ m

omit [DecidableEq α] in
theorem Rel.symm' [DecidableEq α] {m : Nat} {s t : List α} (h : Rel m s t) : Rel m t s :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

def Inv (m : Nat) (cur : List (List α)) : Prop := cur.Pairwise (Rel m)

theorem Inv.rel {m : Nat} {cur : List (List α)} (h : Inv m cur) {a b : Nat}
    (ha : a < cur.length) (hb : b < cur.length) (hab : a ≠ b) :
    Rel m (cur.getD a []) (cur.getD b []) := by
  have hp := List.pairwise_iff_getElem.1 h
  rw [getD_eq_getElem' _ _ ha, getD_eq_getElem' _ _ hb]
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact hp a b ha hb hlt
  · exact (hp b a hb ha hgt).symm'

omit [DecidableEq α] in
theorem eraseTwo_sublist [DecidableEq α] (cur : List (List α)) (i j : Nat) :
    (eraseTwo cur i j).Sublist cur :=
  (List.eraseIdx_sublist _ _).trans (List.eraseIdx_sublist _ _)

omit [DecidableEq α] in
/-- Every string that survives `eraseTwo` sits at a third position. -/
theorem mem_eraseTwo [DecidableEq α] {cur : List (List α)} {i j : Nat}
    (hi : i < cur.length) (hj : j < cur.length) (hij : i ≠ j)
    {A : List α} (hA : A ∈ eraseTwo cur i j) :
    ∃ k, k < cur.length ∧ k ≠ i ∧ k ≠ j ∧ cur.getD k [] = A := by
  unfold eraseTwo at hA
  obtain ⟨k, hk, hkA⟩ := List.mem_iff_getElem.1 hA
  rw [List.getElem_eraseIdx] at hkA
  have hlen1 : (cur.eraseIdx (max i j)).length = cur.length - 1 := by
    rw [List.length_eraseIdx]; split <;> omega
  have hk' : k < cur.length - 2 := by
    rw [List.length_eraseIdx] at hk; split at hk <;> omega
  split at hkA
  · rename_i h1
    rw [List.getElem_eraseIdx] at hkA
    split at hkA
    · refine ⟨k, by omega, by omega, by omega, ?_⟩
      rw [getD_eq_getElem' _ _ (by omega)]; exact hkA
    · omega
  · rename_i h1
    rw [List.getElem_eraseIdx] at hkA
    split at hkA
    · refine ⟨k + 1, by omega, by omega, by omega, ?_⟩
      rw [getD_eq_getElem' _ _ (by omega)]; exact hkA
    · refine ⟨k + 1 + 1, by omega, by omega, by omega, ?_⟩
      rw [getD_eq_getElem' _ _ (by omega)]; exact hkA

/-- **The invariant is preserved** by merging a pair whose overlap equals the bound `m`, and such a
pair is a maximum pair. -/
theorem Inv.step {m : Nat} {cur : List (List α)} (h : Inv m cur) {i j : Nat}
    (hi : i < cur.length) (hj : j < cur.length) (hij : i ≠ j)
    (hov : ov (cur.getD i []) (cur.getD j []) = m) :
    IsMaxPair cur i j ∧
    Inv m (merge (cur.getD i []) (cur.getD j []) :: eraseTwo cur i j) := by
  refine ⟨⟨hi, hj, hij, fun a ha b hb hab => ?_⟩, ?_⟩
  · rw [hov]; exact (h.rel ha hb hab).2.2.1
  · refine List.pairwise_cons.2 ⟨fun A hA => ?_, h.sublist (eraseTwo_sublist cur i j)⟩
    obtain ⟨k, hk, hki, hkj, rfl⟩ := mem_eraseTwo hi hj hij hA
    obtain ⟨x1, x2, x3, x4⟩ := h.rel hi hk (Ne.symm hki)
    obtain ⟨y1, y2, y3, y4⟩ := h.rel hj hk (Ne.symm hkj)
    refine ⟨fun hz => x1 ((prefix_merge _ _).isInfix.trans hz), ?_, ?_, ?_⟩
    · exact not_infix_merge x2 y2 x1 (by omega)
    · exact Nat.le_trans (ov_merge_left_le y1) y3
    · exact Nat.le_trans (ov_merge_right_le x1) x4

/-- Distinct strings of common length `k` satisfy the invariant with bound `k - 1`. -/
theorem Inv.init {S : List (List α)} {k : Nat} (hnd : S.Nodup) (hlen : ∀ s ∈ S, s.length = k) :
    Inv (k - 1) S := by
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro s t hs ht hne
  have hls := hlen s hs
  have hlt := hlen t ht
  refine ⟨fun h => hne (substringFree_of_nodup_length hlen hs ht h),
    fun h => hne (substringFree_of_nodup_length hlen ht hs h).symm, ?_, ?_⟩
  · rcases (ov_spec s t).1 with h | h <;> omega
  · rcases (ov_spec t s).1 with h | h <;> omega

/-- All pairwise overlaps are at most `m` (decidable; used when the overlap level drops). -/
def ovLE (m : Nat) (cur : List (List α)) : Prop := cur.Pairwise fun s t => ov s t ≤ m ∧ ov t s ≤ m

instance (m : Nat) (cur : List (List α)) : Decidable (ovLE m cur) := by unfold ovLE; infer_instance

theorem Inv.lower {m m' : Nat} {cur : List (List α)} (h : Inv m cur) (hle : ovLE m' cur) :
    Inv m' cur :=
  List.Pairwise.imp₂ (fun _ _ r q => ⟨r.1, r.2.1, q.1, q.2⟩) h hle

/-- Perform merges that all have overlap exactly `m`. -/
def runLevel (m : Nat) : List (List α) → List (Nat × Nat) → Option (List (List α))
  | cur, [] => some cur
  | cur, (i, j) :: tr =>
      if i < cur.length ∧ j < cur.length ∧ i ≠ j ∧ ov (cur.getD i []) (cur.getD j []) = m then
        runLevel m (merge (cur.getD i []) (cur.getD j []) :: eraseTwo cur i j) tr
      else none

theorem runLevel_sound {m : Nat} (tr : List (Nat × Nat)) :
    ∀ (cur out : List (List α)), Inv m cur → runLevel m cur tr = some out →
      Inv m out ∧ ∀ g, GreedyOutput out g → GreedyOutput cur g := by
  induction tr with
  | nil =>
    intro cur out h he
    simp only [runLevel, Option.some.injEq] at he
    subst he; exact ⟨h, fun _ hg => hg⟩
  | cons p tr ih =>
    intro cur out h he
    obtain ⟨i, j⟩ := p
    simp only [runLevel] at he
    split at he
    · rename_i hc
      obtain ⟨hmax, hinv⟩ := h.step hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      obtain ⟨ho, hg⟩ := ih _ _ hinv he
      exact ⟨ho, fun g hgo => .step (.mk cur i j hmax) (hg g hgo)⟩
    · simp at he

/-- Greedy execution given as a list of levels `(m, trace, state reached)`. At each level all
overlaps are first checked to be at most `m`; then every merge has overlap exactly `m`. -/
def checkLevels : List (List α) → List (Nat × List (Nat × Nat) × List (List α)) → List α → Prop
  | cur, [], g => cur = [g]
  | cur, (m, tr, out) :: rest, g => ovLE m cur ∧ runLevel m cur tr = some out ∧ checkLevels out rest g

theorem checkLevels_sound : ∀ (lv : List (Nat × List (Nat × Nat) × List (List α)))
    (m : Nat) (cur : List (List α)) (g : List α), Inv m cur → checkLevels cur lv g →
    GreedyOutput cur g
  | [], _, cur, g, _, hc => by
      simp only [checkLevels] at hc; subst hc; exact .refl _
  | (m', tr, out) :: rest, m, cur, g, h, hc => by
      obtain ⟨hle, hrun, hrest⟩ := hc
      obtain ⟨ho, hg⟩ := runLevel_sound tr cur out (h.lower hle) hrun
      exact hg g (checkLevels_sound rest m' out g ho hrest)

/-- Whole-run certificate for distinct strings of length `m + 1`. The first level uses the bound
`m`, which holds automatically, so no pairwise comparison is needed there. -/
theorem greedy_of_levels {S out : List (List α)} {g : List α} {m : Nat} {tr : List (Nat × Nat)}
    {rest : List (Nat × List (Nat × Nat) × List (List α))}
    (hnd : S.Nodup) (hlen : ∀ s ∈ S, s.length = m + 1)
    (h1 : runLevel m S tr = some out) (h2 : checkLevels out rest g) : GreedyOutput S g := by
  have hi : Inv m S := Inv.init (k := m + 1) hnd hlen
  obtain ⟨ho, hg⟩ := runLevel_sound tr S out hi h1
  exact hg g (checkLevels_sound rest m out g ho h2)

end
end SCS
