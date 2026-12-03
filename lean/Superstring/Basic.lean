/-!
# Greedy shortest common superstring: definitions and certificate checkers

Plain Lean 4 (core only, no Mathlib).

* `ov s t`: length of the longest `q` with `s = p ++ q`, `t = q ++ r`, with `p` and `r` nonempty
  (proper suffix–prefix overlap). The specification is proved in `ov_spec`.
* `merge s t = s ++ t.drop (ov s t)`.
* `GreedyStep`: one step of the greedy algorithm on the current list of strings. It merges an
  ordered pair of distinct positions `(i, j)` whose overlap is maximum among all ordered pairs of
  distinct positions. Ties may be broken arbitrarily: any maximum pair is allowed.
* `GreedyOutput S g`: some execution of the greedy algorithm started at `S` ends with the single
  string `g`.
* `runTrace`: a checker that replays a list of chosen index pairs. `runTrace_sound` shows that a
  successful replay is a genuine greedy execution.
-/

namespace SCS

section Defs
variable {α : Type} [DecidableEq α]

/-- Scan the candidate suffixes `u`, longest first. Return the length of the first one that is a
prefix of `t` and strictly shorter than `t`. -/
def ovGo (t : List α) : List α → Nat
  | [] => 0
  | u@(_ :: us) => if u.isPrefixOf t && decide (u.length < t.length) then u.length else ovGo t us

/-- Proper overlap: the candidates are the proper suffixes of `s`, namely `s.tail` and its
suffixes. -/
def ov (s t : List α) : Nat := ovGo t s.tail

/-- Overlap merge. -/
def merge (s t : List α) : List α := s ++ t.drop (ov s t)

/-- The list `cur` with positions `i` and `j` removed, keeping the original order. -/
def eraseTwo (cur : List (List α)) (i j : Nat) : List (List α) :=
  (cur.eraseIdx (max i j)).eraseIdx (min i j)

/-- `(i, j)` is an ordered pair of distinct positions of maximum overlap. -/
def IsMaxPair (cur : List (List α)) (i j : Nat) : Prop :=
  i < cur.length ∧ j < cur.length ∧ i ≠ j ∧
  ∀ a, a < cur.length → ∀ b, b < cur.length → a ≠ b →
    ov (cur.getD a []) (cur.getD b []) ≤ ov (cur.getD i []) (cur.getD j [])

instance (cur : List (List α)) (i j : Nat) : Decidable (IsMaxPair cur i j) := by
  unfold IsMaxPair; infer_instance

/-- One greedy step: merge a maximum-overlap ordered pair and put the result in front. -/
inductive GreedyStep : List (List α) → List (List α) → Prop
  | mk (cur : List (List α)) (i j : Nat) (h : IsMaxPair cur i j) :
      GreedyStep cur (merge (cur.getD i []) (cur.getD j []) :: eraseTwo cur i j)

/-- Reflexive–transitive closure. -/
inductive Reaches {β : Type} (R : β → β → Prop) : β → β → Prop
  | refl (a : β) : Reaches R a a
  | step {a b c : β} : R a b → Reaches R b c → Reaches R a c

/-- `g` is a possible output of the greedy algorithm on `S`. -/
def GreedyOutput (S : List (List α)) (g : List α) : Prop := Reaches GreedyStep S [g]

/-- `h` is a common superstring of `S`. -/
def IsSuperstring (S : List (List α)) (h : List α) : Prop := ∀ s ∈ S, s <:+: h

/-- Replay a trace of chosen index pairs. -/
def runTrace : List (List α) → List (Nat × Nat) → Option (List α)
  | [g], [] => some g
  | cur, (i, j) :: tr =>
      if IsMaxPair cur i j then
        runTrace (merge (cur.getD i []) (cur.getD j []) :: eraseTwo cur i j) tr
      else none
  | _, _ => none

theorem runTrace_sound (tr : List (Nat × Nat)) :
    ∀ (cur : List (List α)) (g : List α), runTrace cur tr = some g → GreedyOutput cur g := by
  induction tr with
  | nil =>
    intro cur g h
    match cur with
    | [] => simp [runTrace] at h
    | [x] =>
      simp only [runTrace, Option.some.injEq] at h
      subst h; exact .refl _
    | _ :: _ :: _ => simp [runTrace] at h
  | cons p tr ih =>
    intro cur g h
    obtain ⟨i, j⟩ := p
    simp only [runTrace] at h
    split at h
    · exact .step (.mk cur i j ‹_›) (ih _ _ h)
    · simp at h

/-- Boolean substring test. -/
def infixB (s h : List α) : Bool :=
  (List.range (h.length + 1)).any fun i => (h.drop i).take s.length == s

theorem infixB_sound {s h : List α} (hb : infixB s h = true) : s <:+: h := by
  simp only [infixB, List.any_eq_true, beq_iff_eq] at hb
  obtain ⟨i, -, hi⟩ := hb
  refine ⟨h.take i, (h.drop i).drop s.length, ?_⟩
  calc h.take i ++ s ++ (h.drop i).drop s.length
      = h.take i ++ ((h.drop i).take s.length ++ (h.drop i).drop s.length) := by
        rw [hi, List.append_assoc]
    _ = h := by rw [List.take_append_drop, List.take_append_drop]

theorem isSuperstring_of_check {S : List (List α)} {h : List α}
    (hc : (S.all fun s => infixB s h) = true) : IsSuperstring S h := by
  intro s hs
  simp only [List.all_eq_true] at hc
  exact infixB_sound (hc s hs)

omit [DecidableEq α] in
/-- Distinct strings of equal length form a substring-free set. This is the standing assumption of
the greedy analyses. -/
theorem substringFree_of_nodup_length {S : List (List α)} {k : Nat}
    (hlen : ∀ s ∈ S, s.length = k) {s t : List α} (hs : s ∈ S) (ht : t ∈ S)
    (hst : s <:+: t) : s = t :=
  hst.eq_of_length (by rw [hlen s hs, hlen t ht])

/-! ### Specification of `ov` -/

theorem ovGo_spec (t : List α) : ∀ u : List α,
    ovGo t u ≤ u.length ∧
    (ovGo t u = 0 ∨ (ovGo t u < t.length ∧ (u.drop (u.length - ovGo t u)).isPrefixOf t = true)) ∧
    (∀ m, 0 < m → m ≤ u.length → m < t.length →
      (u.drop (u.length - m)).isPrefixOf t = true → m ≤ ovGo t u)
  | [] => by simp [ovGo]; intro m _ _; omega
  | x :: us => by
    obtain ⟨ih1, ih2, ih3⟩ := ovGo_spec t us
    by_cases hc : (x :: us).isPrefixOf t = true ∧ (x :: us).length < t.length
    · have : ovGo t (x :: us) = (x :: us).length := by
        simp only [ovGo, hc.1, hc.2, decide_true, Bool.and_self, ite_true]
      rw [this]
      refine ⟨Nat.le_refl _, Or.inr ⟨hc.2, by simpa using hc.1⟩, fun m _ hm _ _ => hm⟩
    · have hval : ovGo t (x :: us) = ovGo t us := by
        simp only [ovGo]
        split
        · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hc
        · rfl
      rw [hval]
      refine ⟨Nat.le_trans ih1 (Nat.le_succ _), ?_, ?_⟩
      · rcases ih2 with h0 | ⟨hlt, hp⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hlt, ?_⟩
          have : (x :: us).length - ovGo t us = (us.length - ovGo t us) + 1 := by
            simp only [List.length_cons]; omega
          rw [this, List.drop_succ_cons]; exact hp
      · intro m hm0 hmle hmt hp
        by_cases hmeq : m = (x :: us).length
        · subst hmeq
          simp only [Nat.sub_self, List.drop_zero] at hp
          exact absurd ⟨hp, hmt⟩ hc
        · have hm' : m ≤ us.length := by simp only [List.length_cons] at hmle hmeq; omega
          have : (x :: us).length - m = (us.length - m) + 1 := by
            simp only [List.length_cons]; omega
          rw [this, List.drop_succ_cons] at hp
          exact ih3 m hm0 hm' hmt hp

/-- `ov s t` is the largest `m` such that `m < |s|`, `m < |t|`, and the length-`m` suffix of `s` is
a prefix of `t`. The value `0` (the empty overlap) is always allowed. -/
theorem ov_spec (s t : List α) :
    (ov s t = 0 ∨ (ov s t < s.length ∧ ov s t < t.length ∧
        s.drop (s.length - ov s t) <+: t)) ∧
    (∀ m, 0 < m → m < s.length → m < t.length → s.drop (s.length - m) <+: t → m ≤ ov s t) := by
  obtain ⟨h1, h2, h3⟩ := ovGo_spec t s.tail
  have hdrop : ∀ r, r ≤ s.tail.length → s.tail.drop (s.tail.length - r) = s.drop (s.length - r) := by
    intro r hr
    cases s with
    | nil => simp
    | cons x xs =>
      simp only [List.tail_cons, List.length_cons] at hr ⊢
      have : xs.length + 1 - r = (xs.length - r) + 1 := by omega
      rw [this, List.drop_succ_cons]
  refine ⟨?_, ?_⟩
  · by_cases hz : ov s t = 0
    · exact Or.inl hz
    · rcases h2 with h0 | ⟨hlt, hp⟩
      · exact absurd h0 hz
      · refine Or.inr ⟨?_, hlt, ?_⟩
        · have := h1; simp only [List.length_tail] at this; unfold ov at hz ⊢; omega
        · rw [List.isPrefixOf_iff_prefix, hdrop _ h1] at hp; exact hp
  · intro m hm0 hms hmt hp
    have hm' : m ≤ s.tail.length := by simp only [List.length_tail]; omega
    exact h3 m hm0 hm' hmt (by rw [List.isPrefixOf_iff_prefix, hdrop m hm']; exact hp)

end Defs
end SCS
