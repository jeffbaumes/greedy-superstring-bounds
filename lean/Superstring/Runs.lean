import Superstring.Monotone

/-!
# Greedy runs on parametric instances

Tools for the limiting bounds:

* `GreedyOutput.perm`: greedy does not depend on the order in which the strings are listed.
* `Run m cur out` / `Local m A B`: merging at overlap level `m`, inside an arbitrary context.
* `local_windows`: all length-`(d+1)` windows of a word can be merged back into the word (Lemma D1).
* `OptLen S n`: `n` is the length of a shortest common superstring of `S`.
* `optLen_of`: `n` distinct strings of length `d+1` need length at least `n + d` (Lemma C).
* `RhoGe k p q`: the statement `ρ_k ≥ p/q`.
-/

namespace SCS
section
variable {α : Type} [DecidableEq α]

/-! ### Independence of the listing order -/

omit [DecidableEq α] in
theorem perm_getElem_cons_eraseIdx : ∀ (l : List (List α)) (i : Nat) (h : i < l.length),
    l.Perm (l[i] :: l.eraseIdx i)
  | [], _, h => absurd h (by simp)
  | x :: xs, 0, _ => by simp
  | x :: xs, i + 1, h => by
    have ih := perm_getElem_cons_eraseIdx xs i (by simpa using h)
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (ih.cons x).trans (.swap _ _ _)

omit [DecidableEq α] in
theorem perm_eraseTwo_lt {cur : List (List α)} {i j : Nat} (hij : i < j) (hj : j < cur.length) :
    cur.Perm (cur.getD i [] :: cur.getD j [] :: (cur.eraseIdx j).eraseIdx i) := by
  have h1 := perm_getElem_cons_eraseIdx cur j hj
  have hi' : i < (cur.eraseIdx j).length := by rw [List.length_eraseIdx]; split <;> omega
  have h2 := perm_getElem_cons_eraseIdx (cur.eraseIdx j) i hi'
  have he : (cur.eraseIdx j)[i] = cur[i] := by
    rw [List.getElem_eraseIdx]; simp [hij]
  rw [he] at h2
  rw [show cur.getD i [] = cur[i] by simp [List.getD_eq_getElem?_getD, show i < cur.length by omega],
    show cur.getD j [] = cur[j] by simp [List.getD_eq_getElem?_getD, hj]]
  exact (h1.trans (h2.cons _)).trans (.swap _ _ _)

omit [DecidableEq α] in
theorem perm_eraseTwo [DecidableEq α] {cur : List (List α)} {i j : Nat} (hi : i < cur.length)
    (hj : j < cur.length) (hij : i ≠ j) :
    cur.Perm (cur.getD i [] :: cur.getD j [] :: eraseTwo cur i j) := by
  unfold eraseTwo
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega)]
    exact perm_eraseTwo_lt h hj
  · rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)]
    exact (perm_eraseTwo_lt h hi).trans (.swap _ _ _)

omit [DecidableEq α] in
/-- Two listed strings sit at two different positions. -/
theorem exists_positions {cur rest : List (List α)} {X Y : List α}
    (h : cur.Perm (X :: Y :: rest)) :
    ∃ i j, i < cur.length ∧ j < cur.length ∧ i ≠ j ∧ cur.getD i [] = X ∧ cur.getD j [] = Y := by
  obtain ⟨i, hi, hX⟩ := List.mem_iff_getElem.1 (h.mem_iff.2 (by simp : X ∈ X :: Y :: rest))
  have h1 := perm_getElem_cons_eraseIdx cur i hi
  rw [hX] at h1
  have h2 : (cur.eraseIdx i).Perm (Y :: rest) := (h1.symm.trans h).cons_inv
  obtain ⟨j, hj, hY⟩ := List.mem_iff_getElem.1 (h2.mem_iff.2 (by simp : Y ∈ Y :: rest))
  rw [List.getElem_eraseIdx] at hY
  have hlen : (cur.eraseIdx i).length = cur.length - 1 := by
    rw [List.length_eraseIdx]; split <;> omega
  split at hY
  · refine ⟨i, j, hi, by omega, by omega, ?_, ?_⟩ <;> simp [List.getD_eq_getElem?_getD, *]
    rw [List.getElem?_eq_getElem (by omega)]; simpa using hY
  · refine ⟨i, j + 1, hi, by omega, by omega, ?_, ?_⟩ <;> simp [List.getD_eq_getElem?_getD, *]
    rw [List.getElem?_eq_getElem (by omega)]; simpa using hY

/-- `IsMaxPair` without positions in the second half. -/
theorem isMaxPair_iff {cur : List (List α)} {i j : Nat} :
    IsMaxPair cur i j ↔ i < cur.length ∧ j < cur.length ∧ i ≠ j ∧
      ovLE (ov (cur.getD i []) (cur.getD j [])) cur := by
  refine ⟨fun ⟨hi, hj, hij, h⟩ => ⟨hi, hj, hij, ?_⟩, fun ⟨hi, hj, hij, h⟩ => ⟨hi, hj, hij, ?_⟩⟩
  · refine List.pairwise_iff_getElem.2 fun a b ha hb hab => ?_
    rw [← getD_eq_getElem' _ _ ha, ← getD_eq_getElem' _ _ hb]
    exact ⟨h a ha b hb (by omega), h b hb a ha (by omega)⟩
  · intro a ha b hb hab
    have hp := List.pairwise_iff_getElem.1 h
    rw [getD_eq_getElem' _ _ ha, getD_eq_getElem' _ _ hb]
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact (hp a b ha hb hlt).1
    · exact (hp b a hb ha hgt).2

theorem ovLE.perm {m : Nat} {a b : List (List α)} (h : ovLE m a) (hp : a.Perm b) : ovLE m b :=
  (hp.pairwise_iff (fun {_ _} h => ⟨h.2, h.1⟩)).1 h

theorem Inv.perm {m : Nat} {a b : List (List α)} (h : Inv m a) (hp : a.Perm b) : Inv m b :=
  (hp.pairwise_iff (fun {_ _} h => Rel.symm' h)).1 h

theorem GreedyStep.perm {a a' b : List (List α)} (h : GreedyStep a b) (hp : a.Perm a') :
    ∃ b', GreedyStep a' b' ∧ b.Perm b' := by
  cases h with
  | mk i j hmax =>
    obtain ⟨hi, hj, hij, hle⟩ := isMaxPair_iff.1 hmax
    have h1 := perm_eraseTwo hi hj hij
    obtain ⟨i', j', hi', hj', hij', hX, hY⟩ := exists_positions (hp.symm.trans h1)
    have h2 := perm_eraseTwo hi' hj' hij'
    refine ⟨_, .mk a' i' j' (isMaxPair_iff.2 ⟨hi', hj', hij', ?_⟩), ?_⟩
    · rw [hX, hY]; exact hle.perm hp
    · rw [hX, hY] at h2 ⊢
      exact (((h1.symm.trans hp).trans h2).cons_inv.cons_inv).cons _

theorem reaches_perm {a b : List (List α)} (h : Reaches GreedyStep a b) :
    ∀ {a'}, a.Perm a' → ∃ b', Reaches GreedyStep a' b' ∧ b.Perm b' := by
  induction h with
  | refl a => exact fun hp => ⟨_, .refl _, hp⟩
  | step h _ ih =>
    intro a' hp
    obtain ⟨b', hs, hb⟩ := h.perm hp
    obtain ⟨c', hr, hc⟩ := ih hb
    exact ⟨c', .step hs hr, hc⟩

theorem GreedyOutput.perm {a a' : List (List α)} {g : List α} (h : GreedyOutput a g)
    (hp : a.Perm a') : GreedyOutput a' g := by
  obtain ⟨b', hr, hb⟩ := reaches_perm h hp
  have he : b' = [g] := List.singleton_perm.1 hb |>.symm
  rw [he] at hr
  exact hr

/-! ### Runs at a fixed overlap level -/

/-- Greedy may go from `cur` to `out` by merges of overlap `m`, provided no overlap exceeds `m`. -/
def Run (m : Nat) (cur out : List (List α)) : Prop :=
  Inv m cur → Inv m out ∧ ∀ g, GreedyOutput out g → GreedyOutput cur g

theorem Run.refl (m : Nat) (cur : List (List α)) : Run m cur cur := fun h => ⟨h, fun _ hg => hg⟩

theorem Run.trans {m : Nat} {a b c : List (List α)} (h1 : Run m a b) (h2 : Run m b c) :
    Run m a c := fun h =>
  ⟨(h2 (h1 h).1).1, fun g hg => (h1 h).2 g ((h2 (h1 h).1).2 g hg)⟩

theorem Run.perm {m : Nat} {a b : List (List α)} (hp : a.Perm b) : Run m a b := fun h =>
  ⟨h.perm hp, fun _ hg => hg.perm hp.symm⟩

theorem Run.step {m : Nat} {X Y : List α} {rest : List (List α)} (hov : m ≤ ov X Y) :
    Run m (X :: Y :: rest) ((X ++ Y.drop m) :: rest) := by
  intro h
  have hle : ov X Y ≤ m := ((List.pairwise_cons.1 h).1 Y (by simp)).2.2.1
  have he : ov X Y = m := by omega
  have hs := h.step (i := 0) (j := 1) (by simp) (by simp) (by simp) (by simpa using he)
  have hm : merge X Y = X ++ Y.drop m := by rw [merge, he]
  have hE : eraseTwo (X :: Y :: rest) 0 1 = rest := rfl
  have h2 := hs.2
  simp only [hE, List.getD_cons_zero, List.getD_cons_succ, hm] at h2
  refine ⟨h2, fun g hg => .step (.mk _ 0 1 hs.1) ?_⟩
  simp only [hE, List.getD_cons_zero, List.getD_cons_succ, hm]
  exact hg

/-- `A` may be turned into `B` inside any list of strings. -/
def Local (m : Nat) (A B : List (List α)) : Prop := ∀ rest, Run m (A ++ rest) (B ++ rest)

theorem Local.refl (m : Nat) (A : List (List α)) : Local m A A := fun _ => .refl _ _

theorem Local.trans {m : Nat} {A B C : List (List α)} (h1 : Local m A B) (h2 : Local m B C) :
    Local m A C := fun r => (h1 r).trans (h2 r)

theorem Local.perm {m : Nat} {A B : List (List α)} (h : A.Perm B) : Local m A B :=
  fun r => .perm (h.append_right r)

theorem Local.step {m : Nat} {X Y : List α} (hov : m ≤ ov X Y) :
    Local m [X, Y] [X ++ Y.drop m] := fun _ => .step hov

theorem Local.append {m : Nat} {A A' B B' : List (List α)} (h1 : Local m A A')
    (h2 : Local m B B') : Local m (A ++ B) (A' ++ B') := by
  intro r
  have e1 := h1 (B ++ r)
  have e2 := h2 (A' ++ r)
  have p1 : Run m (A' ++ (B ++ r)) (B ++ (A' ++ r)) :=
    .perm (by simpa using List.perm_append_comm.append_right r (l₁ := A' ++ B) (l₂ := B ++ A'))
  have p2 : Run m (B' ++ (A' ++ r)) (A' ++ (B' ++ r)) :=
    .perm (by simpa using List.perm_append_comm.append_right r (l₁ := B' ++ A') (l₂ := A' ++ B'))
  simpa using ((e1.trans p1).trans e2).trans p2

theorem Local.flatMap {ι : Type} {m : Nat} {f f' : ι → List (List α)} :
    ∀ l : List ι, (∀ i ∈ l, Local m (f i) (f' i)) → Local m (l.flatMap f) (l.flatMap f')
  | [], _ => .refl _ _
  | i :: l, h => by
    simp only [List.flatMap_cons]
    exact (h i (by simp)).append (Local.flatMap l fun j hj => h j (by simp [hj]))

theorem Local.run {m : Nat} {A B : List (List α)} (h : Local m A B) : Run m A B := by
  simpa using h []

/-- `X` ends with the first `m` letters of `Y`. -/
def Shared (m : Nat) (X Y : List α) : Prop :=
  m < X.length ∧ m < Y.length ∧ X.drop (X.length - m) = Y.take m

theorem Shared.le_ov {m : Nat} {X Y : List α} (h : Shared m X Y) : m ≤ ov X Y := by
  by_cases h0 : m = 0
  · omega
  · exact (ov_spec X Y).2 m (by omega) h.1 h.2.1 (h.2.2 ▸ List.take_prefix _ _)

/-- Greedy concatenates strings without overlaps. -/
theorem local_flatten : ∀ (X : List α) (L : List (List α)),
    Local 0 (X :: L) [(X :: L).flatten]
  | X, [] => by simpa using Local.refl 0 [X]
  | X, Y :: L => by
    have h1 : Local 0 ([X, Y] ++ L) ([X ++ Y.drop 0] ++ L) :=
      (Local.step (Nat.zero_le _)).append (.refl _ _)
    have h2 := local_flatten (X ++ Y) L
    simp only [List.drop_zero, List.cons_append, List.nil_append] at h1
    simpa using h1.trans h2

theorem greedyOutput_flatten {L : List (List α)} (hne : L ≠ []) (h : Inv 0 L) :
    GreedyOutput L L.flatten := by
  match L, hne with
  | X :: L, _ => exact ((local_flatten X L).run h).2 _ (.refl _)

/-! ### Bounding overlaps -/

/-- No suffix of `s` of length in `(m, d]` is a prefix of `t`. -/
def NoMatch (m d : Nat) (s t : List α) : Prop :=
  ∀ l, m < l → l ≤ d → l < s.length → l < t.length → s.drop (s.length - l) ≠ t.take l

theorem NoMatch.ov_le {m d : Nat} {s t : List α} (h : NoMatch m d s t) (hd : ov s t ≤ d) :
    ov s t ≤ m := by
  by_cases hm : m < ov s t
  · rcases (ov_spec s t).1 with h0 | ⟨h1, h2, _⟩
    · omega
    · exact absurd (drop_eq_take s t) (h _ hm hd h1 h2)
  · omega

theorem Inv.lower_of {m d : Nat} {cur : List (List α)} (h : Inv d cur)
    (hn : cur.Pairwise fun s t => NoMatch m d s t ∧ NoMatch m d t s) : Inv m cur :=
  List.Pairwise.imp₂ (fun _ _ r q => ⟨r.1, r.2.1, q.1.ov_le r.2.2.1, q.2.ov_le r.2.2.2⟩) h hn

omit [DecidableEq α] in
theorem NoMatch.mono {m d m' d' : Nat} {s t : List α} (h : NoMatch m d s t) (hm : m ≤ m')
    (hd : d' ≤ d) : NoMatch m' d' s t :=
  fun l h1 h2 h3 h4 => h l (by omega) (by omega) h3 h4

omit [DecidableEq α] in
theorem length_blocks {β : Type} (f : Nat → List β) (c : Nat) (hf : ∀ i, (f i).length = c) :
    ∀ r, ((List.range r).flatMap f).length = c * r
  | 0 => by simp
  | r + 1 => by simp [List.range_succ, length_blocks f c hf r, hf, Nat.mul_succ]

/-! ### Windows -/

/-- The length-`k` windows of `w`, from left to right. -/
def windows (k : Nat) (w : List α) : List (List α) :=
  (List.range (w.length + 1 - k)).map fun i => (w.drop i).take k

omit [DecidableEq α] in
theorem mem_windows_infix {k : Nat} {w s : List α} (h : s ∈ windows k w) : s <:+: w := by
  simp only [windows, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

omit [DecidableEq α] in
theorem mem_windows_length {k : Nat} {w s : List α} (h : s ∈ windows k w) : s.length = k := by
  simp only [windows, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp only [List.length_take, List.length_drop]; omega

omit [DecidableEq α] in
theorem infix_mem_windows {k : Nat} {w s : List α} (h : s <:+: w) (hl : s.length = k) :
    s ∈ windows k w := by
  obtain ⟨p, e, rfl⟩ := h
  simp only [windows, List.mem_map, List.mem_range]
  refine ⟨p.length, by simp only [List.length_append]; omega, ?_⟩
  rw [List.append_assoc, List.drop_left, ← hl, List.take_left]

theorem local_windows_aux {d : Nat} (w : List α) : ∀ (c n : Nat), n + c + d + 1 = w.length →
    Local d (w.take (d + 1 + n) ::
      (List.range' (n + 1) c).map fun i => (w.drop i).take (d + 1)) [w]
  | 0, n, hc => by
    have : w.take (d + 1 + n) = w := List.take_of_length_le (by omega)
    simpa [this] using Local.refl d [w]
  | c + 1, n, hc => by
    rw [List.range'_succ, List.map_cons]
    have hsh : Shared d (w.take (d + 1 + n)) ((w.drop (n + 1)).take (d + 1)) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_take]; omega
      · simp only [List.length_take, List.length_drop]; omega
      · rw [List.length_take, Nat.min_eq_left (by omega), List.drop_take, List.take_take,
          Nat.min_eq_left (by omega)]
        congr 1
        · omega
        · congr 1; omega
    have hstep := (Local.step hsh.le_ov).append (Local.refl d
      ((List.range' (n + 1 + 1) c).map fun i => (w.drop i).take (d + 1)))
    have he : w.take (d + 1 + n) ++ ((w.drop (n + 1)).take (d + 1)).drop d
        = w.take (d + 1 + (n + 1)) := by
      rw [List.drop_take, List.drop_drop, show d + 1 - d = 1 by omega,
        show n + 1 + d = d + 1 + n by omega, show d + 1 + (n + 1) = (d + 1 + n) + 1 by omega]
      exact (List.take_add (l := w) (i := d + 1 + n) (j := 1)).symm
    rw [he] at hstep
    exact hstep.trans (local_windows_aux w c (n + 1) (by omega))

/-- Lemma D1: the windows of `w` may be merged, in order, into `w`. -/
theorem local_windows {d : Nat} {w : List α} (h : d + 1 ≤ w.length) :
    Local d (windows (d + 1) w) [w] := by
  have := local_windows_aux (d := d) w (w.length - (d + 1)) 0 (by omega)
  unfold windows
  rw [show w.length + 1 - (d + 1) = (w.length - (d + 1)) + 1 by omega, List.range_eq_range',
    List.range'_succ, List.map_cons]
  simpa using this

/-- Stage 1 for a list of closed walk strings. -/
theorem local_walks {d : Nat} {L : List (List α)} (h : ∀ w ∈ L, d + 1 ≤ w.length) :
    Local d (L.flatMap (windows (d + 1))) L := by
  have := Local.flatMap (m := d) (f := windows (d + 1)) (f' := fun w => [w]) L
    (fun w hw => local_windows (h w hw))
  simpa using this

/-! ### The optimum -/

/-- `n` is the length of a shortest common superstring of `S`. -/
def OptLen (S : List (List α)) (n : Nat) : Prop :=
  (∃ H, IsSuperstring S H ∧ H.length = n) ∧ ∀ H, IsSuperstring S H → n ≤ H.length

omit [DecidableEq α] in
/-- Lemma C: distinct strings of length `d + 1` need a superstring of length at least `|S| + d`. -/
theorem superstring_length {S : List (List α)} {H : List α} {d : Nat} (hne : S ≠ [])
    (hnd : S.Nodup) (hlen : ∀ s ∈ S, s.length = d + 1) (hH : IsSuperstring S H) :
    S.length + d ≤ H.length := by
  have hsub : S ⊆ windows (d + 1) H := fun s hs => infix_mem_windows (hH s hs) (hlen s hs)
  have h1 := hnd.length_le_of_subset hsub
  have h2 : 0 < S.length := List.length_pos_iff.2 hne
  simp only [windows, List.length_map, List.length_range] at h1
  omega

omit [DecidableEq α] in
theorem optLen_of {S : List (List α)} {H : List α} {d : Nat} (hne : S ≠ [])
    (hnd : S.Nodup) (hlen : ∀ s ∈ S, s.length = d + 1) (hH : IsSuperstring S H)
    (hl : H.length = S.length + d) : OptLen S (S.length + d) :=
  ⟨⟨H, hH, hl⟩, fun _ h => superstring_length hne hnd hlen h⟩

omit [DecidableEq α] in
/-- If reading the block `B i` from `hub` ends at `hub` again, then `hub ++ B i` occurs in
`hub ++ B 0 ++ ⋯ ++ B (r-1)`. -/
theorem hub_chain {hub : List α} {B : Nat → List α} (h : ∀ i, hub <:+ hub ++ B i) : ∀ r : Nat,
    hub <:+ hub ++ (List.range r).flatMap B ∧
    ∀ i, i < r → hub ++ B i <:+: hub ++ (List.range r).flatMap B
  | 0 => by simp
  | r + 1 => by
    obtain ⟨⟨p, hp⟩, h2⟩ := hub_chain h r
    have he : hub ++ (List.range (r + 1)).flatMap B = p ++ (hub ++ B r) := by
      rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ← hp]; simp
    refine ⟨?_, fun i hi => ?_⟩
    · rw [he]; exact (h r).trans (List.suffix_append _ _)
    · by_cases hir : i = r
      · subst hir; rw [he]; exact (List.suffix_append _ _).isInfix
      · have := h2 i (by omega)
        refine this.trans ?_
        rw [List.range_succ, List.flatMap_append, ← List.append_assoc]
        exact (List.prefix_append _ _).isInfix

end

/-! ### The statement `ρ_k ≥ p/q` -/

/-- `(S, opt, g)` is a legal data point for `ρ_k`: a set of distinct strings of length `k`, its
optimum, and a possible greedy output. -/
structure Instance (k : Nat) (S : List (List Nat)) (opt : Nat) (g : List Nat) : Prop where
  nodup : S.Nodup
  length : ∀ s ∈ S, s.length = k
  opt : OptLen S opt
  greedy : GreedyOutput S g

/-- `ρ_k ≥ p/q`: every rational `u/v < p/q` is exceeded by `|g| / OPT` on some instance.
(`u/v < p/q` is written `u * q < p * v`; this forces `0 < v`.) -/
def RhoGe (k p q : Nat) : Prop :=
  ∀ u v : Nat, u * q < p * v → ∃ S opt g, Instance k S opt g ∧ u * opt < v * g.length

/-- `ρ_k > p/q`, witnessed by one instance. -/
def RhoGt (k p q : Nat) : Prop :=
  ∃ S opt g, Instance k S opt g ∧ p * opt < q * g.length

/-- A family with `OPT = q r + c` and greedy output of length at least `p r` for all `r ≥ 1`
gives `ρ_k ≥ p/q`. -/
theorem rhoGe_of_family {k p q c : Nat}
    (h : ∀ r, 0 < r → ∃ S g, Instance k S (q * r + c) g ∧ p * r ≤ g.length) : RhoGe k p q := by
  intro u v huv
  obtain ⟨S, g, hI, hg⟩ := h (u * c + 1) (by omega)
  refine ⟨S, _, g, hI, ?_⟩
  have h1 : (u * q + 1) * (u * c + 1) ≤ p * v * (u * c + 1) := Nat.mul_le_mul_right _ huv
  have h2 : v * (p * (u * c + 1)) ≤ v * g.length := Nat.mul_le_mul_left _ hg
  have e1 : u * (q * (u * c + 1) + c) = u * q * (u * c + 1) + u * c := by
    rw [Nat.mul_add, Nat.mul_assoc]
  have e2 : v * (p * (u * c + 1)) = p * v * (u * c + 1) := by
    rw [Nat.mul_comm p v, Nat.mul_assoc]
  have e3 : (u * q + 1) * (u * c + 1) = u * q * (u * c + 1) + (u * c + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem RhoGe.gt {k p q p' q' : Nat} (h : RhoGe k p q) (hlt : p' * q < p * q') : RhoGt k p' q' :=
  h p' q' hlt

/-- `RhoGe` depends only on the fraction `p/q`. -/
theorem RhoGe.scale {k p q p' q' : Nat} (h : RhoGe k p q) (hq : 0 < q) (he : p' * q = p * q') :
    RhoGe k p' q' := by
  intro u v huv
  refine h u v ?_
  have h1 : u * q' * q < p' * v * q := Nat.mul_lt_mul_of_pos_right huv hq
  have e1 : p' * v * q = p * v * q' := by
    rw [Nat.mul_right_comm, he, Nat.mul_right_comm]
  rw [e1, Nat.mul_right_comm] at h1
  exact Nat.lt_of_mul_lt_mul_right h1

/-- `RhoGe` as a statement about upper bounds: every ratio `u/v` with `|g| ≤ (u/v) OPT` on all
instances satisfies `p/q ≤ u/v`. This is `ρ_k ≥ p/q` for the supremum `ρ_k`. -/
theorem rhoGe_iff {k p q : Nat} : RhoGe k p q ↔
    ∀ u v : Nat, (∀ S opt g, Instance k S opt g → v * g.length ≤ u * opt) → p * v ≤ u * q := by
  constructor
  · intro h u v hb
    refine Nat.le_of_not_lt fun hlt => ?_
    obtain ⟨S, opt, g, hI, hg⟩ := h u v hlt
    have := hb S opt g hI
    omega
  · intro h u v huv
    refine Classical.byContradiction fun hno => ?_
    have := h u v fun S opt g hI => Nat.le_of_not_lt fun hlt => hno ⟨S, opt, g, hI, hlt⟩
    omega

end SCS
