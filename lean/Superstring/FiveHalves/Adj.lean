import Superstring.FiveHalves.Potential
/-! # Adjacency in lists, cycles and rotations -/
namespace SCS.FH
variable {α : Type}

/-- `y` directly follows `x` in `l`. -/
def adjL : List α → α → α → Prop
  | a :: b :: t, x, y => (x = a ∧ y = b) ∨ adjL (b :: t) x y
  | _, _, _ => False

theorem adjL_append : ∀ (A B : List α) (x y : α),
    adjL (A ++ B) x y ↔ adjL A x y ∨ adjL B x y ∨ (A.getLast? = some x ∧ B.head? = some y)
  | [], B, x, y => by simp [adjL]
  | [a], [], x, y => by simp [adjL]
  | [a], b :: t, x, y => by
    simp only [List.cons_append, List.nil_append, adjL, List.getLast?_singleton, List.head?_cons,
      Option.some.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨rfl, rfl⟩)
      · exact h.elim
      · exact Or.inr h
      · exact Or.inl ⟨rfl, rfl⟩
  | a :: b :: t, B, x, y => by
    have ih := adjL_append (b :: t) B x y
    simp only [List.cons_append] at ih ⊢
    simp only [adjL, ih, List.getLast?_cons_cons, or_assoc]

theorem adjL_split : ∀ {l : List α} {x y : α}, adjL l x y → ∃ p q, l = p ++ x :: y :: q
  | a :: b :: t, x, y, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨[], t, rfl⟩
    · obtain ⟨p, q, e⟩ := adjL_split h
      exact ⟨a :: p, q, by rw [e]; rfl⟩
  | [], _, _, h => h.elim
  | [_], _, _, h => h.elim

theorem adjL_of_split (p q : List α) (x y : α) : adjL (p ++ x :: y :: q) x y := by
  rw [adjL_append]; exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))

theorem adjL_mem {l : List α} {x y : α} (h : adjL l x y) : x ∈ l ∧ y ∈ l := by
  obtain ⟨p, q, rfl⟩ := adjL_split h
  simp

theorem adjL_right {l : List α} (hn : l.Nodup) {x y z : α} (h1 : adjL l x y) (h2 : adjL l x z) :
    y = z := by
  obtain ⟨p, q, rfl⟩ := adjL_split h1
  rw [adjL_append] at h2
  rw [List.nodup_append] at hn
  obtain ⟨_, hn2, hd⟩ := hn
  rcases h2 with h | h | ⟨h, -⟩
  · exact absurd rfl (hd x (adjL_mem h).1 x (by simp))
  · rcases h with ⟨-, h⟩ | h
    · exact h.symm
    · have := (adjL_mem h).1
      rw [List.nodup_cons] at hn2
      exact absurd this hn2.1
  · exact absurd rfl (hd x (List.mem_of_getLast? h) x (by simp))

theorem adjL_left {l : List α} (hn : l.Nodup) {x y z : α} (h1 : adjL l x z) (h2 : adjL l y z) :
    x = y := by
  obtain ⟨p, q, rfl⟩ := adjL_split h1
  have e : p ++ x :: z :: q = (p ++ [x]) ++ z :: q := by simp
  rw [e] at h2 hn
  rw [adjL_append] at h2
  rw [List.nodup_append] at hn
  obtain ⟨_, hn2, hd⟩ := hn
  rcases h2 with h | h | ⟨h, -⟩
  · exact absurd rfl (hd z (adjL_mem h).2 z (by simp))
  · rw [List.nodup_cons] at hn2
    cases q with
    | nil => exact h.elim
    | cons q0 q' =>
      rcases h with ⟨rfl, rfl⟩ | h
      · exact absurd (by simp) hn2.1
      · exact absurd (adjL_mem h).2 hn2.1
  · simp at h; exact h

theorem getLast_no_succ {l : List α} (hn : l.Nodup) {x y : α} (hl : l.getLast? = some x) :
    ¬ adjL l x y := by
  intro h
  obtain ⟨p, q, rfl⟩ := adjL_split h
  have e : p ++ x :: y :: q = (p ++ [x]) ++ (y :: q) := by simp
  rw [e] at hl hn
  have : x ∈ y :: q := by
    have h2 : (y :: q).getLast? = some x := by
      rw [List.getLast?_append] at hl
      cases h3 : (y :: q).getLast? with
      | none => simp at h3
      | some w => rw [h3] at hl; simpa using hl
    exact List.mem_of_getLast? h2
  rw [List.nodup_append] at hn
  exact hn.2.2 x (by simp) x this rfl

theorem head_no_pred {l : List α} (hn : l.Nodup) {x y : α} (hl : l.head? = some x) :
    ¬ adjL l y x := by
  intro h
  obtain ⟨p, q, rfl⟩ := adjL_split h
  cases p with
  | nil => simp at hl hn; exact hn.1.1 hl
  | cons a p => simp at hl; subst hl; simp at hn

/-- If `x ∈ l` is not the last element it has a successor. -/
theorem exists_succ {l : List α} {x : α} (hx : x ∈ l) : l.getLast? = some x ∨ ∃ y, adjL l x y := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
  cases q with
  | nil => left; simp
  | cons y q => right; exact ⟨y, adjL_of_split p q x y⟩

theorem exists_pred {l : List α} {x : α} (hx : x ∈ l) : l.head? = some x ∨ ∃ y, adjL l y x := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hx
  by_cases hp : p = []
  · subst hp; left; simp
  · obtain ⟨p', b, rfl⟩ := exists_concat hp
    right; refine ⟨b, ?_⟩
    have : p' ++ [b] ++ x :: q = p' ++ b :: x :: q := by simp
    rw [this]; exact adjL_of_split _ _ _ _

section Idx
variable [DecidableEq α]

theorem idx_adj : ∀ {l : List α} {x y : α}, l.Nodup → adjL l x y → l.idxOf y = l.idxOf x + 1
  | a :: b :: t, x, y, hn, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · rw [List.nodup_cons] at hn
      have hne : x ≠ y := fun e => hn.1 (by simp [e])
      simp [List.idxOf_cons, hne]
    · have hn' := (List.nodup_cons.mp hn)
      have hx : a ≠ x := fun e => hn'.1 (e ▸ (adjL_mem h).1)
      have hy : a ≠ y := fun e => hn'.1 (e ▸ (adjL_mem h).2)
      have ih := idx_adj hn'.2 h
      have key : ∀ (L : List α) (z : α), a ≠ z → (a :: L).idxOf z = L.idxOf z + 1 := by
        intro L z hz; simp [List.idxOf_cons, hz]
      rw [key _ _ hx, key _ _ hy, ih]
  | [], _, _, _, h => h.elim
  | [_], _, _, _, h => h.elim

end Idx

/-- `adjL X ⊆ adjL Y`, same head, same length, both without repetitions: equal lists. -/
theorem eq_of_adj : ∀ {X Y : List α}, X.Nodup → Y.Nodup → X.length = Y.length → X.head? = Y.head? →
    (∀ x y, adjL X x y → adjL Y x y) → X = Y
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | [a], [b], _, _, _, hh, _ => by simpa using hh
  | [_], _ :: _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _ :: _, [_], _, _, hl, _, _ => by simp at hl
  | a :: b :: t, a' :: b' :: t', hX, hY, hl, hh, h => by
    have ha : a = a' := by simpa using hh
    subst ha
    have h1 : adjL (a :: b' :: t') a b := h a b (Or.inl ⟨rfl, rfl⟩)
    have hb : b = b' := adjL_right hY h1 (Or.inl ⟨rfl, rfl⟩)
    subst hb
    have hX' := List.nodup_cons.mp hX
    have hY' := List.nodup_cons.mp hY
    have := eq_of_adj (X := b :: t) (Y := b :: t') hX'.2 hY'.2 (by simpa using hl) rfl (by
      intro x y hxy
      rcases h x y (Or.inr hxy) with ⟨rfl, -⟩ | h2
      · exact absurd (adjL_mem hxy).1 hX'.1
      · exact h2)
    rw [this]

/-! ### Cycles -/

/-- Cyclic adjacency. -/
def cAdj (c : List α) (x y : α) : Prop := adjL c x y ∨ (c.getLast? = some x ∧ c.head? = some y)

theorem cAdj_mem {c : List α} {x y : α} (h : cAdj c x y) : x ∈ c ∧ y ∈ c := by
  rcases h with h | ⟨h1, h2⟩
  · exact adjL_mem h
  · exact ⟨List.mem_of_getLast? h1, List.mem_of_head? h2⟩

theorem cAdj_right {c : List α} (hn : c.Nodup) {x y z : α} (h1 : cAdj c x y) (h2 : cAdj c x z) : y = z := by
  rcases h1 with h1 | ⟨l1, e1⟩ <;> rcases h2 with h2 | ⟨l2, e2⟩
  · exact adjL_right hn h1 h2
  · exact absurd h1 (getLast_no_succ hn l2)
  · exact absurd h2 (getLast_no_succ hn l1)
  · rw [e1] at e2; simpa using e2

theorem cAdj_left {c : List α} (hn : c.Nodup) {x y z : α} (h1 : cAdj c x z) (h2 : cAdj c y z) : x = y := by
  rcases h1 with h1 | ⟨l1, e1⟩ <;> rcases h2 with h2 | ⟨l2, e2⟩
  · exact adjL_left hn h1 h2
  · exact absurd h1 (head_no_pred hn e2)
  · exact absurd h2 (head_no_pred hn e1)
  · rw [l1] at l2; simpa using l2

theorem cAdj_rot {u v : List α} {x y : α} (hu : u ≠ []) (hv : v ≠ []) :
    cAdj (u ++ v) x y ↔ cAdj (v ++ u) x y := by
  have l : ∀ {A B : List α}, B ≠ [] → (A ++ B).getLast? = B.getLast? := by
    intro A B hB
    rw [List.getLast?_append]
    cases h : B.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hB
    | some x => simp
  have hd : ∀ {A B : List α}, A ≠ [] → (A ++ B).head? = A.head? := by
    intro A B hA; cases A with
    | nil => exact absurd rfl hA
    | cons a t => simp
  simp only [cAdj, adjL_append, l hu, l hv, hd hu, hd hv]
  constructor
  · rintro ((h | h | h) | h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr h))
  · rintro ((h | h | h) | h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (Or.inr h))

/-- Sum of `f` around a cycle. -/
def csum (f : α → α → Int) (c : List α) : Int := sumAdj f c + lk f c c

theorem csum_rot (f : α → α → Int) {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    csum f (u ++ v) = csum f (v ++ u) := by
  simp only [csum, sumAdj_append, lk_app_l f hu, lk_app_l f hv, lk_app_r f hu, lk_app_r f hv]
  omega

/-- The rotation of a cycle starting at a given element. -/
theorem exists_rot {c : List α} {b : α} (hb : b ∈ c) : ∃ T a, T.Perm c ∧ T.head? = some b ∧
    T.getLast? = some a ∧ cAdj c a b ∧ (∀ x y, cAdj c x y ↔ cAdj T x y) ∧
    (∀ f : α → α → Int, csum f T = csum f c) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hb
  by_cases hu : u = []
  · subst hu
    obtain ⟨t, a, e⟩ := exists_concat (l := b :: v) (by simp)
    refine ⟨b :: v, a, List.Perm.refl _, rfl, by rw [e]; simp, Or.inr ⟨by simp [e], by simp⟩, ?_, ?_⟩
    · intro x y; simp
    · intro f; simp
  · obtain ⟨u', a, e⟩ := exists_concat hu
    have hlast : ((b :: v) ++ u).getLast? = some a := by
      have : (b :: v) ++ u = ((b :: v) ++ u') ++ [a] := by rw [e]; simp
      rw [this]; exact List.getLast?_concat
    refine ⟨(b :: v) ++ u, a, List.perm_append_comm, by simp, hlast, ?_, ?_, ?_⟩
    · rw [cAdj_rot hu (by simp)]
      exact Or.inr ⟨hlast, by simp⟩
    · intro x y; exact cAdj_rot hu (by simp)
    · intro f; exact csum_rot f (by simp) hu

end SCS.FH
