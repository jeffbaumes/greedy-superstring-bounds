import Superstring.FiveHalves.EndToEnd
/-! # Graph components, word keys, factors of a word -/
namespace SCS.FH

section Components
variable {V : Type}

/-- Undirected connection by a list of edges. -/
inductive UC (E : List (V × V)) : V → V → Prop
  | refl (a : V) : UC E a a
  | step {a b c : V} : ((a, b) ∈ E ∨ (b, a) ∈ E) → UC E b c → UC E a c

theorem UC.trans {E : List (V × V)} {a b c : V} (h : UC E a b) (h' : UC E b c) : UC E a c := by
  induction h with
  | refl a => exact h'
  | step e _ ih => exact .step e (ih h')
theorem UC.one {E : List (V × V)} {a b : V} (h : (a, b) ∈ E) : UC E a b := .step (Or.inl h) (.refl _)
theorem UC.symm {E : List (V × V)} {a b : V} (h : UC E a b) : UC E b a := by
  induction h with
  | refl a => exact .refl a
  | step e _ ih => exact ih.trans (.step e.symm (.refl _))

theorem UC.cons {E : List (V × V)} {u v : V} {x y : V} (h : UC ((u, v) :: E) x y) :
    UC E x y ∨ (UC E x u ∧ UC E v y) ∨ (UC E x v ∧ UC E u y) := by
  induction h with
  | refl a => exact Or.inl (.refl a)
  | @step a b c e _ ih =>
    have he : ((a, b) ∈ E ∨ (b, a) ∈ E) ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      simp only [List.mem_cons, Prod.mk.injEq] at e
      rcases e with (e | e) | (e | e)
      · exact Or.inr (Or.inl e)
      · exact Or.inl (Or.inl e)
      · exact Or.inr (Or.inr ⟨e.2, e.1⟩)
      · exact Or.inl (Or.inr e)
    rcases he with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (.step he h)
      · exact Or.inr (Or.inl ⟨.step he h1, h2⟩)
      · exact Or.inr (Or.inr ⟨.step he h1, h2⟩)
    · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨.refl _, h⟩)
      · exact Or.inr (Or.inl ⟨.refl _, h2⟩)
      · exact Or.inl h2
    · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨.refl _, h⟩)
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨.refl _, h2⟩)

/-- At least `|V| - |E|` pairwise unconnected vertices. -/
theorem reps (Vs : List V) (hn : Vs.Nodup) : ∀ E : List (V × V), ∃ R : List V, (∀ x ∈ R, x ∈ Vs) ∧ R.Nodup ∧ Vs.length ≤ R.length + E.length ∧
    ∀ x ∈ R, ∀ y ∈ R, UC E x y → x = y
  | [] => ⟨Vs, fun _ h => h, hn, by simp, by
      intro x _ y _ h
      cases h with
      | refl => rfl
      | step e _ => simp at e⟩
  | (u, v) :: E => by
    obtain ⟨R, h1, h2, h3, h4⟩ := reps Vs hn E
    by_cases hv : ∃ r ∈ R, UC E r v ∧ ¬ UC E r u
    · obtain ⟨r, hr, hrv, hru⟩ := hv
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hr
      have hmem : ∀ x, x ∈ A ++ B → x ∈ R ∧ x ≠ r := by
        intro x hx
        rw [hAB] at h2 ⊢
        refine ⟨by simp only [List.mem_append, List.mem_cons] at hx ⊢; rcases hx with h | h <;> simp [h], ?_⟩
        rintro rfl
        have := ((List.perm_middle (a := x) (l₁ := A) (l₂ := B)).nodup_iff).mp h2
        exact (List.nodup_cons.mp this).1 hx
      refine ⟨A ++ B, fun x hx => h1 x (hmem x hx).1, ?_, ?_, ?_⟩
      · rw [hAB] at h2
        exact (List.nodup_cons.mp (((List.perm_middle (a := r) (l₁ := A) (l₂ := B)).nodup_iff).mp h2)).2
      · rw [hAB] at h3; simp only [List.length_append, List.length_cons] at h3 ⊢; omega
      · intro x hx y hy h
        obtain ⟨hx1, hx2⟩ := hmem x hx
        obtain ⟨hy1, hy2⟩ := hmem y hy
        rcases h.cons with h | ⟨a, b⟩ | ⟨a, b⟩
        · exact h4 x hx1 y hy1 h
        · exact absurd (h4 y hy1 r hr (b.symm.trans hrv.symm)) hy2
        · exact absurd (h4 x hx1 r hr (a.trans hrv.symm)) hx2
    · have hv' : ∀ r ∈ R, UC E r v → UC E r u := by
        intro r hr h
        exact Classical.byContradiction fun h' => hv ⟨r, hr, h, h'⟩
      refine ⟨R, h1, h2, by simp only [List.length_cons]; omega, ?_⟩
      intro x hx y hy h
      rcases h.cons with h | ⟨a, b⟩ | ⟨a, b⟩
      · exact h4 x hx y hy h
      · exact h4 x hx y hy (a.trans (hv' y hy b.symm).symm)
      · exact h4 x hx y hy ((hv' x hx a).trans b)

theorem connected_count {Vs : List V} (hn : Vs.Nodup) {E : List (V × V)} (h : ∀ x ∈ Vs, ∀ y ∈ Vs, UC E x y) : Vs.length ≤ E.length + 1 := by
  obtain ⟨R, h1, h2, h3, h4⟩ := reps Vs hn E
  have : R.length ≤ 1 := by
    match R, h1, h2, h4 with
    | [], _, _, _ => simp
    | [_], _, _, _ => simp
    | a :: b :: t, h1, h2, h4 =>
      have := h4 a (by simp) b (by simp) (h a (h1 a (by simp)) b (h1 b (by simp)))
      simp [this] at h2
  omega

end Components

section Dedup
variable {V : Type} [DecidableEq V]
def dd : List V → List V
  | [] => []
  | a :: l => if a ∈ dd l then dd l else a :: dd l
theorem dd_mem : ∀ {l : List V} {x : V}, x ∈ dd l ↔ x ∈ l
  | [], x => by simp [dd]
  | a :: l, x => by
    have ih := @dd_mem l
    simp only [dd]
    split
    · rename_i h
      simp only [List.mem_cons, ih]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact ih.mp h
        · exact h'
    · simp [ih]
theorem dd_nodup : ∀ l : List V, (dd l).Nodup
  | [] => by simp [dd]
  | a :: l => by
    simp only [dd]
    split
    · exact dd_nodup l
    · rename_i h; exact List.nodup_cons.mpr ⟨h, dd_nodup l⟩

/-- Remove the elements of `Bs`. -/
def rem (E Bs : List V) : List V := E.filter fun e => decide (e ∉ Bs)
theorem mem_rem {E Bs : List V} {x : V} : x ∈ rem E Bs ↔ x ∈ E ∧ x ∉ Bs := by simp [rem]

theorem filter_count {E Bs : List V} (hE : E.Nodup) (hB : Bs.Nodup) (hsub : ∀ b ∈ Bs, b ∈ E) :
    (rem E Bs).length + Bs.length = E.length := by
  unfold rem
  have hp : (E.filter (fun e => decide (e ∉ Bs)) ++ Bs).Perm E := by
    rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact hsub x h
      · intro h
        by_cases hx : x ∈ Bs
        · exact Or.inr hx
        · exact Or.inl ⟨h, hx⟩
    · rw [List.nodup_append]
      refine ⟨hE.filter _, hB, ?_⟩
      intro x hx y hy e
      subst e
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      exact hx.2 hy
    · exact hE
  have := hp.length_eq
  simpa using this
end Dedup

section Key
variable {β : Type} [DecidableEq β] (H : List β)

/-- Value of a word in base `|H| + 1`, the digit of a letter being its first position in `H`. -/
def key : List β → Nat
  | [] => 0
  | a :: l => H.idxOf a * (H.length + 1) ^ l.length + key l

theorem key_lt : ∀ l : List β, key H l < (H.length + 1) ^ l.length
  | [] => by simp [key]
  | a :: l => by
    have ih := key_lt l
    have h : H.idxOf a ≤ H.length := List.idxOf_le_length
    have := mul_key (A := H.idxOf a) (B := H.length + 1) (K := (H.length + 1) ^ l.length) (by omega)
    simp only [key, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm ((H.length + 1) ^ l.length)]
    omega

theorem key_append : ∀ v x : List β, key H (v ++ x) = key H v * (H.length + 1) ^ x.length + key H x
  | [], x => by simp [key]
  | a :: v, x => by
    have ih := key_append v x
    simp only [List.cons_append, key, ih, List.length_append, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem key_inj : ∀ {l l' : List β}, l.length = l'.length → (∀ a ∈ l, a ∈ H) → (∀ a ∈ l', a ∈ H) → key H l = key H l' → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: l, b :: l', hl, h1, h2, hk => by
    have hl' : l.length = l'.length := by simpa using hl
    have k1 := key_lt H l; have k2 := key_lt H l'
    simp only [key, hl'] at hk k1 k2
    have hab : H.idxOf a = H.idxOf b := by
      rcases Nat.lt_trichotomy (H.idxOf a) (H.idxOf b) with h | h | h
      · have := mul_key (K := (H.length + 1) ^ l'.length) h; omega
      · exact h
      · have := mul_key (K := (H.length + 1) ^ l'.length) h; omega
    have e : a = b := by
      have ha := List.idxOf_lt_length_iff.mpr (h1 a (by simp))
      have hb := List.idxOf_lt_length_iff.mpr (h2 b (by simp))
      have e1 : H[H.idxOf a] = a := List.getElem_idxOf ha
      have e2 : H[H.idxOf b] = b := List.getElem_idxOf hb
      rw [← e1, ← e2]; simp only [hab]
    subst e
    have : key H l = key H l' := by rw [hab] at hk; omega
    rw [key_inj hl' (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) this]

theorem key_prefix_lt {v x y : List β} (hl : x.length = y.length) (h : key H (v ++ x) < key H (v ++ y)) : key H x < key H y := by
  rw [key_append, key_append, hl] at h; omega
theorem key_suffix_lt {v x y : List β} (h : key H (x ++ v) < key H (y ++ v)) : key H x < key H y := by
  rw [key_append, key_append] at h
  refine Nat.lt_of_not_le fun hc => ?_
  have := Nat.mul_le_mul_right ((H.length + 1) ^ v.length) hc
  omega
/-- A minimum has a minimum prefix. -/
theorem key_take_le {u x v y : List β} (hl : x.length = y.length) (h : key H (u ++ x) ≤ key H (v ++ y)) : key H u ≤ key H v := by
  rw [key_append, key_append, hl] at h
  refine Nat.le_of_not_lt fun hc => ?_
  have := mul_key (K := (H.length + 1) ^ y.length) hc
  have := key_lt H y
  omega
end Key

section Win
variable {β : Type}
/-- A window of an infinite word. -/
def win (T : Nat → β) (x m : Nat) : List β := (List.range m).map fun t => T (x + t)

@[simp] theorem win_length (T : Nat → β) (x m : Nat) : (win T x m).length = m := by simp [win]
theorem win_get (T : Nat → β) (x m t : Nat) (h : t < (win T x m).length) : (win T x m)[t] = T (x + t) := by simp [win]
theorem win_add (T : Nat → β) (x p q : Nat) : win T x (p + q) = win T x p ++ win T (x + p) q := by
  refine List.ext_getElem (by simp) ?_
  intro t h1 h2
  rw [win_get, List.getElem_append]
  split
  · rw [win_get]
  · rename_i h; rw [win_get]; simp at h ⊢; congr 1; omega
theorem win_ext {T T' : Nat → β} {x x' m : Nat} (h : ∀ t < m, T (x + t) = T' (x' + t)) : win T x m = win T' x' m := by
  refine List.ext_getElem (by simp) ?_
  intro t h1 h2
  rw [win_get, win_get]; exact h t (by simpa using h1)
theorem win_eq_iff {T T' : Nat → β} {x x' m : Nat} (h : win T x m = win T' x' m) : ∀ t < m, T (x + t) = T' (x' + t) := by
  intro t ht
  have e1 := win_get T x m t (by simpa using ht)
  have e2 := win_get T' x' m t (by simpa using ht)
  rw [← e1, ← e2]; simp only [h]
theorem win_take (T : Nat → β) (x : Nat) {p m : Nat} (h : p ≤ m) : (win T x m).take p = win T x p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [win_add, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
theorem win_drop (T : Nat → β) (x : Nat) {p m : Nat} (h : p ≤ m) : (win T x m).drop p = win T (x + p) (m - p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [win_add, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
  simp
end Win

end SCS.FH
