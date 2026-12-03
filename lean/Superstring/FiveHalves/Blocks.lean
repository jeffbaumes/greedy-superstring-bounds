import Superstring.FiveHalves.Adj
/-! # Moves on arrangements of nodes -/
namespace SCS.FH
variable {α : Type}

def tl (f : α → Int) (l : List α) : Int := (l.map f).sum

theorem tl_nil (f : α → Int) : tl f [] = 0 := rfl
theorem tl_append (f : α → Int) (A B : List α) : tl f (A ++ B) = tl f A + tl f B := by
  simp [tl]
theorem tl_perm {f : α → Int} {A B : List α} (h : A.Perm B) : tl f A = tl f B := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [tl, List.map_cons, List.sum_cons] at *; omega
  | swap x y l => simp only [tl, List.map_cons, List.sum_cons]; omega
  | trans _ _ ih1 ih2 => omega

def nodeSum (θ : α → α → Int) (π : List (List α)) : Int := tl (sumAdj θ) π

/-- `x` directly precedes `y` inside a node. -/
def Adj (π : List (List α)) (x y : α) : Prop := ∃ nd ∈ π, adjL nd x y

open Classical in
/-- Overlap, counted 0 on virtual links. -/
noncomputable def theta (O : OvSys α) (R : α → α → Prop) (a b : α) : Int := if R a b then 0 else O.ov a b

noncomputable def Phi (O : OvSys α) (R : α → α → Prop) (π : List (List α)) : Int :=
  2 * tl O.len π.flatten - nodeSum (theta O R) π - sumAdj O.ov π.flatten

theorem theta_pos {O : OvSys α} {R : α → α → Prop} {a b : α} (h : ¬ R a b) : theta O R a b = O.ov a b := by
  simp [theta, h]
theorem theta_zero {O : OvSys α} {R : α → α → Prop} {a b : α} (h : R a b) : theta O R a b = 0 := by
  simp [theta, h]

theorem lk_eq {f : α → α → Int} {X Y : List α} {a b : α} (hX : X.getLast? = some a) (hY : Y.head? = some b) :
    lk f X Y = f a b := by simp [lk, hX, hY]

theorem ne_of_last {X : List α} {a : α} (h : X.getLast? = some a) : X ≠ [] := by
  rintro rfl; simp at h
theorem ne_of_head {X : List α} {a : α} (h : X.head? = some a) : X ≠ [] := by
  rintro rfl; simp at h

/-- Links between different nodes are at most `v`, in both directions. -/
def Avail (O : OvSys α) (π : List (List α)) (v : Int) : Prop :=
  ∀ A X B, π = A ++ X :: B → ∀ Y, Y ∈ A ++ B → lk O.ov X Y ≤ v ∧ lk O.ov Y X ≤ v

theorem lk_flat_right {f : α → α → Int} {X : List α} {v : Int} (h0 : 0 ≤ v) {B : List (List α)}
    (hne : ∀ nd ∈ B, nd ≠ []) (h : ∀ nd ∈ B, lk f X nd ≤ v) : lk f X B.flatten ≤ v := by
  cases B with
  | nil => simpa using h0
  | cons Z B =>
    rw [List.flatten_cons, lk_app_r f (hne Z (by simp))]
    exact h Z (by simp)

theorem lk_flat_left {f : α → α → Int} {X : List α} {v : Int} (h0 : 0 ≤ v) {A : List (List α)}
    (hne : ∀ nd ∈ A, nd ≠ []) (h : ∀ nd ∈ A, lk f nd X ≤ v) : lk f A.flatten X ≤ v := by
  by_cases hA : A = []
  · subst hA; simpa using h0
  · obtain ⟨A', Z, rfl⟩ := exists_concat hA
    have : (A' ++ [Z]).flatten = A'.flatten ++ Z := by simp
    rw [this, lk_app_l f (hne Z (by simp))]
    exact h Z (by simp)

structure Move (O : OvSys α) (R : α → α → Prop) (a b : α) (π π' : List (List α)) : Prop where
  perm : π'.flatten.Perm π.flatten
  ne : ∀ nd ∈ π', nd ≠ []
  phi : Phi O R π' ≤ Phi O R π
  new : Adj π' a b
  sub : ∀ x y, Adj π' x y → Adj π x y ∨ (x = a ∧ y = b)
  keep : ∀ x y, Adj π x y → ¬ R x y → Adj π' x y

/-- Reduce a move to a change of some nodes (`olds` to `news`), the others being kept. -/
theorem Move.of {O : OvSys α} {R : α → α → Prop} {a b : α} {π π' rest olds news : List (List α)}
    (h1 : π.Perm (rest ++ olds)) (h2 : π'.Perm (rest ++ news))
    (hf : news.flatten.Perm olds.flatten) (hne : ∀ nd ∈ π, nd ≠ []) (hnn : ∀ nd ∈ news, nd ≠ [])
    (hg : nodeSum (theta O R) olds + sumAdj O.ov π.flatten ≤ nodeSum (theta O R) news + sumAdj O.ov π'.flatten)
    (hnew : Adj news a b)
    (hsub : ∀ x y, Adj news x y → Adj olds x y ∨ (x = a ∧ y = b))
    (hkeep : ∀ x y, Adj olds x y → ¬ R x y → Adj news x y) : Move O R a b π π' := by
  have p1 : π'.flatten.Perm π.flatten := by
    refine (h2.flatten).trans (List.Perm.trans ?_ (h1.flatten).symm)
    simp only [List.flatten_append]
    exact List.Perm.append_left _ hf
  refine ⟨p1, ?_, ?_, ?_, ?_, ?_⟩
  · intro nd h
    rw [h2.mem_iff, List.mem_append] at h
    rcases h with h | h
    · exact hne nd (by rw [h1.mem_iff]; simp [h])
    · exact hnn nd h
  · have e1 : nodeSum (theta O R) π = nodeSum (theta O R) rest + nodeSum (theta O R) olds := by
      simp only [nodeSum]; rw [tl_perm h1, tl_append]
    have e2 : nodeSum (theta O R) π' = nodeSum (theta O R) rest + nodeSum (theta O R) news := by
      simp only [nodeSum]; rw [tl_perm h2, tl_append]
    have e3 := tl_perm (f := O.len) p1
    simp only [Phi]; omega
  · obtain ⟨nd, h, e⟩ := hnew
    exact ⟨nd, by rw [h2.mem_iff]; simp [h], e⟩
  · rintro x y ⟨nd, h, e⟩
    rw [h2.mem_iff, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl ⟨nd, by rw [h1.mem_iff]; simp [h], e⟩
    · rcases hsub x y ⟨nd, h, e⟩ with ⟨nd', h', e'⟩ | h'
      · exact Or.inl ⟨nd', by rw [h1.mem_iff]; simp [h'], e'⟩
      · exact Or.inr h'
  · rintro x y ⟨nd, h, e⟩ hR
    rw [h1.mem_iff, List.mem_append] at h
    rcases h with h | h
    · exact ⟨nd, by rw [h2.mem_iff]; simp [h], e⟩
    · obtain ⟨nd', h', e'⟩ := hkeep x y ⟨nd, h, e⟩ hR
      exact ⟨nd', by rw [h2.mem_iff]; simp [h'], e'⟩

theorem flat3 (A B : List (List α)) (X : List α) : (A ++ X :: B).flatten = A.flatten ++ (X ++ B.flatten) := by
  simp

section
variable {O : OvSys α} {R : α → α → Prop} {a b : α}

/-- Joining two different nodes. -/
theorem move_join {A B : List (List α)} {X Y : List α} (hne : ∀ nd ∈ A ++ X :: B, nd ≠ [])
    (hY : Y ∈ A ++ B) (hXa : X.getLast? = some a) (hYb : Y.head? = some b) (hR : ¬ R a b)
    (hav : Avail O (A ++ X :: B) (O.ov a b)) : ∃ π', Move O R a b (A ++ X :: B) π' := by
  have hX0 := ne_of_last hXa
  have hY0 := ne_of_head hYb
  have hK : lk O.ov X Y = O.ov a b := lk_eq hXa hYb
  have hθ : lk (theta O R) X Y = O.ov a b := by rw [lk_eq hXa hYb, theta_pos hR]
  have h0 := O.nonneg a b
  have fin : ∀ (π rest π' : List (List α)), π = A ++ X :: B → π.Perm (rest ++ [X, Y]) → π'.Perm (rest ++ [X ++ Y]) →
      sumAdj O.ov π.flatten ≤ sumAdj O.ov π'.flatten + O.ov a b → Move O R a b π π' := by
    intro π rest π' e p1 p2 hs
    refine Move.of p1 p2 (by simp) (by rw [e]; exact hne) (by simp [hX0]) ?_ ?_ ?_ ?_
    · simp only [nodeSum, tl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumAdj_append, hθ]
      omega
    · exact ⟨X ++ Y, by simp, by rw [adjL_append]; exact Or.inr (Or.inr ⟨hXa, hYb⟩)⟩
    · rintro x y ⟨nd, h, e⟩
      simp at h; subst h
      rw [adjL_append] at e
      rcases e with e | e | ⟨e1, e2⟩
      · exact Or.inl ⟨X, by simp, e⟩
      · exact Or.inl ⟨Y, by simp, e⟩
      · rw [hXa] at e1; rw [hYb] at e2
        simp at e1 e2; exact Or.inr ⟨e1.symm, e2.symm⟩
    · rintro x y ⟨nd, h, e1⟩ -
      refine ⟨X ++ Y, by simp, ?_⟩
      rw [adjL_append]
      simp at h; rcases h with rfl | rfl
      · exact Or.inl e1
      · exact Or.inr (Or.inl e1)
  rcases List.mem_append.mp hY with hY | hY
  · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hY
    refine ⟨A1 ++ (B ++ (A2 ++ [X ++ Y])), fin _ (A1 ++ A2 ++ B) _ rfl ?_ ?_ ?_⟩
    · simp only [List.append_assoc, List.cons_append]
      refine List.Perm.append_left A1 ?_
      refine (List.perm_middle (l₁ := Y :: A2)).trans ?_
      have : (A2 ++ (B ++ [X, Y])).Perm (X :: Y :: (A2 ++ B)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      exact List.Perm.trans (List.Perm.refl _) this.symm
    · simp only [List.append_assoc]
      refine List.Perm.append_left A1 ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    · have m := move_a2 O hX0 hY0 A1.flatten A2.flatten B.flatten ?_ ?_ ?_
      · rw [hK] at m; simpa using m
      · rw [hK]; exact lk_flat_right h0 (fun nd h => hne nd (by simp [h])) (fun nd h => (hav _ X B rfl nd (by simp [h])).1)
      · rw [hK]
        refine lk_flat_left h0 (fun nd h => hne nd (by simp [h])) (fun nd h => ?_)
        exact (hav A1 Y (A2 ++ X :: B) (by simp) nd (by simp [h])).2
      · rw [hK]
        have e : A2.flatten ++ X = (A2 ++ [X]).flatten := by simp
        rw [e]
        refine lk_flat_right h0 (fun nd h => hne nd (by simp at h ⊢; rcases h with h | h <;> simp [h])) (fun nd h => ?_)
        exact (hav A1 Y (A2 ++ X :: B) (by simp) nd (by simp at h ⊢; rcases h with h | h <;> simp [h])).1
  · obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hY
    refine ⟨A ++ ((X ++ Y) :: (B2 ++ B1)), fin _ (A ++ B1 ++ B2) _ rfl ?_ ?_ ?_⟩
    · simp only [List.append_assoc]
      refine List.Perm.append_left A ?_
      have : (B1 ++ (B2 ++ [X, Y])).Perm (X :: Y :: (B1 ++ B2)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      refine List.Perm.trans ?_ this.symm
      exact List.Perm.cons X List.perm_middle
    · simp only [List.append_assoc]
      refine List.Perm.append_left A ?_
      rw [← List.append_assoc]
      refine List.Perm.trans ?_ List.perm_append_comm
      simp only [List.cons_append, List.nil_append]
      exact List.Perm.cons _ List.perm_append_comm
    · have m := move_a1 O hX0 hY0 A.flatten B1.flatten B2.flatten ?_ ?_
      · rw [hK] at m; simpa using m
      · rw [hK]; exact lk_flat_right h0 (fun nd h => hne nd (by simp [h])) (fun nd h => (hav A X _ rfl nd (by simp [h])).1)
      · rw [hK]
        refine lk_flat_left h0 (fun nd h => hne nd (by simp [h])) (fun nd h => ?_)
        exact (hav (A ++ X :: B1) Y B2 (by simp) nd (by simp [h])).2

end
end SCS.FH
