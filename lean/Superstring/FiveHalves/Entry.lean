import Superstring.FiveHalves.Blocks2
/-! # Entry of a whole cycle -/
namespace SCS.FH
variable {α : Type}

structure Entry (O : OvSys α) (R : α → α → Prop) (a b : α) (T : List α) (π π' : List (List α)) : Prop where
  perm : π'.flatten.Perm (T ++ π.flatten)
  ne : ∀ nd ∈ π', nd ≠ []
  phi : Phi O R π' ≤ Phi O R π + (2 * tl O.len T - csum O.ov T - sumAdj (theta O R) T - O.ov a b)
  new : Adj π' a b
  sub : ∀ x y, Adj π' x y → Adj π x y ∨ adjL T x y ∨ (x = a ∧ y = b)
  keep : ∀ x y, Adj π x y → Adj π' x y
  inside : ∀ x y, adjL T x y → Adj π' x y

section
variable {O : OvSys α} {R : α → α → Prop} {a b : α}

private theorem entry_aux {A B : List (List α)} {X N T : List α} (hne : ∀ nd ∈ A ++ X :: B, nd ≠ [])
    (hN : N.Perm (T ++ X)) (hN0 : N ≠ [])
    (hθ : sumAdj (theta O R) N = sumAdj (theta O R) X + sumAdj (theta O R) T + O.ov a b)
    (hS : sumAdj O.ov (A ++ X :: B).flatten + csum O.ov T ≤ sumAdj O.ov (A ++ N :: B).flatten)
    (hnew : adjL N a b) (hsub : ∀ x y, adjL N x y ↔ adjL X x y ∨ adjL T x y ∨ (x = a ∧ y = b)) :
    Entry O R a b T (A ++ X :: B) (A ++ N :: B) := by
  have hp : (A ++ N :: B).flatten.Perm (T ++ (A ++ X :: B).flatten) := by
    simp only [flat3]
    have h1 : (A.flatten ++ (N ++ B.flatten)).Perm (A.flatten ++ ((T ++ X) ++ B.flatten)) :=
      List.Perm.append_left _ (List.Perm.append_right _ hN)
    refine h1.trans ?_
    rw [List.append_assoc T, ← List.append_assoc, ← List.append_assoc T]
    exact List.Perm.append_right _ List.perm_append_comm
  refine ⟨hp, ?_, ?_, ⟨N, by simp, hnew⟩, ?_, ?_, ?_⟩
  · intro nd h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact hne nd (by simp [h])
    · exact hN0
    · exact hne nd (by simp [h])
  · have e := tl_perm (f := O.len) hp
    rw [tl_append] at e
    have e1 : nodeSum (theta O R) (A ++ N :: B) =
        nodeSum (theta O R) (A ++ X :: B) - sumAdj (theta O R) X + sumAdj (theta O R) N := by
      simp only [nodeSum, tl, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    simp only [Phi]; omega
  · rintro x y ⟨nd, h, e⟩
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact Or.inl ⟨nd, by simp [h], e⟩
    · rcases (hsub x y).mp e with e | e | e
      · exact Or.inl ⟨X, by simp, e⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    · exact Or.inl ⟨nd, by simp [h], e⟩
  · rintro x y ⟨nd, h, e⟩
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact ⟨nd, by simp [h], e⟩
    · exact ⟨N, by simp, (hsub x y).mpr (Or.inl e)⟩
    · exact ⟨nd, by simp [h], e⟩
  · intro x y e
    exact ⟨N, by simp, (hsub x y).mpr (Or.inr (Or.inl e))⟩

/-- (b) A cycle, rotated to `T`, enters after the node `X`. -/
theorem move_entry {A B : List (List α)} {X T : List α} {t : α} (hne : ∀ nd ∈ A ++ X :: B, nd ≠ [])
    (hXa : X.getLast? = some a) (hTb : T.head? = some b) (hTt : T.getLast? = some t) (hR : ¬ R a b)
    (ho : O.ov t b ≤ O.ov a b) (hav : Avail O (A ++ X :: B) (O.ov a b)) :
    ∃ π', Entry O R a b T (A ++ X :: B) π' := by
  have hX0 := ne_of_last hXa
  have hT0 := ne_of_head hTb
  have k1 : lk O.ov X T = O.ov a b := lk_eq hXa hTb
  have k2 : lk O.ov T T = O.ov t b := lk_eq hTt hTb
  have t1 : lk (theta O R) X T = O.ov a b := by rw [lk_eq hXa hTb, theta_pos hR]
  refine ⟨A ++ (X ++ T) :: B, entry_aux hne List.perm_append_comm (by simp [hX0]) ?_ ?_ ?_ ?_⟩
  · rw [sumAdj_append, t1]
  · have m := move_b O hX0 hT0 A.flatten B.flatten ?_ ?_
    · simp only [flat3, csum]; omega
    · rw [k1]
      exact lk_flat_right (O.nonneg a b) (fun nd h => hne nd (by simp [h])) (fun nd h => avail_r hav rfl (by simp [h]))
    · rw [k1, k2]; exact ho
  · rw [adjL_append]; exact Or.inr (Or.inr ⟨hXa, hTb⟩)
  · intro x y; rw [adjL_append, hXa, hTb]; grind

/-- (b') A cycle, rotated to `T`, enters before the node `X`. -/
theorem move_entry' {A B : List (List α)} {X T : List α} {t : α} (hne : ∀ nd ∈ A ++ X :: B, nd ≠ [])
    (hXb : X.head? = some b) (hTa : T.getLast? = some a) (hTt : T.head? = some t) (hR : ¬ R a b)
    (ho : O.ov a t ≤ O.ov a b) (hav : Avail O (A ++ X :: B) (O.ov a b)) :
    ∃ π', Entry O R a b T (A ++ X :: B) π' := by
  have hX0 := ne_of_head hXb
  have hT0 := ne_of_last hTa
  have k1 : lk O.ov T X = O.ov a b := lk_eq hTa hXb
  have k2 : lk O.ov T T = O.ov a t := lk_eq hTa hTt
  have t1 : lk (theta O R) T X = O.ov a b := by rw [lk_eq hTa hXb, theta_pos hR]
  refine ⟨A ++ (T ++ X) :: B, entry_aux hne (List.Perm.refl _) (by simp [hX0]) ?_ ?_ ?_ ?_⟩
  · rw [sumAdj_append, t1]; omega
  · have m := move_b' O hX0 hT0 A.flatten B.flatten ?_ ?_
    · simp only [flat3, csum]; omega
    · rw [k1]
      exact lk_flat_left (O.nonneg a b) (fun nd h => hne nd (by simp [h])) (fun nd h => avail_l hav rfl (by simp [h]))
    · rw [k1, k2]; exact ho
  · rw [adjL_append]; exact Or.inr (Or.inr ⟨hTa, hXb⟩)
  · intro x y; rw [adjL_append, hTa, hXb]; grind

end
end SCS.FH
