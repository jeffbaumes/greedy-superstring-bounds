import Superstring.FiveHalves.Blocks
/-! # Moves that split a virtual link -/
namespace SCS.FH
variable {α : Type}

theorem Adj_nil {x y : α} : Adj ([] : List (List α)) x y ↔ False := by simp [Adj]
theorem Adj_cons {X : List α} {π : List (List α)} {x y : α} : Adj (X :: π) x y ↔ adjL X x y ∨ Adj π x y := by
  simp [Adj]

section
variable {O : OvSys α} {R : α → α → Prop} {a b u w : α}

theorem avail_r {π A B : List (List α)} {X : List α} {v : Int} (hav : Avail O π v) (e : π = A ++ X :: B)
    {Y : List α} (hY : Y ∈ A ++ B) : lk O.ov X Y ≤ v := (hav A X B e Y hY).1
theorem avail_l {π A B : List (List α)} {X : List α} {v : Int} (hav : Avail O π v) (e : π = A ++ X :: B)
    {Y : List α} (hY : Y ∈ A ++ B) : lk O.ov Y X ≤ v := (hav A X B e Y hY).2

/-- (c) The end of a node is joined to its own start; a virtual link `U|V` is opened. -/
theorem move_close {A B : List (List α)} {U V : List α} (hne : ∀ nd ∈ A ++ (U ++ V) :: B, nd ≠ [])
    (hUb : U.head? = some b) (hUu : U.getLast? = some u) (hVw : V.head? = some w) (hVa : V.getLast? = some a)
    (hRl : R u w) (hR : ¬ R a b) (ho : O.ov u w ≤ O.ov a b)
    (hav : Avail O (A ++ (U ++ V) :: B) (O.ov a b)) : ∃ π', Move O R a b (A ++ (U ++ V) :: B) π' := by
  have hU0 := ne_of_last hUu
  have hV0 := ne_of_last hVa
  have k1 : lk O.ov V U = O.ov a b := lk_eq hVa hUb
  have k2 : lk O.ov U V = O.ov u w := lk_eq hUu hVw
  have t1 : lk (theta O R) V U = O.ov a b := by rw [lk_eq hVa hUb, theta_pos hR]
  have t2 : lk (theta O R) U V = 0 := by rw [lk_eq hUu hVw, theta_zero hRl]
  have h0 := O.nonneg a b
  refine ⟨A ++ (B ++ [V ++ U]), Move.of (rest := A ++ B) (olds := [U ++ V]) (news := [V ++ U]) ?_ ?_ ?_ hne ?_ ?_ ?_ ?_ ?_⟩
  · simp only [List.append_assoc]
    exact List.Perm.append_left A (List.perm_append_comm (l₁ := [U ++ V]))
  · simp
  · simpa using List.perm_append_comm
  · simp [hU0]
  · have m := move_c O hU0 hV0 A.flatten B.flatten ?_ ?_
    · simp only [nodeSum, tl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumAdj_append, t1, t2]
      have e1 : (A ++ (U ++ V) :: B).flatten = A.flatten ++ ((U ++ V) ++ B.flatten) := by simp
      have e2 : (A ++ (B ++ [V ++ U])).flatten = A.flatten ++ (B.flatten ++ (V ++ U)) := by simp
      rw [e1, e2]; omega
    · rw [k1]
      refine lk_flat_right h0 (fun nd h => hne nd (by simp [h])) (fun nd h => ?_)
      have := avail_r hav rfl (Y := nd) (by simp [h]); rwa [lk_app_l _ hV0] at this
    · rw [k1]
      refine lk_flat_left h0 (fun nd h => hne nd (by simp [h])) (fun nd h => ?_)
      have := avail_l hav rfl (Y := nd) (by simp [h]); rwa [lk_app_r _ hU0] at this
  · simp only [Adj_cons, Adj_nil, adjL_append]; exact Or.inl (Or.inr (Or.inr ⟨hVa, hUb⟩))
  · intro x y; simp only [Adj_cons, Adj_nil, adjL_append, hVa, hUb]; grind
  · intro x y; simp only [Adj_cons, Adj_nil, adjL_append, hUu, hVw]; grind

/-- (d) The end of `X` is joined to the start of `V`, inside a different node `U ++ V`. -/
theorem move_split {A B : List (List α)} {X U V : List α} (hne : ∀ nd ∈ A ++ (U ++ V) :: B, nd ≠ [])
    (hX : X ∈ A ++ B) (hXa : X.getLast? = some a) (hUu : U.getLast? = some u) (hVb : V.head? = some b)
    (hRl : R u b) (hR : ¬ R a b) (ho : O.ov u b ≤ O.ov a b)
    (hav : Avail O (A ++ (U ++ V) :: B) (O.ov a b)) : ∃ π', Move O R a b (A ++ (U ++ V) :: B) π' := by
  have hX0 := ne_of_last hXa
  have hU0 := ne_of_last hUu
  have hV0 := ne_of_head hVb
  have k1 : lk O.ov X V = O.ov a b := lk_eq hXa hVb
  have k2 : lk O.ov U V = O.ov u b := lk_eq hUu hVb
  have t1 : lk (theta O R) X V = O.ov a b := by rw [lk_eq hXa hVb, theta_pos hR]
  have t2 : lk (theta O R) U V = 0 := by rw [lk_eq hUu hVb, theta_zero hRl]
  have h0 := O.nonneg a b
  have fin : ∀ (rest π' : List (List α)), (A ++ (U ++ V) :: B).Perm (rest ++ [X, U ++ V]) →
      π'.Perm (rest ++ [X ++ V, U]) →
      sumAdj O.ov (A ++ (U ++ V) :: B).flatten ≤ sumAdj O.ov π'.flatten + O.ov a b →
      Move O R a b (A ++ (U ++ V) :: B) π' := by
    intro rest π' p1 p2 hs
    refine Move.of p1 p2 ?_ hne ?_ ?_ ?_ ?_ ?_
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      exact List.Perm.append_left X List.perm_append_comm
    · simp [hX0, hU0]
    · simp only [nodeSum, tl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumAdj_append, t1, t2]
      omega
    · simp only [Adj_cons, Adj_nil, adjL_append]; exact Or.inl (Or.inr (Or.inr ⟨hXa, hVb⟩))
    · intro x y; simp only [Adj_cons, Adj_nil, adjL_append, hXa, hVb]; grind
    · intro x y; simp only [Adj_cons, Adj_nil, adjL_append, hUu, hVb]; grind
  rcases List.mem_append.mp hX with hX | hX
  · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hX
    refine ⟨A1 ++ ((X ++ V) :: (B ++ (A2 ++ [U]))), fin (A1 ++ A2 ++ B) _ ?_ ?_ ?_⟩
    · simp only [List.append_assoc, List.cons_append]
      refine List.Perm.append_left A1 ?_
      have : (A2 ++ (B ++ [X, U ++ V])).Perm (X :: (U ++ V) :: (A2 ++ B)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      exact List.Perm.trans (List.Perm.cons X List.perm_middle) this.symm
    · simp only [List.append_assoc]
      refine List.Perm.append_left A1 ?_
      have q : (A2 ++ (B ++ [X ++ V, U])).Perm ((X ++ V) :: U :: (A2 ++ B)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      refine List.Perm.trans (List.Perm.cons _ ?_) q.symm
      rw [← List.append_assoc]
      refine List.Perm.trans List.perm_append_comm ?_
      simp only [List.singleton_append]
      exact List.Perm.cons _ List.perm_append_comm
    · have m := move_d1 O hX0 hU0 hV0 A1.flatten A2.flatten B.flatten ?_
      · rw [k2] at m
        have e1 : (A1 ++ X :: A2 ++ (U ++ V) :: B).flatten =
          A1.flatten ++ (X ++ (A2.flatten ++ ((U ++ V) ++ B.flatten))) := by simp
        have e2 : (A1 ++ ((X ++ V) :: (B ++ (A2 ++ [U])))).flatten =
          A1.flatten ++ ((X ++ V) ++ (B.flatten ++ (A2.flatten ++ U))) := by simp
        rw [e1, e2]; omega
      · rw [k1]
        have e : lk O.ov X (A2.flatten ++ U) = lk O.ov X (A2 ++ [U ++ V]).flatten := by
          have h1 : (A2 ++ [U ++ V]).flatten = (A2.flatten ++ U) ++ V := by simp
          have h2 : A2.flatten ++ U ≠ [] := by intro h; exact hU0 (List.append_eq_nil_iff.mp h).2
          rw [h1, lk_app_r _ h2]
        rw [e]
        refine lk_flat_right h0 (fun nd h => hne nd (by simp at h ⊢; rcases h with h | h <;> simp [h])) (fun nd h => ?_)
        exact avail_r hav (A := A1) (B := A2 ++ (U ++ V) :: B) (by simp) (by simp at h ⊢; rcases h with h | h <;> simp [h])
  · obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hX
    refine ⟨A ++ (U :: (B2 ++ (B1 ++ [X ++ V]))), fin (A ++ B1 ++ B2) _ ?_ ?_ ?_⟩
    · simp only [List.append_assoc]
      refine List.Perm.append_left A ?_
      have : (B1 ++ (B2 ++ [X, U ++ V])).Perm (X :: (U ++ V) :: (B1 ++ B2)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      refine List.Perm.trans ?_ this.symm
      exact List.Perm.trans (List.Perm.cons _ List.perm_middle) (List.Perm.swap _ _ _)
    · simp only [List.append_assoc]
      refine List.Perm.append_left A ?_
      have q : (B1 ++ (B2 ++ [X ++ V, U])).Perm ((X ++ V) :: U :: (B1 ++ B2)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      refine List.Perm.trans ?_ q.symm
      refine List.Perm.trans (List.Perm.cons _ ?_) (List.Perm.swap _ _ _)
      rw [← List.append_assoc]
      refine List.Perm.trans List.perm_append_comm ?_
      simp only [List.singleton_append]
      exact List.Perm.cons _ List.perm_append_comm
    · have m := move_d2 O hX0 hU0 hV0 A.flatten B1.flatten B2.flatten ?_ ?_ ?_
      · rw [k1] at m
        have e1 : (A ++ (U ++ V) :: (B1 ++ X :: B2)).flatten =
          A.flatten ++ ((U ++ V) ++ (B1.flatten ++ (X ++ B2.flatten))) := by simp
        have e2 : (A ++ (U :: (B2 ++ (B1 ++ [X ++ V])))).flatten =
          A.flatten ++ (U ++ (B2.flatten ++ (B1.flatten ++ (X ++ V)))) := by simp
        rw [e1, e2]; omega
      · rw [k1]
        refine lk_flat_right h0 (fun nd h => hne nd (by simp [h])) (fun nd h => ?_)
        exact avail_r hav (A := A ++ (U ++ V) :: B1) (B := B2) (by simp) (by simp [h])
      · rw [k1, k2]; exact ho
      · rw [k1]
        have e : lk O.ov V (B1.flatten ++ X) = lk O.ov (U ++ V) (B1 ++ [X]).flatten := by
          rw [lk_app_l _ hV0]; simp
        rw [e]
        refine lk_flat_right h0 (fun nd h => hne nd (by simp at h ⊢; rcases h with h | h <;> simp [h])) (fun nd h => ?_)
        exact avail_r hav rfl (by simp at h ⊢; rcases h with h | h <;> simp [h])

/-- (d') The end of `U`, inside a different node `U ++ V`, is joined to the start of `X`. -/
theorem move_split' {A B : List (List α)} {X U V : List α} (hne : ∀ nd ∈ A ++ (U ++ V) :: B, nd ≠ [])
    (hX : X ∈ A ++ B) (hXb : X.head? = some b) (hUa : U.getLast? = some a) (hVw : V.head? = some w)
    (hRl : R a w) (hR : ¬ R a b) (ho : O.ov a w ≤ O.ov a b)
    (hav : Avail O (A ++ (U ++ V) :: B) (O.ov a b)) : ∃ π', Move O R a b (A ++ (U ++ V) :: B) π' := by
  have hX0 := ne_of_head hXb
  have hU0 := ne_of_last hUa
  have hV0 := ne_of_head hVw
  have k1 : lk O.ov U X = O.ov a b := lk_eq hUa hXb
  have k2 : lk O.ov U V = O.ov a w := lk_eq hUa hVw
  have t1 : lk (theta O R) U X = O.ov a b := by rw [lk_eq hUa hXb, theta_pos hR]
  have t2 : lk (theta O R) U V = 0 := by rw [lk_eq hUa hVw, theta_zero hRl]
  have h0 := O.nonneg a b
  have fin : ∀ (rest π' : List (List α)), (A ++ (U ++ V) :: B).Perm (rest ++ [X, U ++ V]) →
      π'.Perm (rest ++ [U ++ X, V]) →
      sumAdj O.ov (A ++ (U ++ V) :: B).flatten ≤ sumAdj O.ov π'.flatten + O.ov a b →
      Move O R a b (A ++ (U ++ V) :: B) π' := by
    intro rest π' p1 p2 hs
    refine Move.of p1 p2 ?_ hne ?_ ?_ ?_ ?_ ?_
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right V List.perm_append_comm
    · simp [hU0, hV0]
    · simp only [nodeSum, tl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumAdj_append, t1, t2]
      omega
    · simp only [Adj_cons, Adj_nil, adjL_append]; exact Or.inl (Or.inr (Or.inr ⟨hUa, hXb⟩))
    · intro x y; simp only [Adj_cons, Adj_nil, adjL_append, hUa, hXb]; grind
    · intro x y; simp only [Adj_cons, Adj_nil, adjL_append, hUa, hVw]; grind
  rcases List.mem_append.mp hX with hX | hX
  · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hX
    refine ⟨(U ++ X) :: (A2 ++ (A1 ++ V :: B)), fin (A1 ++ A2 ++ B) _ ?_ ?_ ?_⟩
    · simp only [List.append_assoc, List.cons_append]
      refine List.Perm.append_left A1 ?_
      have : (A2 ++ (B ++ [X, U ++ V])).Perm (X :: (U ++ V) :: (A2 ++ B)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      exact List.Perm.trans (List.Perm.cons X List.perm_middle) this.symm
    · have q : (A1 ++ A2 ++ B ++ [U ++ X, V]).Perm ((U ++ X) :: V :: (A1 ++ A2 ++ B)) := List.perm_append_comm
      refine List.Perm.trans (List.Perm.cons _ ?_) q.symm
      rw [← List.append_assoc]
      refine List.Perm.trans List.perm_middle (List.Perm.cons _ ?_)
      exact List.Perm.append_right B List.perm_append_comm
    · have m := move_d2' O hX0 hU0 hV0 A1.flatten A2.flatten B.flatten ?_ ?_ ?_
      · rw [k1] at m
        have e1 : (A1 ++ X :: A2 ++ (U ++ V) :: B).flatten =
          A1.flatten ++ (X ++ (A2.flatten ++ ((U ++ V) ++ B.flatten))) := by simp
        have e2 : ((U ++ X) :: (A2 ++ (A1 ++ V :: B))).flatten =
          (U ++ X) ++ (A2.flatten ++ (A1.flatten ++ (V ++ B.flatten))) := by simp
        rw [e1, e2]; omega
      · rw [k1]
        refine lk_flat_left h0 (fun nd h => hne nd (by simp [h])) (fun nd h => ?_)
        exact avail_l hav (A := A1) (B := A2 ++ (U ++ V) :: B) (by simp) (by simp [h])
      · rw [k1, k2]; exact ho
      · rw [k1]
        have e : lk O.ov (X ++ A2.flatten) U = lk O.ov (X :: A2).flatten (U ++ V) := by
          rw [lk_app_r _ hU0]; simp
        rw [e]
        refine lk_flat_left h0 (fun nd h => hne nd (by simp at h ⊢; rcases h with h | h <;> simp [h])) (fun nd h => ?_)
        exact avail_l hav rfl (by simp at h ⊢; rcases h with h | h <;> simp [h])
  · obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hX
    refine ⟨V :: (B1 ++ (A ++ ((U ++ X) :: B2))), fin (A ++ B1 ++ B2) _ ?_ ?_ ?_⟩
    · simp only [List.append_assoc]
      refine List.Perm.append_left A ?_
      have : (B1 ++ (B2 ++ [X, U ++ V])).Perm (X :: (U ++ V) :: (B1 ++ B2)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      refine List.Perm.trans ?_ this.symm
      exact List.Perm.trans (List.Perm.cons _ List.perm_middle) (List.Perm.swap _ _ _)
    · have q : (A ++ B1 ++ B2 ++ [U ++ X, V]).Perm ((U ++ X) :: V :: (A ++ B1 ++ B2)) := List.perm_append_comm
      refine List.Perm.trans ?_ q.symm
      refine List.Perm.trans (List.Perm.cons _ ?_) (List.Perm.swap _ _ _)
      rw [← List.append_assoc]
      refine List.Perm.trans List.perm_middle (List.Perm.cons _ ?_)
      exact List.Perm.append_right B2 List.perm_append_comm
    · have m := move_d1' O hX0 hU0 hV0 A.flatten B1.flatten B2.flatten ?_
      · rw [k2] at m
        have e1 : (A ++ (U ++ V) :: (B1 ++ X :: B2)).flatten =
          A.flatten ++ ((U ++ V) ++ (B1.flatten ++ (X ++ B2.flatten))) := by simp
        have e2 : (V :: (B1 ++ (A ++ ((U ++ X) :: B2)))).flatten =
          V ++ (B1.flatten ++ (A.flatten ++ ((U ++ X) ++ B2.flatten))) := by simp
        rw [e1, e2]; omega
      · rw [k1]
        have e : lk O.ov (V ++ B1.flatten) X = lk O.ov ((U ++ V) :: B1).flatten X := by
          have h1 : ((U ++ V) :: B1).flatten = U ++ (V ++ B1.flatten) := by simp
          have h2 : V ++ B1.flatten ≠ [] := by intro h; exact hV0 (List.append_eq_nil_iff.mp h).1
          rw [h1, lk_app_l _ h2]
        rw [e]
        refine lk_flat_left h0 (fun nd h => hne nd (by simp at h ⊢; rcases h with h | h <;> simp [h])) (fun nd h => ?_)
        exact avail_l hav (A := A ++ (U ++ V) :: B1) (B := B2) (by simp) (by simp at h ⊢; rcases h with h | h <;> simp [h])

/-- (e) The end of `U ++ (V ++ W)` is joined to the start of `V`; both links are opened. -/
theorem move_self {A B : List (List α)} {U V W : List α} {p q : α}
    (hne : ∀ nd ∈ A ++ (U ++ (V ++ W)) :: B, nd ≠ [])
    (hUu : U.getLast? = some u) (hVb : V.head? = some b) (hVp : V.getLast? = some p) (hWq : W.head? = some q)
    (hWa : W.getLast? = some a) (hR1 : R u b) (hR2 : R p q) (hR : ¬ R a b)
    (ho : O.ov u b ≤ O.ov a b) (ho2 : O.ov p q ≤ O.ov a b)
    (hav : Avail O (A ++ (U ++ (V ++ W)) :: B) (O.ov a b)) :
    ∃ π', Move O R a b (A ++ (U ++ (V ++ W)) :: B) π' := by
  have hU0 := ne_of_last hUu
  have hV0 := ne_of_last hVp
  have hW0 := ne_of_last hWa
  have k1 : lk O.ov W V = O.ov a b := lk_eq hWa hVb
  have k2 : lk O.ov U V = O.ov u b := lk_eq hUu hVb
  have k3 : lk O.ov V W = O.ov p q := lk_eq hVp hWq
  have t1 : lk (theta O R) W V = O.ov a b := by rw [lk_eq hWa hVb, theta_pos hR]
  have t2 : lk (theta O R) U (V ++ W) = 0 := by rw [lk_app_r _ hV0, lk_eq hUu hVb, theta_zero hR1]
  have t3 : lk (theta O R) V W = 0 := by rw [lk_eq hVp hWq, theta_zero hR2]
  have h0 := O.nonneg a b
  refine ⟨A ++ (U :: (B ++ [W ++ V])), Move.of (rest := A ++ B) (olds := [U ++ (V ++ W)]) (news := [U, W ++ V]) ?_ ?_ ?_ hne ?_ ?_ ?_ ?_ ?_⟩
  · simp only [List.append_assoc]
    exact List.Perm.append_left A (List.perm_append_comm (l₁ := [U ++ (V ++ W)]))
  · simp only [List.append_assoc]
    refine List.Perm.append_left A ?_
    exact List.perm_middle.symm
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.Perm.append_left U List.perm_append_comm
  · simp [hU0, hV0]
  · have m := move_e O hU0 hV0 hW0 A.flatten B.flatten ?_ ?_
    · rw [k3] at m
      simp only [nodeSum, tl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumAdj_append (theta O R), t1, t2, t3]
      have e1 : (A ++ (U ++ (V ++ W)) :: B).flatten = A.flatten ++ ((U ++ (V ++ W)) ++ B.flatten) := by simp
      have e2 : (A ++ (U :: (B ++ [W ++ V]))).flatten = A.flatten ++ (U ++ (B.flatten ++ (W ++ V))) := by simp
      rw [e1, e2]; omega
    · rw [k1]
      refine lk_flat_right h0 (fun nd h => hne nd (by simp [h])) (fun nd h => ?_)
      have := avail_r hav rfl (Y := nd) (by simp [h])
      have h2 : V ++ W ≠ [] := by intro h; exact hW0 (List.append_eq_nil_iff.mp h).2
      rwa [lk_app_l _ h2, lk_app_l _ hW0] at this
    · rw [k1, k2]; exact ho
  · simp only [Adj_cons, Adj_nil, adjL_append]; exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hWa, hVb⟩)))
  · intro x y; simp only [Adj_cons, Adj_nil, adjL_append, hWa, hVb]; grind
  · intro x y
    have hd : (V ++ W).head? = some b := by
      cases V with
      | nil => exact absurd rfl hV0
      | cons v0 V => simpa using hVb
    simp only [Adj_cons, Adj_nil, adjL_append, hUu, hd, hVp, hWq]; grind

/-- (e') The end of `W` is joined to the start of the node `(U ++ W) ++ V`; both links are opened. -/
theorem move_self' {A B : List (List α)} {U V W : List α} {p q : α}
    (hne : ∀ nd ∈ A ++ ((U ++ W) ++ V) :: B, nd ≠ [])
    (hUb : U.head? = some b) (hUp : U.getLast? = some p) (hWq : W.head? = some q) (hWa : W.getLast? = some a)
    (hVw : V.head? = some w) (hR1 : R a w) (hR2 : R p q) (hR : ¬ R a b)
    (ho : O.ov a w ≤ O.ov a b) (ho2 : O.ov p q ≤ O.ov a b)
    (hav : Avail O (A ++ ((U ++ W) ++ V) :: B) (O.ov a b)) :
    ∃ π', Move O R a b (A ++ ((U ++ W) ++ V) :: B) π' := by
  have hU0 := ne_of_last hUp
  have hV0 := ne_of_head hVw
  have hW0 := ne_of_last hWa
  have k1 : lk O.ov W U = O.ov a b := lk_eq hWa hUb
  have k2 : lk O.ov W V = O.ov a w := lk_eq hWa hVw
  have k3 : lk O.ov U W = O.ov p q := lk_eq hUp hWq
  have t1 : lk (theta O R) W U = O.ov a b := by rw [lk_eq hWa hUb, theta_pos hR]
  have t2 : lk (theta O R) (U ++ W) V = 0 := by rw [lk_app_l _ hW0, lk_eq hWa hVw, theta_zero hR1]
  have t3 : lk (theta O R) U W = 0 := by rw [lk_eq hUp hWq, theta_zero hR2]
  have h0 := O.nonneg a b
  refine ⟨(W ++ U) :: (A ++ V :: B), Move.of (rest := A ++ B) (olds := [(U ++ W) ++ V]) (news := [W ++ U, V]) ?_ ?_ ?_ hne ?_ ?_ ?_ ?_ ?_⟩
  · simp only [List.append_assoc A B]
    exact List.Perm.append_left A (List.perm_append_comm (l₁ := [(U ++ W) ++ V]))
  · have q : (A ++ B ++ [W ++ U, V]).Perm ((W ++ U) :: V :: (A ++ B)) := List.perm_append_comm
    refine List.Perm.trans (List.Perm.cons _ ?_) q.symm
    exact List.perm_middle
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.Perm.append_right V List.perm_append_comm
  · simp [hW0, hV0]
  · have m := move_e' O hU0 hW0 hV0 A.flatten B.flatten ?_ ?_
    · rw [k3] at m
      simp only [nodeSum, tl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumAdj_append (theta O R), t1, t2, t3]
      have e1 : (A ++ ((U ++ W) ++ V) :: B).flatten = A.flatten ++ (((U ++ W) ++ V) ++ B.flatten) := by simp
      have e2 : ((W ++ U) :: (A ++ V :: B)).flatten = (W ++ U) ++ (A.flatten ++ (V ++ B.flatten)) := by simp
      rw [e1, e2]; omega
    · rw [k1, k2]; exact ho
    · rw [k1]
      refine lk_flat_left h0 (fun nd h => hne nd (by simp [h])) (fun nd h => ?_)
      have := avail_l hav rfl (Y := nd) (by simp [h])
      have h2 : U ++ W ≠ [] := by intro h; exact hU0 (List.append_eq_nil_iff.mp h).1
      rwa [lk_app_r _ h2, lk_app_r _ hU0] at this
  · simp only [Adj_cons, Adj_nil, adjL_append]; exact Or.inl (Or.inr (Or.inr ⟨hWa, hUb⟩))
  · intro x y; simp only [Adj_cons, Adj_nil, adjL_append, hWa, hUb]; grind
  · intro x y
    have hl : (U ++ W).getLast? = some a := by
      rw [List.getLast?_append, hWa]; simp
    simp only [Adj_cons, Adj_nil, adjL_append, hl, hVw, hUp, hWq]; grind

end
end SCS.FH
