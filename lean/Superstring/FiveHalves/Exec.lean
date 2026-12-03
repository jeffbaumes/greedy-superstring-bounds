import Superstring.FiveHalves.Corollary
/-! # From executions of greedy (`GreedyOutput`) to the blocking rule -/
namespace SCS.FH

section Erase
variable {γ δ : Type}

theorem perm_eraseIdx : ∀ (l : List γ) (k : Nat) (h : k < l.length), l.Perm (l[k] :: l.eraseIdx k)
  | a :: l, 0, _ => by simp
  | a :: l, k + 1, h => by
    have h' : k < l.length := by simpa using h
    have := perm_eraseIdx l k h'
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.cons a this).trans (List.Perm.swap _ _ _)

def e2 (l : List γ) (i j : Nat) : List γ := (l.eraseIdx (max i j)).eraseIdx (min i j)

theorem map_eraseIdx' (f : γ → δ) : ∀ (l : List γ) (k : Nat), (l.eraseIdx k).map f = (l.map f).eraseIdx k
  | [], _ => by simp
  | a :: l, 0 => by simp
  | a :: l, k + 1 => by simp [map_eraseIdx' f l k]

theorem map_e2 (f : γ → δ) (l : List γ) (i j : Nat) : (e2 l i j).map f = e2 (l.map f) i j := by
  simp only [e2, map_eraseIdx']

theorem perm_e2 (l : List γ) {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) :
    l.Perm (l[i] :: l[j] :: e2 l i j) := by
  have hmax : max i j < l.length := by omega
  have hmin : min i j < (l.eraseIdx (max i j)).length := by rw [List.length_eraseIdx]; split <;> omega
  have p1 := perm_eraseIdx l (max i j) hmax
  have p2 := perm_eraseIdx (l.eraseIdx (max i j)) (min i j) hmin
  have hget : (l.eraseIdx (max i j))[min i j] = l[min i j]'(by omega) := by
    rw [List.getElem_eraseIdx]; split
    · rfl
    · omega
  rw [hget] at p2
  have p3 : l.Perm (l[max i j] :: l[min i j]'(by omega) :: e2 l i j) := p1.trans (List.Perm.cons _ p2)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have e1 : max i j = j := by omega
    have e3 : min i j = i := by omega
    simp only [e1, e3] at p3
    exact p3.trans (List.Perm.swap _ _ _)
  · have e1 : max i j = i := by omega
    have e3 : min i j = j := by omega
    simp only [e1, e3] at p3
    exact p3

end Erase

/-- Connection by `E`-edges. -/
inductive Conn {ι : Type} (E : ι → ι → Prop) : ι → ι → Prop
  | refl (a : ι) : Conn E a a
  | step {a b c : ι} : E a b → Conn E b c → Conn E a c

theorem Conn.mono {ι : Type} {E E' : ι → ι → Prop} (h : ∀ x y, E x y → E' x y) {a b : ι} (c : Conn E a b) : Conn E' a b := by
  induction c with
  | refl a => exact .refl a
  | step e _ ih => exact .step (h _ _ e) ih

theorem chain_conn {ι : Type} {E : ι → ι → Prop} : ∀ (L : List ι) {x y : ι}, (∀ u w, adjL L u w → E u w) → L.head? = some x →
    L.getLast? = some y → Conn E x y
  | [], x, y, _, h, _ => by simp at h
  | [a], x, y, _, h1, h2 => by simp at h1 h2; subst h1; subst h2; exact .refl _
  | a :: b :: t, x, y, h, h1, h2 => by
    simp at h1; subst h1
    exact .step (h a b (Or.inl ⟨rfl, rfl⟩))
      (chain_conn (b :: t) (fun u w e => h u w (Or.inr e)) rfl (by simpa using h2))

section Exec
variable {ι β : Type} [DecidableEq β] (s : ι → List β)

theorem ov_merge_left {X Y A : List β} (hYA : ¬ Y <:+: A) : ov (merge X Y) A = ov Y A := by
  refine Nat.le_antisymm (ov_merge_left_le hYA) ?_
  by_cases h0 : ov Y A = 0
  · omega
  · have h1 : ov Y A < Y.length := ov_lt_left (by omega)
    have h2 : ov Y A < A.length := ov_lt_right (by omega)
    have hl : (A.take (ov Y A)).length = ov Y A := by rw [List.length_take]; omega
    have := le_ov (s := merge X Y) (t := A) (x := A.take (ov Y A)) (by omega)
      (by have := (suffix_merge X Y).length_le; omega) (by omega)
      ((take_ov_suffix Y A).trans (suffix_merge X Y)) (List.take_prefix _ _)
    omega

theorem ov_merge_right {X Y A : List β} (hXA : ¬ X <:+: A) : ov A (merge X Y) = ov A X := by
  refine Nat.le_antisymm (ov_merge_right_le hXA) ?_
  by_cases h0 : ov A X = 0
  · omega
  · have h1 : ov A X < A.length := ov_lt_left (by omega)
    have h2 : ov A X < X.length := ov_lt_right (by omega)
    have hl : (X.take (ov A X)).length = ov A X := by rw [List.length_take]; omega
    have := le_ov (s := A) (t := merge X Y) (x := X.take (ov A X)) (by omega) (by omega)
      (by have := (prefix_merge X Y).length_le; omega)
      (take_ov_suffix A X) ((List.take_prefix _ _).trans (prefix_merge X Y))
    omega

/-- Relation between two entries (path, merged string). -/
def Rl (e f : List ι × List β) : Prop :=
  (¬ e.2 <:+: f.2 ∧ ¬ f.2 <:+: e.2) ∧ (ov e.2 f.2 : Int) = lk (ofStrings s).ov e.1 f.1 ∧ (ov f.2 e.2 : Int) = lk (ofStrings s).ov f.1 e.1

theorem Rl.symm {e f : List ι × List β} (h : Rl s e f) : Rl s f e := ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩

structure SI (ents : List (List ι × List β)) : Prop where
  rel : ents.Pairwise (Rl s)
  ne : ∀ e ∈ ents, e.1 ≠ []
  len : ∀ e ∈ ents, (e.2.length : Int) = plen (ofStrings s) e.1

theorem rel_of_ne {ents : List (List ι × List β)} (h : ents.Pairwise (Rl s)) {e f : List ι × List β} (he : e ∈ ents)
    (hf : f ∈ ents) (hne : e ≠ f) : Rl s e f := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem he
  have hp : (A ++ e :: B).Perm (e :: (A ++ B)) := List.perm_middle
  have h' := (hp.pairwise_iff (R := Rl s) (fun h => Rl.symm s h)).mp h
  rw [List.pairwise_cons] at h'
  refine h'.1 f ?_
  simp only [List.mem_append, List.mem_cons] at hf ⊢
  rcases hf with hf | hf | hf
  · exact Or.inl hf
  · exact absurd hf.symm hne
  · exact Or.inr hf

theorem SI.join {ents rest : List (List ι × List β)} {X Y : List ι × List β} (h : SI s ents)
    (hp : ents.Perm (X :: Y :: rest)) (hmax : ∀ A ∈ rest, ov X.2 A.2 ≤ ov X.2 Y.2) :
    SI s ((X.1 ++ Y.1, merge X.2 Y.2) :: rest) := by
  have hr := (hp.pairwise_iff (R := Rl s) (fun h => Rl.symm s h)).mp h.rel
  rw [List.pairwise_cons, List.pairwise_cons] at hr
  obtain ⟨hX, hY, hrest⟩ := hr
  have hXY := hX Y (by simp)
  have hX0 : X.1 ≠ [] := h.ne X (by rw [hp.mem_iff]; simp)
  have hY0 : Y.1 ≠ [] := h.ne Y (by rw [hp.mem_iff]; simp)
  refine ⟨List.pairwise_cons.mpr ⟨fun A hA => ?_, hrest⟩, ?_, ?_⟩
  · have xA := hX A (by simp [hA])
    have yA := hY A hA
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact fun hz => xA.1.1 ((prefix_merge _ _).isInfix.trans hz)
    · exact not_infix_merge xA.1.2 yA.1.2 xA.1.1 (hmax A hA)
    · simp only [ov_merge_left yA.1.1, lk_app_l _ hY0]; exact yA.2.1
    · simp only [ov_merge_right xA.1.1, lk_app_r _ hX0]; exact xA.2.2
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp [hX0]
    · exact h.ne e (by rw [hp.mem_iff]; simp [he])
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · have l1 := h.len X (by rw [hp.mem_iff]; simp)
      have l2 := h.len Y (by rw [hp.mem_iff]; simp)
      have l3 := hXY.2.1
      have l4 := ov_le_right X.2 Y.2
      simp only [merge, List.length_append, List.length_drop, plen, tl_append, sumAdj_append] at *
      omega
    · exact h.len e (by rw [hp.mem_iff]; simp [he])

/-- Edges allowed in a blocking argument at overlap `o`. -/
def EE (path : List ι) (ents : List (List ι × List β)) (o : Int) (u w : ι) : Prop :=
  adjL path u w ∧ (Adj (ents.map Prod.fst) u w ∨ o ≤ (ofStrings s).ov u w)

theorem exec {cur : List (List β)} {g : List β} (hR : Reaches GreedyStep cur [g]) : ∀ ents : List (List ι × List β), SI s ents →
    ents.map Prod.snd = cur → ((ents.map Prod.fst).flatten).Nodup → ∃ path : List ι, path.Perm (ents.map Prod.fst).flatten ∧ (g.length : Int) = plen (ofStrings s) path ∧
      (∀ x y, Adj (ents.map Prod.fst) x y → adjL path x y) ∧
      ∀ x y, x ∈ path → y ∈ path → ¬ adjL path x y →
        (∃ z, EE s path ents ((ofStrings s).ov x y) x z) ∨ (∃ z, EE s path ents ((ofStrings s).ov x y) z y) ∨
        Conn (EE s path ents ((ofStrings s).ov x y)) y x := by
  generalize hL : [g] = L at hR
  induction hR with
  | refl a =>
    intro ents hI hc hn
    subst hL
    cases ents with
    | nil => simp at hc
    | cons e t =>
      cases t with
      | cons f t => simp at hc
      | nil =>
        simp at hc
        refine ⟨e.1, by simp, ?_, ?_, ?_⟩
        · rw [← hc]; exact hI.len e (by simp)
        · rintro x y ⟨nd, hnd, h⟩; simp at hnd; subst hnd; exact h
        · intro x y hx hy hA
          rcases exists_succ hx with hl | ⟨z, hz⟩
          · rcases exists_pred hy with hh | ⟨z, hz⟩
            · exact Or.inr (Or.inr (chain_conn e.1 (fun u w h => ⟨h, Or.inl ⟨e.1, by simp, h⟩⟩) hh hl))
            · exact Or.inr (Or.inl ⟨z, hz, Or.inl ⟨e.1, by simp, hz⟩⟩)
          · exact Or.inl ⟨z, hz, Or.inl ⟨e.1, by simp, hz⟩⟩
  | @step c0 c1 c2 hs _ ih =>
    intro ents hI hc hn
    cases hs with
    | mk i j hm =>
      obtain ⟨hi, hj, hij, hmax⟩ := hm
      have hlen : ents.length = c0.length := by rw [← hc]; simp
      have hi' : i < ents.length := by omega
      have hj' : j < ents.length := by omega
      have hget : ∀ k (hk : k < ents.length), c0.getD k [] = (ents[k]).2 := by
        intro k hk
        rw [getD_eq_getElem' _ _ (by omega)]
        subst hc; simp
      have hp := perm_e2 ents hi' hj' hij
      have hmax' : ∀ e ∈ ents, ∀ f ∈ ents, e ≠ f → ov e.2 f.2 ≤ ov (ents[i]).2 (ents[j]).2 := by
        intro e he f hf hne
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hf
        have hkl : k ≠ l := fun h => hne (by subst h; rfl)
        have := hmax k (by omega) l (by omega) hkl
        rwa [hget k hk, hget l hl, hget i hi', hget j hj'] at this
      have hndE : ∀ e ∈ ents, e.1 ≠ [] := hI.ne
      have hmaxR : ∀ A ∈ e2 ents i j, ov (ents[i]).2 A.2 ≤ ov (ents[i]).2 (ents[j]).2 := by
        intro A hA
        refine hmax' _ (List.getElem_mem hi') A (by rw [hp.mem_iff]; simp [hA]) ?_
        intro hEq
        -- otherwise the paths would not be disjoint
        have h1 := ((hp.map Prod.fst).flatten).nodup_iff.mp hn
        simp only [List.map_cons, List.flatten_cons, List.nodup_append] at h1
        obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil (hndE _ (List.getElem_mem hi'))
        refine h1.2.2 x (by rw [e]; simp) x ?_ rfl
        rw [List.mem_append]; right
        exact List.mem_flatten.mpr ⟨A.1, List.mem_map.mpr ⟨A, hA, rfl⟩, by rw [← hEq, e]; simp⟩
      have hI' := hI.join s hp hmaxR
      have hperm : (((ents[i].1 ++ ents[j].1, merge ents[i].2 ents[j].2) :: e2 ents i j).map Prod.fst).flatten.Perm (ents.map Prod.fst).flatten := by
        have := ((hp.map Prod.fst).flatten).symm
        simpa using this
      obtain ⟨path, q1, q2, q3, q4⟩ := ih hL _ hI' (by
        simp only [List.map_cons, map_e2, hc, hget i hi', hget j hj']; rfl) (hperm.nodup_iff.mpr hn)
      obtain ⟨Xp, a, hXa⟩ := exists_concat (hndE _ (List.getElem_mem hi'))
      obtain ⟨b, Yq, hYb⟩ := List.exists_cons_of_ne_nil (hndE _ (List.getElem_mem hj'))
      have la : (ents[i].1).getLast? = some a := by rw [hXa]; exact List.getLast?_concat
      have hb : (ents[j].1).head? = some b := by rw [hYb]; rfl
      have hab : adjL path a b := by
        refine q3 a b ⟨ents[i].1 ++ ents[j].1, by simp, ?_⟩
        rw [adjL_append]; exact Or.inr (Or.inr ⟨la, hb⟩)
      have hmono : ∀ x y, Adj (ents.map Prod.fst) x y → Adj (((ents[i].1 ++ ents[j].1, merge ents[i].2 ents[j].2) :: e2 ents i j).map Prod.fst) x y := by
        rintro x y ⟨nd, hnd, h⟩
        rw [((hp.map Prod.fst)).mem_iff] at hnd
        simp only [List.map_cons, List.mem_cons] at hnd
        rcases hnd with rfl | rfl | hnd
        · exact ⟨ents[i].1 ++ ents[j].1, by simp, (adjL_append _ _ _ _).mpr (Or.inl h)⟩
        · exact ⟨ents[i].1 ++ ents[j].1, by simp, (adjL_append _ _ _ _).mpr (Or.inr (Or.inl h))⟩
        · exact ⟨nd, by simp only [List.map_cons, List.mem_cons]; exact Or.inr hnd, h⟩
      have hback : ∀ x y, Adj (((ents[i].1 ++ ents[j].1, merge ents[i].2 ents[j].2) :: e2 ents i j).map Prod.fst) x y → Adj (ents.map Prod.fst) x y ∨ (x = a ∧ y = b) := by
        rintro x y ⟨nd, hnd, h⟩
        simp only [List.map_cons, List.mem_cons] at hnd
        have inE : ∀ nd, (nd = ents[i].1 ∨ nd = ents[j].1 ∨ nd ∈ (e2 ents i j).map Prod.fst) → nd ∈ ents.map Prod.fst := by
          intro nd h
          rw [((hp.map Prod.fst)).mem_iff]
          simpa using h
        rcases hnd with rfl | hnd
        · rw [adjL_append] at h
          rcases h with h | h | ⟨h1, h2⟩
          · exact Or.inl ⟨_, inE _ (Or.inl rfl), h⟩
          · exact Or.inl ⟨_, inE _ (Or.inr (Or.inl rfl)), h⟩
          · rw [la] at h1; rw [hb] at h2; simp at h1 h2; exact Or.inr ⟨h1.symm, h2.symm⟩
        · exact Or.inl ⟨nd, inE _ (Or.inr (Or.inr hnd)), h⟩
      refine ⟨path, q1.trans hperm, q2, fun x y h => q3 x y (hmono x y h), ?_⟩
      intro x y hx hy hA
      by_cases ho : (ofStrings s).ov x y ≤ (ofStrings s).ov a b
      · have conv : ∀ u w, EE s path ((ents[i].1 ++ ents[j].1, merge ents[i].2 ents[j].2) :: e2 ents i j) ((ofStrings s).ov x y) u w → EE s path ents ((ofStrings s).ov x y) u w := by
          rintro u w ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          rcases h2 with h2 | h2
          · rcases hback u w h2 with h3 | ⟨rfl, rfl⟩
            · exact Or.inl h3
            · exact Or.inr ho
          · exact Or.inr h2
        rcases q4 x y hx hy hA with ⟨z, h⟩ | ⟨z, h⟩ | h
        · exact Or.inl ⟨z, conv _ _ h⟩
        · exact Or.inr (Or.inl ⟨z, conv _ _ h⟩)
        · exact Or.inr (Or.inr (h.mono conv))
      · have hxf := (q1.trans hperm).mem_iff.mp hx
        have hyf := (q1.trans hperm).mem_iff.mp hy
        obtain ⟨P, hP, hxP⟩ := List.mem_flatten.mp hxf
        obtain ⟨Q, hQ, hyQ⟩ := List.mem_flatten.mp hyf
        have ok : ∀ u w, Adj (ents.map Prod.fst) u w → EE s path ents ((ofStrings s).ov x y) u w :=
          fun u w h => ⟨q3 u w (hmono u w h), Or.inl h⟩
        rcases exists_succ hxP with hl | ⟨z, hz⟩
        · rcases exists_pred hyQ with hh | ⟨z, hz⟩
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hP
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hQ
            by_cases hef : e = f
            · subst hef
              exact Or.inr (Or.inr (chain_conn e.1 (fun u w h => ok u w ⟨e.1, hP, h⟩) hh hl))
            · exfalso
              have r := rel_of_ne s hI.rel he hf hef
              have m := hmax' e he f hf hef
              have r2 : Rl s ents[i] ents[j] := by
                have hr := (hp.pairwise_iff (R := Rl s) (fun h => Rl.symm s h)).mp hI.rel
                rw [List.pairwise_cons] at hr
                exact hr.1 _ (by simp)
              have e1 := r.2.1
              have e3 := r2.2.1
              rw [lk_eq hl hh] at e1
              rw [lk_eq la hb] at e3
              omega
          · exact Or.inr (Or.inl ⟨z, ok z y ⟨Q, hQ, hz⟩⟩)
        · exact Or.inl ⟨z, ok x z ⟨P, hP, hz⟩⟩

end Exec
end SCS.FH
