import Superstring.FiveHalves.Exec
/-! # The MGREEDY cover of an order exists -/
namespace SCS.FH
variable {ι : Type}

theorem cAdj_succ {c : List ι} {x : ι} (hx : x ∈ c) : ∃ y, cAdj c x y := by
  rcases exists_succ hx with h | ⟨y, h⟩
  · cases c with
    | nil => simp at hx
    | cons b t => exact ⟨b, Or.inr ⟨h, rfl⟩⟩
  · exact ⟨y, Or.inl h⟩

theorem cAdj_pred {c : List ι} {x : ι} (hx : x ∈ c) : ∃ y, cAdj c y x := by
  rcases exists_pred hx with h | ⟨y, h⟩
  · obtain ⟨c', a, e⟩ := exists_concat (l := c) (by rintro rfl; simp at hx)
    exact ⟨a, Or.inr ⟨by rw [e]; exact List.getLast?_concat, h⟩⟩
  · exact ⟨y, Or.inl h⟩

theorem bound2 (xs : List ι) (hall : ∀ x, x ∈ xs) (f : ι → ι → Nat) : ∃ N, ∀ x y, f x y < N := by
  have h1 : ∀ (f : ι → Nat) (L : List ι), ∃ N, ∀ x ∈ L, f x < N := by
    intro f L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons a L ih =>
      obtain ⟨N, h⟩ := ih
      refine ⟨N + f a + 1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · have := h x hx; omega
  have h3 : ∀ L : List ι, ∃ N, ∀ x ∈ L, ∀ y, f x y < N := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons a L ih =>
      obtain ⟨N, h⟩ := ih
      obtain ⟨N', h'⟩ := h1 (f a) xs
      refine ⟨N + N', ?_⟩
      intro x hx y
      rcases List.mem_cons.mp hx with rfl | hx
      · have := h' y (hall y); omega
      · have := h x hx y; omega
  obtain ⟨N, h⟩ := h3 xs
  exact ⟨N, fun x y => h x (hall x) y⟩

/-- Edges of a state: inside open paths `ps`, or around closed cycles `cs`. -/
def MA (ps cs : List (List ι)) (x y : ι) : Prop := Adj ps x y ∨ ∃ c ∈ cs, cAdj c x y

structure SS (xs : List ι) (rank : ι → ι → Nat) (k : Nat) (ps cs : List (List ι)) : Prop where
  perm : (ps.flatten ++ cs.flatten).Perm xs
  nep : ∀ p ∈ ps, p ≠ []
  nec : ∀ c ∈ cs, c ≠ []
  low : ∀ x y, MA ps cs x y → rank x y < k
  blk : ∀ x y, rank x y < k → MA ps cs x y ∨ (∃ z, MA ps cs x z ∧ rank x z < rank x y) ∨ (∃ z, MA ps cs z y ∧ rank z y < rank x y)

theorem scan (xs : List ι) (hall : ∀ x, x ∈ xs) (rank : ι → ι → Nat) (inj : ∀ x y z w, rank x y = rank z w → x = z ∧ y = w) :
    ∀ k, ∃ ps cs, SS xs rank k ps cs
  | 0 => by
    refine ⟨xs.map fun x => [x], [], ?_, ?_, by simp, ?_, by intro x y h; omega⟩
    · have : ∀ L : List ι, (L.map fun x => [x]).flatten = L := by
        intro L; induction L with
        | nil => rfl
        | cons a L ih => simp [ih]
      rw [this]; simp
    · intro p hp; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp; simp
    · rintro x y (⟨nd, hnd, h⟩ | ⟨c, hc, -⟩)
      · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hnd; exact h.elim
      · simp at hc
  | k + 1 => by
    obtain ⟨ps, cs, I⟩ := scan xs hall rank inj k
    by_cases hk : ∃ x y, rank x y = k
    · obtain ⟨x, y, hxy⟩ := hk
      by_cases hopen : (∃ p ∈ ps, p.getLast? = some x) ∧ (∃ q ∈ ps, q.head? = some y)
      · obtain ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqy⟩⟩ := hopen
        -- enough: a new state whose edges are the old ones and `(x, y)`
        have fin : ∀ ps' cs' : List (List ι), (ps'.flatten ++ cs'.flatten).Perm (ps.flatten ++ cs.flatten) → (∀ p ∈ ps', p ≠ []) →
            (∀ c ∈ cs', c ≠ []) → (∀ u w, MA ps' cs' u w ↔ MA ps cs u w ∨ (u = x ∧ w = y)) → SS xs rank (k + 1) ps' cs' := by
          intro ps' cs' h1 h2 h3 h4
          refine ⟨h1.trans I.perm, h2, h3, ?_, ?_⟩
          · intro u w h
            rcases (h4 u w).mp h with h | ⟨rfl, rfl⟩
            · have := I.low u w h; omega
            · omega
          · intro u w h
            by_cases hlt : rank u w < k
            · rcases I.blk u w hlt with h | ⟨z, h, l⟩ | ⟨z, h, l⟩
              · exact Or.inl ((h4 u w).mpr (Or.inl h))
              · exact Or.inr (Or.inl ⟨z, (h4 u z).mpr (Or.inl h), l⟩)
              · exact Or.inr (Or.inr ⟨z, (h4 z w).mpr (Or.inl h), l⟩)
            · obtain ⟨rfl, rfl⟩ := inj u w x y (by omega)
              exact Or.inl ((h4 u w).mpr (Or.inr ⟨rfl, rfl⟩))
        obtain ⟨A, B, hps⟩ := List.append_of_mem hp
        by_cases hpq : p = q
        · subst hpq
          refine ⟨A ++ B, p :: cs, fin _ _ ?_ ?_ ?_ ?_⟩
          · subst hps
            simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
            refine List.Perm.append_left _ ?_
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.Perm.append_right _ List.perm_append_comm
          · intro r hr; refine I.nep r ?_
            rw [hps]; simp only [List.mem_append, List.mem_cons] at hr ⊢; rcases hr with h | h <;> simp [h]
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact I.nep _ hp
            · exact I.nec c hc
          · intro u w
            subst hps
            constructor
            · rintro (⟨nd, hnd, h⟩ | ⟨c, hc, h⟩)
              · refine Or.inl (Or.inl ⟨nd, ?_, h⟩)
                simp only [List.mem_append, List.mem_cons] at hnd ⊢; rcases hnd with h | h <;> simp [h]
              · rcases List.mem_cons.mp hc with rfl | hc
                · rcases h with h | ⟨h1, h2⟩
                  · exact Or.inl (Or.inl ⟨c, by simp, h⟩)
                  · rw [hpx] at h1; rw [hqy] at h2; simp at h1 h2; exact Or.inr ⟨h1.symm, h2.symm⟩
                · exact Or.inl (Or.inr ⟨c, hc, h⟩)
            · rintro ((⟨nd, hnd, h⟩ | ⟨c, hc, h⟩) | ⟨rfl, rfl⟩)
              · simp only [List.mem_append, List.mem_cons] at hnd
                rcases hnd with hnd | rfl | hnd
                · exact Or.inl ⟨nd, by simp [hnd], h⟩
                · exact Or.inr ⟨nd, by simp, Or.inl h⟩
                · exact Or.inl ⟨nd, by simp [hnd], h⟩
              · exact Or.inr ⟨c, by simp [hc], h⟩
              · exact Or.inr ⟨p, by simp, Or.inr ⟨hpx, hqy⟩⟩
        · have hq' : q ∈ A ++ B := by
            rw [hps] at hq
            simp only [List.mem_append, List.mem_cons] at hq ⊢
            rcases hq with h | h | h
            · exact Or.inl h
            · exact absurd h.symm hpq
            · exact Or.inr h
          obtain ⟨C, D, hAB⟩ := List.append_of_mem hq'
          have hperm : ps.Perm (p :: q :: (C ++ D)) := by
            rw [hps]
            refine List.perm_middle.trans (List.Perm.cons _ ?_)
            rw [hAB]; exact List.perm_middle
          refine ⟨(p ++ q) :: (C ++ D), cs, fin _ _ ?_ ?_ I.nec ?_⟩
          · refine List.Perm.append_right _ ?_
            have := hperm.flatten.symm
            simpa using this
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · simp [I.nep _ hp]
            · exact I.nep r (by rw [hperm.mem_iff]; simp only [List.mem_cons]; exact Or.inr (Or.inr hr))
          · have hadj : ∀ u w, Adj ((p ++ q) :: (C ++ D)) u w ↔ Adj ps u w ∨ (u = x ∧ w = y) := by
              intro u w
              constructor
              · rintro ⟨nd, hnd, h⟩
                rcases List.mem_cons.mp hnd with rfl | hnd
                · rw [adjL_append] at h
                  rcases h with h | h | ⟨h1, h2⟩
                  · exact Or.inl ⟨p, hp, h⟩
                  · exact Or.inl ⟨q, hq, h⟩
                  · rw [hpx] at h1; rw [hqy] at h2; simp at h1 h2; exact Or.inr ⟨h1.symm, h2.symm⟩
                · exact Or.inl ⟨nd, by rw [hperm.mem_iff]; simp only [List.mem_cons]; exact Or.inr (Or.inr hnd), h⟩
              · rintro (⟨nd, hnd, h⟩ | ⟨rfl, rfl⟩)
                · rw [hperm.mem_iff] at hnd
                  simp only [List.mem_cons] at hnd
                  rcases hnd with rfl | rfl | hnd
                  · exact ⟨nd ++ q, by simp, (adjL_append _ _ _ _).mpr (Or.inl h)⟩
                  · exact ⟨p ++ nd, by simp, (adjL_append _ _ _ _).mpr (Or.inr (Or.inl h))⟩
                  · exact ⟨nd, by simp only [List.mem_cons]; exact Or.inr hnd, h⟩
                · exact ⟨p ++ q, by simp, (adjL_append _ _ _ _).mpr (Or.inr (Or.inr ⟨hpx, hqy⟩))⟩
            intro u w
            simp only [MA, hadj]; grind
      · -- the pair is blocked
        refine ⟨ps, cs, I.perm, I.nep, I.nec, fun u w h => by have := I.low u w h; omega, ?_⟩
        intro u w h
        by_cases hlt : rank u w < k
        · exact I.blk u w hlt
        obtain ⟨rfl, rfl⟩ := inj u w x y (by omega)
        have hloc : ∀ v : ι, (∃ p ∈ ps, v ∈ p) ∨ ∃ c ∈ cs, v ∈ c := by
          intro v
          have := I.perm.mem_iff.mpr (hall v)
          rw [List.mem_append, List.mem_flatten, List.mem_flatten] at this
          exact this
        right
        by_cases hx : ∃ p ∈ ps, p.getLast? = some u
        · right
          have hy : ¬ ∃ q ∈ ps, q.head? = some w := fun h => hopen ⟨hx, h⟩
          have : ∃ z, MA ps cs z w := by
            rcases hloc w with ⟨q, hq, hwq⟩ | ⟨c, hc, hwc⟩
            · rcases exists_pred hwq with h | ⟨z, h⟩
              · exact absurd ⟨q, hq, h⟩ hy
              · exact ⟨z, Or.inl ⟨q, hq, h⟩⟩
            · obtain ⟨z, h⟩ := cAdj_pred hwc; exact ⟨z, Or.inr ⟨c, hc, h⟩⟩
          obtain ⟨z, hz⟩ := this
          exact ⟨z, hz, by have := I.low z w hz; omega⟩
        · left
          have : ∃ z, MA ps cs u z := by
            rcases hloc u with ⟨q, hq, hwq⟩ | ⟨c, hc, hwc⟩
            · rcases exists_succ hwq with h | ⟨z, h⟩
              · exact absurd ⟨q, hq, h⟩ hx
              · exact ⟨z, Or.inl ⟨q, hq, h⟩⟩
            · obtain ⟨z, h⟩ := cAdj_succ hwc; exact ⟨z, Or.inr ⟨c, hc, h⟩⟩
          obtain ⟨z, hz⟩ := this
          exact ⟨z, hz, by have := I.low u z hz; omega⟩
    · refine ⟨ps, cs, I.perm, I.nep, I.nec, fun u w h => by have := I.low u w h; omega, ?_⟩
      intro u w h
      by_cases hlt : rank u w < k
      · exact I.blk u w hlt
      · exact absurd ⟨u, w, by omega⟩ hk

theorem exists_cover (xs : List ι) (hn : xs.Nodup) (hall : ∀ x, x ∈ xs) (rank : ι → ι → Nat)
    (inj : ∀ x y z w, rank x y = rank z w → x = z ∧ y = w) : ∃ cs : List (List ι), (∀ c ∈ cs, c ≠ []) ∧ cs.flatten.Perm xs ∧
    ∀ x y, ¬ (∃ c ∈ cs, cAdj c x y) → (∃ z, (∃ c ∈ cs, cAdj c x z) ∧ rank x z < rank x y) ∨
      (∃ z, (∃ c ∈ cs, cAdj c z y) ∧ rank z y < rank x y) := by
  obtain ⟨N, hN⟩ := bound2 xs hall rank
  obtain ⟨ps, cs, I⟩ := scan xs hall rank inj N
  have hnd := I.perm.nodup_iff.mpr hn
  have hps : ps = [] := by
    cases hps : ps with
    | nil => rfl
    | cons p ps' =>
      exfalso
      have hp : p ∈ ps := by rw [hps]; simp
      have hp0 := I.nep p hp
      obtain ⟨p', x, e⟩ := exists_concat hp0
      obtain ⟨y, l, e'⟩ := List.exists_cons_of_ne_nil hp0
      have lx : p.getLast? = some x := by rw [e]; exact List.getLast?_concat
      have hy : p.head? = some y := by rw [e']; rfl
      have hxp : x ∈ p := List.mem_of_getLast? lx
      have hyp : y ∈ p := List.mem_of_head? hy
      rw [List.nodup_append] at hnd
      have pn : p.Nodup := by
        have := hnd.1
        rw [List.nodup_iff_pairwise_ne, List.pairwise_flatten] at this
        rw [List.nodup_iff_pairwise_ne]; exact this.1 p hp
      have no1 : ∀ z, ¬ MA ps cs x z := by
        rintro z (⟨nd, hd, h⟩ | ⟨c, hc, h⟩)
        · have : nd = p := Run.cyc_unique hnd.1 hd hp (adjL_mem h).1 hxp
          subst this; exact getLast_no_succ pn lx h
        · exact hnd.2.2 x (List.mem_flatten.mpr ⟨p, hp, hxp⟩) x (List.mem_flatten.mpr ⟨c, hc, (cAdj_mem h).1⟩) rfl
      have no2 : ∀ z, ¬ MA ps cs z y := by
        rintro z (⟨nd, hd, h⟩ | ⟨c, hc, h⟩)
        · have : nd = p := Run.cyc_unique hnd.1 hd hp (adjL_mem h).2 hyp
          subst this; exact head_no_pred pn hy h
        · exact hnd.2.2 y (List.mem_flatten.mpr ⟨p, hp, hyp⟩) y (List.mem_flatten.mpr ⟨c, hc, (cAdj_mem h).2⟩) rfl
      rcases I.blk x y (hN x y) with h | ⟨z, h, -⟩ | ⟨z, h, -⟩
      · exact no1 y h
      · exact no1 z h
      · exact no2 z h
  subst hps
  have hMA : ∀ x y, MA [] cs x y ↔ ∃ c ∈ cs, cAdj c x y := by
    intro x y; simp [MA, Adj]
  refine ⟨cs, I.nec, by simpa using I.perm, ?_⟩
  intro x y h
  rcases I.blk x y (hN x y) with h' | ⟨z, h', l⟩ | ⟨z, h', l⟩
  · exact absurd ((hMA x y).mp h') h
  · exact Or.inl ⟨z, (hMA _ _).mp h', l⟩
  · exact Or.inr ⟨z, (hMA _ _).mp h', l⟩

end SCS.FH
