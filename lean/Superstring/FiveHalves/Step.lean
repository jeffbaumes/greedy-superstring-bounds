import Superstring.FiveHalves.Main
/-! # One linking edge -/
namespace SCS.FH
variable {α : Type}
namespace Run
variable {S : Run α}

/-- `2 w_c` + (overlaps of the cut edges of `c`); the largest cut overlap is subtracted separately. -/
noncomputable def base (S : Run α) (c : List α) : Int :=
  2 * tl S.O.len c - csum S.O.ov c - csum (theta S.O S.R) c

namespace Inv
variable {ds : List (α × α)} {π ent un : List (List α)}

theorem not_un (I : S.Inv ds π ent un) {x : α} (hx : x ∈ π.flatten) : ∀ c ∈ un, x ∉ c := by
  intro c hc hxc
  have h1 : (ent ++ un).flatten.Nodup := (I.part.flatten).nodup_iff.mp S.nodup
  rw [List.flatten_append, List.nodup_append] at h1
  exact h1.2.2 x (I.flat.mem_iff.mp hx) x (List.mem_flatten.mpr ⟨c, hc, hxc⟩) rfl

theorem not_R_of_G {x y : α} (h : S.G x y) : ¬ S.R x y := fun hR => hR.2 h

theorem move (I : S.Inv ds π ent un) {a b : α} (hE : S.E2 a b) (ha : a ∈ π.flatten) (hb : b ∈ π.flatten)
    {π' : List (List α)} (m : Move S.O S.R a b π π') : S.Inv (ds ++ [(a, b)]) π' ent un where
  part := I.part
  flat := m.perm.trans I.flat
  ne := m.ne
  unB := I.unB
  unT := by
    intro c hc e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact I.unT c hc e he
    · exact ⟨I.not_un ha c hc, I.not_un hb c hc⟩
  dsE := by
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact I.dsE e he
    · exact hE
  edge := by
    intro x y h
    rcases m.sub x y h with h | ⟨rfl, rfl⟩
    · rcases I.edge x y h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr h
    · exact Or.inl (by simp)
  have_ds := by
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact m.keep _ _ (I.have_ds e he) (not_R_of_G (I.dsE e he).1)
    · exact m.new
  have_GM := by
    intro x y hG hM hx
    exact m.keep _ _ (I.have_GM x y hG hM (m.perm.mem_iff.mp hx)) (not_R_of_G hG)

theorem entry (I : S.Inv ds π ent un) {a b s t : α} (hE : S.E2 a b) {c T : List α} {u1 u2 : List (List α)}
    (hun : un = u1 ++ c :: u2) (hT : T.Perm c) (hrot : ∀ x y, cAdj c x y ↔ cAdj T x y)
    (hl : T.getLast? = some t) (hh : T.head? = some s) (hR : S.R t s)
    (hab : ∀ d ∈ u1 ++ u2, a ∉ d ∧ b ∉ d)
    {π' : List (List α)} (m : Entry S.O S.R a b T π π') : S.Inv (ds ++ [(a, b)]) π' (c :: ent) (u1 ++ u2) where
  part := by
    refine I.part.trans ?_
    rw [hun]
    refine (List.Perm.append_left ent (List.perm_middle)).trans ?_
    exact List.perm_middle
  flat := by
    refine m.perm.trans ?_
    rw [List.flatten_cons]
    exact List.Perm.append hT I.flat
  ne := m.ne
  unB := by
    intro d hd
    refine I.unB d ?_
    rw [hun]; simp only [List.mem_append, List.mem_cons] at hd ⊢
    rcases hd with h | h <;> simp [h]
  unT := by
    intro d hd e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · refine I.unT d ?_ e he
      rw [hun]; simp only [List.mem_append, List.mem_cons] at hd ⊢
      rcases hd with h | h <;> simp [h]
    · exact hab d hd
  dsE := by
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact I.dsE e he
    · exact hE
  edge := by
    intro x y h
    rcases m.sub x y h with h | h | ⟨rfl, rfl⟩
    · rcases I.edge x y h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr h
    · exact Or.inr ⟨c, I.un_cyc (by rw [hun]; simp), (hrot x y).mpr (Or.inl h)⟩
    · exact Or.inl (by simp)
  have_ds := by
    intro e he
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact m.keep _ _ (I.have_ds e he)
    · exact m.new
  have_GM := by
    intro x y hG hM hx
    rw [m.perm.mem_iff, List.mem_append] at hx
    rcases hx with hx | hx
    · have hxc : x ∈ c := hT.mem_iff.mp hx
      have := S.M_in (I.un_cyc (by rw [hun]; simp)) hM hxc
      rcases (hrot x y).mp this with h | ⟨h1, h2⟩
      · exact m.inside x y h
      · rw [hl] at h1; rw [hh] at h2
        simp at h1 h2; subst h1; subst h2
        exact absurd hG hR.2
    · exact m.keep _ _ (I.have_GM x y hG hM hx)

/-- (5) One of the two ends of the next linking edge is an end of a node. -/
theorem outer [DecidableEq α] (I : S.Inv ds π ent un) {a b : α} (hE : S.E2 a b) (hu : Upto S ds (S.rank a b))
    (hnew : (a, b) ∉ ds) : (a ∈ π.flatten ∧ ∀ z, ¬ Adj π a z) ∨ (b ∈ π.flatten ∧ ∀ z, ¬ Adj π z b) := by
  rcases S.mgreedy a b hE.2 with ⟨z, hM, hr⟩ | ⟨z, hM, hr⟩
  · have hR : S.R a z := ⟨hM, fun hG => hE.2 (S.G_right hG hE.1 ▸ hM)⟩
    refine Or.inl ⟨I.cut_entered hu hR hr, fun w hw => ?_⟩
    rcases I.edge a w hw with h | h
    · have : w = b := S.G_right (I.dsE _ h).1 hE.1
      subst this; exact hnew h
    · have : w = z := S.M_right h hM
      subst this; exact I.cut_not_adj hu hR hr hw
  · have hR : S.R z b := ⟨hM, fun hG => hE.2 (S.G_left hG hE.1 ▸ hM)⟩
    refine Or.inr ⟨(I.cyc_mem hM).mp (I.cut_entered hu hR hr), fun w hw => ?_⟩
    rcases I.edge w b hw with h | h
    · have : w = a := S.G_left (I.dsE _ h).1 hE.1
      subst this; exact hnew h
    · have : w = z := S.M_left h hM
      subst this; exact I.cut_not_adj hu hR hr hw

theorem chain_idx [DecidableEq α] : ∀ (L : List α) {x y : α}, (∀ u w, adjL L u w → S.G u w) → L.head? = some x →
    L.getLast? = some y → S.g.idxOf x ≤ S.g.idxOf y
  | [], x, y, _, h, _ => by simp at h
  | [a], x, y, _, h1, h2 => by simp at h1 h2; subst h1; subst h2; exact Nat.le_refl _
  | a :: b :: t, x, y, h, h1, h2 => by
    simp at h1; subst h1
    have i1 := chain_idx (b :: t) (x := b) (y := y) (fun u w e => h u w (Or.inr e)) rfl (by simpa using h2)
    have i2 := idx_adj S.gnodup (h a b (Or.inl ⟨rfl, rfl⟩))
    omega

theorem split_of_adj {L : List α} {x y : α} (h : adjL L x y) : ∃ U V, L = U ++ V ∧ U.getLast? = some x ∧ V.head? = some y := by
  obtain ⟨p, q, e⟩ := adjL_split h
  exact ⟨p ++ [x], y :: q, by rw [e]; simp, List.getLast?_concat, rfl⟩

/-- A stretch of a node from `b` to `a`, with `G a b`, contains a cut edge. -/
theorem exists_cut [DecidableEq α] {a b : α} (hG : S.G a b) (L : List α) (hh : L.head? = some b) (hl : L.getLast? = some a)
    (hL : ∀ u w, adjL L u w → ¬ S.R u w → S.G u w) : ∃ U V p q, L = U ++ V ∧ U.getLast? = some p ∧ V.head? = some q ∧
      S.R p q ∧ adjL L p q := by
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ u w, adjL L u w → S.G u w := by
    intro u w h
    refine hL u w h fun hR => hno ?_
    obtain ⟨U, V, e, h1, h2⟩ := split_of_adj h
    exact ⟨U, V, u, w, e, h1, h2, hR, h⟩
  have i1 := chain_idx L hall hh hl
  have i2 := idx_adj S.gnodup hG
  omega

theorem last_app {U V : List α} {a : α} (hV : V ≠ []) (h : (U ++ V).getLast? = some a) : V.getLast? = some a := by
  rw [List.getLast?_append] at h
  cases h2 : V.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h2) hV
  | some w => rw [h2] at h; simpa using h
theorem head_app {U V : List α} {a : α} (hU : U ≠ []) (h : (U ++ V).head? = some a) : U.head? = some a := by
  cases U with
  | nil => exact absurd rfl hU
  | cons u U => simpa using h

theorem other {A B : List (List α)} {X Y : List α} (h : Y ∈ A ++ X :: B) (hne : Y ≠ X) : Y ∈ A ++ B := by
  simp only [List.mem_append, List.mem_cons] at h ⊢
  rcases h with h | h | h
  · exact Or.inl h
  · exact absurd h hne
  · exact Or.inr h

/-- Result of processing one linking edge. -/
def Next (S : Run α) (ds : List (α × α)) (a b : α) (π ent un : List (List α)) : Prop :=
  (∃ π', S.Inv (ds ++ [(a, b)]) π' ent un ∧ Phi S.O S.R π' ≤ Phi S.O S.R π) ∨
  (∃ π' c u1 u2, un = u1 ++ c :: u2 ∧ S.Inv (ds ++ [(a, b)]) π' (c :: ent) (u1 ++ u2) ∧
    Phi S.O S.R π' ≤ Phi S.O S.R π + base S c - S.O.ov a b ∧ (∀ x y, S.R x y → x ∈ c → S.O.ov x y ≤ S.O.ov a b))

theorem step [DecidableEq α] (I : S.Inv ds π ent un) {a b : α} (hE : S.E2 a b) (hu : Upto S ds (S.rank a b))
    (hnew : (a, b) ∉ ds) : Next S ds a b π ent un := by
  have hR : ¬ S.R a b := not_R_of_G hE.1
  have hav : Avail S.O π (S.O.ov a b) := I.avail hu
  have small : ∀ x y, S.R x y → Adj π x y → S.O.ov x y ≤ S.O.ov a b := by
    intro x y h1 h2
    refine S.anti _ _ _ _ (Nat.not_lt.mp fun hlt => I.cut_not_adj hu h1 hlt h2)
  have smallUn : ∀ c ∈ un, ∀ x y, S.R x y → x ∈ c → S.O.ov x y ≤ S.O.ov a b := by
    intro c hc x y h1 hx
    refine S.anti _ _ _ _ (Nat.not_lt.mp fun hlt => I.not_un (I.cut_entered hu h1 hlt) c hc hx)
  have linkG : ∀ nd ∈ π, ∀ u w, adjL nd u w → ¬ S.R u w → S.G u w := by
    intro nd hnd u w h1 h2; exact I.adj_G ⟨nd, hnd, h1⟩ h2
  -- a predecessor of `b` inside a node is joined to it by a cut edge, and similarly for `a`
  have predR : ∀ u, Adj π u b → S.R u b := by
    intro u h
    rcases I.edge u b h with h' | h'
    · have : u = a := S.G_left (I.dsE _ h').1 hE.1
      subst this; exact absurd h' hnew
    · exact ⟨h', fun hG => hE.2 (S.G_left hG hE.1 ▸ h')⟩
  have succR : ∀ w, Adj π a w → S.R a w := by
    intro w h
    rcases I.edge a w h with h' | h'
    · have : w = b := S.G_right (I.dsE _ h').1 hE.1
      subst this; exact absurd h' hnew
    · exact ⟨h', fun hG => hE.2 (S.G_right hG hE.1 ▸ h')⟩
  by_cases hA : a ∈ π.flatten ∧ ∀ z, ¬ Adj π a z
  · obtain ⟨haf, hno⟩ := hA
    obtain ⟨X, hX, haX⟩ := List.mem_flatten.mp haf
    have hXa : X.getLast? = some a := by
      rcases exists_succ haX with h | ⟨y, h⟩
      · exact h
      · exact absurd ⟨X, hX, h⟩ (hno y)
    by_cases hbf : b ∈ π.flatten
    · obtain ⟨Y, hY, hbY⟩ := List.mem_flatten.mp hbf
      left
      have fin : (∃ π', Move S.O S.R a b π π') → ∃ π', S.Inv (ds ++ [(a, b)]) π' ent un ∧ Phi S.O S.R π' ≤ Phi S.O S.R π := by
        rintro ⟨π', m⟩; exact ⟨π', I.move hE haf hbf m, m.phi⟩
      apply fin
      obtain ⟨A, B, hπ⟩ := List.append_of_mem hY
      rcases exists_pred hbY with hYb | ⟨u, hub⟩
      · by_cases hXY : X = Y
        · subst hXY
          obtain ⟨U, V, p, q, e, h1, h2, h3, h4⟩ := exists_cut hE.1 X hYb hXa (linkG X hX)
          have hU0 := ne_of_last h1
          have hV0 := ne_of_head h2
          have ho := small p q h3 ⟨X, hX, h4⟩
          subst e; subst hπ
          exact move_close I.ne (head_app hU0 hYb) h1 h2 (last_app hV0 hXa) h3 hR ho hav
        · obtain ⟨A', B', hπ'⟩ := List.append_of_mem hX
          have hY' : Y ∈ A' ++ B' := by
            rw [hπ'] at hY; exact other hY (fun h => hXY h.symm)
          subst hπ'
          exact move_join I.ne hY' hXa hYb hR hav
      · have hRu := predR u ⟨Y, hY, hub⟩
        have ho := small u b hRu ⟨Y, hY, hub⟩
        obtain ⟨U, V, e, h1, h2⟩ := split_of_adj hub
        by_cases hXY : X = Y
        · subst hXY
          have hV0 := ne_of_head h2
          have hVa : V.getLast? = some a := by rw [e] at hXa; exact last_app hV0 hXa
          have hsubV : ∀ x y, adjL V x y → adjL X x y := by
            intro x y h; rw [e, adjL_append]; exact Or.inr (Or.inl h)
          obtain ⟨V1, W, p, q, e', g1, g2, g3, g4⟩ := exists_cut hE.1 V h2 hVa (fun x y h => linkG X hX x y (hsubV x y h))
          have ho2 := small p q g3 ⟨X, hX, hsubV p q g4⟩
          have hV10 := ne_of_last g1
          have hW0 := ne_of_head g2
          subst e'; subst e; subst hπ
          exact move_self I.ne h1 (head_app hV10 h2) g1 g2 (last_app hW0 hVa) hRu g3 hR ho ho2 hav
        · have hX' : X ∈ A ++ B := by rw [hπ] at hX; exact other hX hXY
          subst e; subst hπ
          exact move_split I.ne hX' hXa h1 h2 hRu hR ho hav
    · -- entry of the cycle of `b` after `X`
      right
      obtain ⟨c, hc, hbc⟩ := I.not_mem_un hbf
      obtain ⟨u1, u2, hun⟩ := List.append_of_mem hc
      obtain ⟨T, t, hT, hh, hl, hcyc, hrot, hcs⟩ := exists_rot hbc
      have hcC := I.un_cyc hc
      have hMt : S.M t b := ⟨c, hcC, hcyc⟩
      have hRt : S.R t b := ⟨hMt, fun hG => hE.2 (S.G_left hG hE.1 ▸ hMt)⟩
      have ho := smallUn c hc t b hRt (cAdj_mem hcyc).1
      obtain ⟨A, B, hπ⟩ := List.append_of_mem hX
      have hent : ∃ π', Entry S.O S.R a b T π π' := by
        subst hπ; exact move_entry I.ne hXa hh hl hR ho hav
      obtain ⟨π', m⟩ := hent
      have hab : ∀ d ∈ u1 ++ u2, a ∉ d ∧ b ∉ d := by
        intro d hd
        have hdu : d ∈ un := by
          rw [hun]; simp only [List.mem_append, List.mem_cons] at hd ⊢
          rcases hd with h | h <;> simp [h]
        refine ⟨I.not_un haf d hdu, fun hbd => ?_⟩
        have h1 : (ent ++ un).flatten.Nodup := (I.part.flatten).nodup_iff.mp S.nodup
        rw [List.flatten_append, List.nodup_append, hun] at h1
        have h2 : ((u1 ++ c :: u2).flatten).Perm ((c :: (u1 ++ u2)).flatten) := (List.perm_middle).flatten
        have h3 := h2.nodup_iff.mp h1.2.1
        rw [List.flatten_cons, List.nodup_append] at h3
        exact h3.2.2 b hbc b (List.mem_flatten.mpr ⟨d, hd, hbd⟩) rfl
      refine ⟨π', c, u1, u2, hun, I.entry hE hun hT hrot hl hh hRt hab m, ?_, smallUn c hc⟩
      have p := m.phi
      have e1 : csum (theta S.O S.R) T = sumAdj (theta S.O S.R) T := by
        simp only [csum, lk_eq hl hh, theta_zero hRt]; omega
      have e2 := hcs S.O.ov
      have e3 := hcs (theta S.O S.R)
      have e4 := tl_perm (f := S.O.len) hT
      simp only [base]; omega
  · obtain ⟨hbf, hno⟩ := (I.outer hE hu hnew).resolve_left hA
    obtain ⟨Y, hY, hbY⟩ := List.mem_flatten.mp hbf
    have hYb : Y.head? = some b := by
      rcases exists_pred hbY with h | ⟨y, h⟩
      · exact h
      · exact absurd ⟨Y, hY, h⟩ (hno y)
    by_cases haf : a ∈ π.flatten
    · left
      have hw : ∃ w, Adj π a w := by
        refine Classical.byContradiction fun h => hA ⟨haf, fun z hz => h ⟨z, hz⟩⟩
      obtain ⟨w, X, hX, haw⟩ := hw
      have fin : (∃ π', Move S.O S.R a b π π') → ∃ π', S.Inv (ds ++ [(a, b)]) π' ent un ∧ Phi S.O S.R π' ≤ Phi S.O S.R π := by
        rintro ⟨π', m⟩; exact ⟨π', I.move hE haf hbf m, m.phi⟩
      apply fin
      have hRw := succR w ⟨X, hX, haw⟩
      have ho := small a w hRw ⟨X, hX, haw⟩
      obtain ⟨U, V, e, h1, h2⟩ := split_of_adj haw
      obtain ⟨A, B, hπ⟩ := List.append_of_mem hX
      by_cases hXY : Y = X
      · subst hXY
        have hU0 := ne_of_last h1
        have hUb : U.head? = some b := by rw [e] at hYb; exact head_app hU0 hYb
        have hsubU : ∀ x y, adjL U x y → adjL Y x y := by
          intro x y h; rw [e, adjL_append]; exact Or.inl h
        obtain ⟨U1, W, p, q, e', g1, g2, g3, g4⟩ := exists_cut hE.1 U hUb h1 (fun x y h => linkG Y hX x y (hsubU x y h))
        have ho2 := small p q g3 ⟨Y, hX, hsubU p q g4⟩
        have hU10 := ne_of_last g1
        have hW0 := ne_of_head g2
        subst e'; subst e; subst hπ
        exact move_self' I.ne (head_app hU10 hUb) g1 g2 (last_app hW0 h1) h2 hRw g3 hR ho ho2 hav
      · have hY' : Y ∈ A ++ B := by rw [hπ] at hY; exact other hY hXY
        subst e; subst hπ
        exact move_split' I.ne hY' hYb h1 h2 hRw hR ho hav
    · right
      obtain ⟨c, hc, hac⟩ := I.not_mem_un haf
      obtain ⟨u1, u2, hun⟩ := List.append_of_mem hc
      have hcC := I.un_cyc hc
      -- the successor of `a` in its cycle
      have hsucc : ∃ t, cAdj c a t := by
        rcases exists_succ hac with h | ⟨y, h⟩
        · obtain ⟨y, l, e⟩ := List.exists_cons_of_ne_nil (S.ne c hcC)
          exact ⟨y, Or.inr ⟨h, by rw [e]; rfl⟩⟩
        · exact ⟨y, Or.inl h⟩
      obtain ⟨t, hat⟩ := hsucc
      obtain ⟨T, a', hT, hh, hl, hcyc, hrot, hcs⟩ := exists_rot (cAdj_mem hat).2
      have haa : a' = a := cAdj_left (S.cnodup hcC) hcyc hat
      subst haa
      have hMt : S.M a' t := ⟨c, hcC, hat⟩
      have hRt : S.R a' t := ⟨hMt, fun hG => hE.2 (S.G_right hG hE.1 ▸ hMt)⟩
      have ho := smallUn c hc a' t hRt hac
      obtain ⟨A, B, hπ⟩ := List.append_of_mem hY
      have hent : ∃ π', Entry S.O S.R a' b T π π' := by
        subst hπ; exact move_entry' I.ne hYb hl hh hR ho hav
      obtain ⟨π', m⟩ := hent
      have hab : ∀ d ∈ u1 ++ u2, a' ∉ d ∧ b ∉ d := by
        intro d hd
        have hdu : d ∈ un := by
          rw [hun]; simp only [List.mem_append, List.mem_cons] at hd ⊢
          rcases hd with h | h <;> simp [h]
        refine ⟨fun had => ?_, I.not_un hbf d hdu⟩
        have h1 : (ent ++ un).flatten.Nodup := (I.part.flatten).nodup_iff.mp S.nodup
        rw [List.flatten_append, List.nodup_append, hun] at h1
        have h2 : ((u1 ++ c :: u2).flatten).Perm ((c :: (u1 ++ u2)).flatten) := (List.perm_middle).flatten
        have h3 := h2.nodup_iff.mp h1.2.1
        rw [List.flatten_cons, List.nodup_append] at h3
        exact h3.2.2 a' hac a' (List.mem_flatten.mpr ⟨d, hd, had⟩) rfl
      refine ⟨π', c, u1, u2, hun, I.entry hE hun hT hrot hl hh hRt hab m, ?_, smallUn c hc⟩
      have p := m.phi
      have e1 : csum (theta S.O S.R) T = sumAdj (theta S.O S.R) T := by
        simp only [csum, lk_eq hl hh, theta_zero hRt]; omega
      have e2 := hcs S.O.ov
      have e3 := hcs (theta S.O S.R)
      have e4 := tl_perm (f := S.O.len) hT
      simp only [base]; omega

end Inv
end Run
end SCS.FH
