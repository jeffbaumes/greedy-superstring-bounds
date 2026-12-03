import Superstring.FiveHalves.Entry
/-! # The structural argument -/
namespace SCS.FH
variable {α : Type}

/-- A path of `E`-edges of rank below `r`. -/
inductive RPath (E : α → α → Prop) (rank : α → α → Nat) (r : Nat) : α → α → Prop
  | refl (a : α) : RPath E rank r a a
  | step {a b c : α} : E a b → rank a b < r → RPath E rank r b c → RPath E rank r a c

/-- A greedy run `g` (the final path) and an MGREEDY cycle cover, both obtained by scanning the ordered pairs by `rank`.
`greedy`: a pair not used by greedy was blocked by an earlier greedy edge at one of its ends, or by a path that it would close.
`mgreedy`: a pair not used by MGREEDY was blocked by an earlier MGREEDY edge at one of its ends. -/
structure Run (α : Type) where
  O : OvSys α
  cycles : List (List α)
  g : List α
  rank : α → α → Nat
  ne : ∀ c ∈ cycles, c ≠ []
  nodup : cycles.flatten.Nodup
  perm : g.Perm cycles.flatten
  all : ∀ x, x ∈ g
  anti : ∀ x y z w, rank x y ≤ rank z w → O.ov z w ≤ O.ov x y
  inj : ∀ x y z w, rank x y = rank z w → x = z ∧ y = w
  greedy : ∀ x y, ¬ adjL g x y → (∃ z, adjL g x z ∧ rank x z < rank x y) ∨
    (∃ z, adjL g z y ∧ rank z y < rank x y) ∨ RPath (adjL g) rank (rank x y) y x
  mgreedy : ∀ x y, ¬ (∃ c ∈ cycles, cAdj c x y) →
    (∃ z, (∃ c ∈ cycles, cAdj c x z) ∧ rank x z < rank x y) ∨
    (∃ z, (∃ c ∈ cycles, cAdj c z y) ∧ rank z y < rank x y)

namespace Run
variable (S : Run α)

def G (x y : α) : Prop := adjL S.g x y
def M (x y : α) : Prop := ∃ c ∈ S.cycles, cAdj c x y
/-- Cut edges. -/
def R (x y : α) : Prop := S.M x y ∧ ¬ S.G x y
def E2 (x y : α) : Prop := S.G x y ∧ ¬ S.M x y
/-- Cycles that are cut once, at an edge later than all their other edges. -/
def isB (c : List α) : Prop := ∃ x y, cAdj c x y ∧ ¬ S.G x y ∧
  ∀ u w, cAdj c u w → ¬ (u = x ∧ w = y) → S.G u w ∧ S.rank u w < S.rank x y

theorem gnodup : S.g.Nodup := S.perm.nodup_iff.mpr S.nodup
theorem G_right {x y z : α} (h1 : S.G x y) (h2 : S.G x z) : y = z := adjL_right S.gnodup h1 h2
theorem G_left {x y z : α} (h1 : S.G x z) (h2 : S.G y z) : x = y := adjL_left S.gnodup h1 h2

theorem cyc_unique : ∀ {L : List (List α)}, L.flatten.Nodup → ∀ {c d : List α} {x : α}, c ∈ L → d ∈ L → x ∈ c → x ∈ d → c = d
  | [], _, _, _, _, h, _, _, _ => by simp at h
  | a :: L, hn, c, d, x, hc, hd, hx, hy => by
    rw [List.flatten_cons, List.nodup_append] at hn
    rcases List.mem_cons.mp hc with rfl | hc' <;> rcases List.mem_cons.mp hd with rfl | hd'
    · rfl
    · exact absurd rfl (hn.2.2 x hx x (List.mem_flatten.mpr ⟨d, hd', hy⟩))
    · exact absurd rfl (hn.2.2 x hy x (List.mem_flatten.mpr ⟨c, hc', hx⟩))
    · exact cyc_unique hn.2.1 hc' hd' hx hy

theorem cnodup {c : List α} (hc : c ∈ S.cycles) : c.Nodup := by
  have := S.nodup
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatten] at this
  rw [List.nodup_iff_pairwise_ne]; exact this.1 c hc

theorem M_right {x y z : α} (h1 : S.M x y) (h2 : S.M x z) : y = z := by
  obtain ⟨c, hc, e⟩ := h1; obtain ⟨d, hd, f⟩ := h2
  have : c = d := cyc_unique S.nodup hc hd (cAdj_mem e).1 (cAdj_mem f).1
  subst this; exact cAdj_right (S.cnodup hc) e f
theorem M_left {x y z : α} (h1 : S.M x z) (h2 : S.M y z) : x = y := by
  obtain ⟨c, hc, e⟩ := h1; obtain ⟨d, hd, f⟩ := h2
  have : c = d := cyc_unique S.nodup hc hd (cAdj_mem e).2 (cAdj_mem f).2
  subst this; exact cAdj_left (S.cnodup hc) e f

theorem M_in {c : List α} (hc : c ∈ S.cycles) {x y : α} (h : S.M x y) (hx : x ∈ c) : cAdj c x y := by
  obtain ⟨d, hd, e⟩ := h
  have : c = d := cyc_unique S.nodup hc hd hx (cAdj_mem e).1
  subst this; exact e
theorem M_in' {c : List α} (hc : c ∈ S.cycles) {x y : α} (h : S.M x y) (hy : y ∈ c) : cAdj c x y := by
  obtain ⟨d, hd, e⟩ := h
  have : c = d := cyc_unique S.nodup hc hd hy (cAdj_mem e).2
  subst this; exact e

theorem mem_cyc (x : α) : ∃ c ∈ S.cycles, x ∈ c := by
  have := S.perm.mem_iff.mp (S.all x)
  obtain ⟨c, hc, h⟩ := List.mem_flatten.mp this
  exact ⟨c, hc, h⟩

/-- No `G`-path returns. -/
theorem G_path_idx [DecidableEq α] {r : Nat} {x y : α} (h : RPath S.G S.rank r x y) :
    S.g.idxOf x ≤ S.g.idxOf y := by
  induction h with
  | refl a => exact Nat.le_refl _
  | step e _ _ ih => have := idx_adj S.gnodup e; omega

/-- The state of the process after the `E2`-edges in `ds`. -/
structure Inv (ds : List (α × α)) (π ent un : List (List α)) : Prop where
  part : S.cycles.Perm (ent ++ un)
  flat : π.flatten.Perm ent.flatten
  ne : ∀ nd ∈ π, nd ≠ []
  unB : ∀ c ∈ un, ¬ S.isB c
  unT : ∀ c ∈ un, ∀ e ∈ ds, e.1 ∉ c ∧ e.2 ∉ c
  dsE : ∀ e ∈ ds, S.E2 e.1 e.2
  edge : ∀ x y, Adj π x y → (x, y) ∈ ds ∨ S.M x y
  have_ds : ∀ e ∈ ds, Adj π e.1 e.2
  have_GM : ∀ x y, S.G x y → S.M x y → x ∈ π.flatten → Adj π x y

variable {S}
namespace Inv
variable {ds : List (α × α)} {π ent un : List (List α)}

theorem nodup (I : S.Inv ds π ent un) : π.flatten.Nodup := by
  have h1 : (ent ++ un).flatten.Nodup := (I.part.flatten).nodup_iff.mp S.nodup
  rw [List.flatten_append, List.nodup_append] at h1
  exact I.flat.nodup_iff.mpr h1.1

theorem mem_iff (I : S.Inv ds π ent un) {x : α} : x ∈ π.flatten ↔ ∃ c ∈ ent, x ∈ c := by
  rw [I.flat.mem_iff, List.mem_flatten]

theorem ent_cyc (I : S.Inv ds π ent un) {c : List α} (h : c ∈ ent) : c ∈ S.cycles := by
  rw [I.part.mem_iff]; simp [h]
theorem un_cyc (I : S.Inv ds π ent un) {c : List α} (h : c ∈ un) : c ∈ S.cycles := by
  rw [I.part.mem_iff]; simp [h]

theorem not_mem_un (I : S.Inv ds π ent un) {x : α} (h : x ∉ π.flatten) : ∃ c ∈ un, x ∈ c := by
  obtain ⟨c, hc, hx⟩ := S.mem_cyc x
  rw [I.part.mem_iff, List.mem_append] at hc
  rcases hc with hc | hc
  · exact absurd (I.mem_iff.mpr ⟨c, hc, hx⟩) h
  · exact ⟨c, hc, hx⟩

theorem adj_flat {x y : α} (h : Adj π x y) : adjL π.flatten x y := by
  obtain ⟨nd, hnd, e⟩ := h
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hnd
  rw [flat3, adjL_append, adjL_append]
  exact Or.inr (Or.inl (Or.inl e))

theorem adj_right (I : S.Inv ds π ent un) {x y z : α} (h1 : Adj π x y) (h2 : Adj π x z) : y = z :=
  adjL_right I.nodup (adj_flat h1) (adj_flat h2)
theorem adj_left (I : S.Inv ds π ent un) {x y z : α} (h1 : Adj π x z) (h2 : Adj π y z) : x = y :=
  adjL_left I.nodup (adj_flat h1) (adj_flat h2)
theorem adj_mem {x y : α} (h : Adj π x y) : x ∈ π.flatten ∧ y ∈ π.flatten := adjL_mem (adj_flat h)

theorem cyc_mem (I : S.Inv ds π ent un) {x y : α} (h : S.M x y) : x ∈ π.flatten ↔ y ∈ π.flatten := by
  obtain ⟨c, hc, e⟩ := h
  have key : ∀ z, z ∈ c → (z ∈ π.flatten ↔ c ∈ ent) := by
    intro z hz
    rw [I.mem_iff]
    constructor
    · rintro ⟨d, hd, hz'⟩
      have : d = c := cyc_unique S.nodup (I.ent_cyc hd) hc hz' hz
      rw [← this]; exact hd
    · intro h; exact ⟨c, h, hz⟩
  rw [key x (cAdj_mem e).1, key y (cAdj_mem e).2]

/-- All `E2`-edges of rank below `r` are processed. -/
def Upto (S : Run α) (ds : List (α × α)) (r : Nat) : Prop := ∀ x y, S.E2 x y → S.rank x y < r → (x, y) ∈ ds

/-- A `G`-edge of small rank out of an entered string is inside a node. -/
theorem adj_of_G (I : S.Inv ds π ent un) {r : Nat} (hu : Upto S ds r) {x y : α} (h : S.G x y)
    (hr : S.rank x y < r) (hx : x ∈ π.flatten ∨ y ∈ π.flatten) : Adj π x y := by
  by_cases hM : S.M x y
  · exact I.have_GM x y h hM (hx.elim id (fun h => (I.cyc_mem hM).mpr h))
  · exact I.have_ds _ (hu x y ⟨h, hM⟩ hr)

theorem path_adj [DecidableEq α] (I : S.Inv ds π ent un) {r : Nat} (hu : Upto S ds r) {x y : α}
    (h : RPath S.G S.rank r x y) (hx : x ∈ π.flatten) : π.flatten.idxOf x ≤ π.flatten.idxOf y := by
  induction h with
  | refl a => exact Nat.le_refl _
  | step e hr _ ih =>
    have a := I.adj_of_G hu e hr (Or.inl hx)
    have := idx_adj I.nodup (adj_flat a)
    have := ih (adj_mem a).2
    omega

/-- A `G`-path of small rank starting in a node stays in it. -/
theorem path_node (I : S.Inv ds π ent un) {r : Nat} (hu : Upto S ds r) {x y : α}
    (h : RPath S.G S.rank r x y) : ∀ nd ∈ π, x ∈ nd → y ∈ nd := by
  induction h with
  | refl a => intro nd _ h; exact h
  | step e hr _ ih =>
    intro nd hnd hx
    obtain ⟨nd', hnd', e'⟩ := I.adj_of_G hu e hr (Or.inl (List.mem_flatten.mpr ⟨nd, hnd, hx⟩))
    have : nd' = nd := cyc_unique I.nodup hnd' hnd (adjL_mem e').1 hx
    subst this
    exact ih nd' hnd (adjL_mem e').2

/-- A pure path around an unentered cycle makes it a `B` cycle. -/
theorem pure_path (I : S.Inv ds π ent un) {r : Nat} (hu : Upto S ds r) {c : List α} (hc : c ∈ un)
    {x y : α} (hp : RPath S.G S.rank r x y) : ∀ (L : List α) , L.Nodup → L.head? = some x → L.getLast? = some y →
      (∀ u ∈ L, u ∈ c) → (∀ u w, adjL L u w → cAdj c u w) →
      ∀ u w, adjL L u w → S.G u w ∧ S.rank u w < r := by
  induction hp with
  | refl a =>
    intro L hn hh hl _ _ u w e
    cases L with
    | nil => simp at hh
    | cons b t =>
      simp at hh; subst hh
      cases t with
      | nil => exact e.elim
      | cons d t =>
        have : b ∈ d :: t := List.mem_of_getLast? (by simpa using hl)
        exact absurd this (List.nodup_cons.mp hn).1
  | @step a b d e hr hp ih =>
    intro L hn hh hl hm hA u w huw
    cases L with
    | nil => simp at hh
    | cons a' t =>
      have : a' = a := by simpa using hh
      subst this
      cases t with
      | nil => exact huw.elim
      | cons b' t =>
        have hac : a' ∈ c := hm a' (by simp)
        have hM : S.M a' b := by
          refine Classical.byContradiction fun hM => ?_
          exact (I.unT c hc _ (hu a' b ⟨e, hM⟩ hr)).1 hac
        have h1 : cAdj c a' b' := hA a' b' (Or.inl ⟨rfl, rfl⟩)
        have hb : b = b' := cAdj_right (S.cnodup (I.un_cyc hc)) (S.M_in (I.un_cyc hc) hM hac) h1
        subst hb
        rcases huw with ⟨rfl, rfl⟩ | huw
        · exact ⟨e, hr⟩
        · exact ih (b :: t) (List.nodup_cons.mp hn).2 rfl (by simpa using hl)
            (fun u hu => hm u (List.mem_cons_of_mem _ hu)) (fun u w h => hA u w (Or.inr h)) u w huw

/-- (1) A cut edge of small rank belongs to an entered cycle. -/
theorem cut_entered (I : S.Inv ds π ent un) {r : Nat} (hu : Upto S ds r) {x y : α} (h : S.R x y)
    (hr : S.rank x y < r) : x ∈ π.flatten := by
  refine Classical.byContradiction fun hx => ?_
  obtain ⟨c, hc, hxc⟩ := I.not_mem_un hx
  have hcyc := S.M_in (I.un_cyc hc) h.1 hxc
  have hy : y ∉ π.flatten := fun h' => hx ((I.cyc_mem h.1).mpr h')
  have hu' : Upto S ds (S.rank x y) := fun a b e l => hu a b e (by omega)
  rcases S.greedy x y h.2 with ⟨z, e, l⟩ | ⟨z, e, l⟩ | p
  · have hM : ¬ S.M x z := fun hM => h.2 (S.M_right hM h.1 ▸ e)
    exact (I.unT c hc _ (hu' x z ⟨e, hM⟩ l)).1 hxc
  · have hM : ¬ S.M z y := fun hM => h.2 (S.M_left hM h.1 ▸ e)
    exact (I.unT c hc _ (hu' z y ⟨e, hM⟩ l)).2 (cAdj_mem hcyc).2
  · obtain ⟨T, a, hT, hh, hl, ha, hrot, -⟩ := exists_rot (cAdj_mem hcyc).2
    have hax : a = x := cAdj_left (S.cnodup (I.un_cyc hc)) ha hcyc
    subst hax
    have key := I.pure_path hu' hc p T (hT.nodup_iff.mpr (S.cnodup (I.un_cyc hc))) hh hl
      (fun u hu => hT.mem_iff.mp hu) (fun u w e => (hrot u w).mpr (Or.inl e))
    refine I.unB c hc ⟨a, y, hcyc, h.2, ?_⟩
    intro u w huw hne
    rcases (hrot u w).mp huw with e | ⟨e1, e2⟩
    · exact key u w e
    · rw [hl] at e1; rw [hh] at e2
      simp at e1 e2
      exact absurd ⟨e1.symm, e2.symm⟩ hne

/-- (4) A cut edge of small rank is not a link of a node. -/
theorem cut_not_adj [DecidableEq α] (I : S.Inv ds π ent un) {r : Nat} (hu : Upto S ds r) {x y : α} (h : S.R x y)
    (hr : S.rank x y < r) : ¬ Adj π x y := by
  intro hA
  have hu' : Upto S ds (S.rank x y) := fun a b e l => hu a b e (by omega)
  rcases S.greedy x y h.2 with ⟨z, e, l⟩ | ⟨z, e, l⟩ | p
  · have := I.adj_right hA (I.adj_of_G hu' e l (Or.inl (adj_mem hA).1))
    exact h.2 (this ▸ e)
  · have := I.adj_left hA (I.adj_of_G hu' e l (Or.inr (adj_mem hA).2))
    exact h.2 (this ▸ e)
  · have h1 := I.path_adj hu' p (adj_mem hA).2
    have h2 := idx_adj I.nodup (adj_flat hA)
    omega

/-- A link that is not a cut edge is a greedy edge. -/
theorem adj_G (I : S.Inv ds π ent un) {x y : α} (h : Adj π x y) (hR : ¬ S.R x y) : S.G x y := by
  rcases I.edge x y h with e | e
  · exact (I.dsE _ e).1
  · exact Classical.byContradiction fun hG => hR ⟨e, hG⟩

/-- (6) Links between different nodes are at most the current overlap. -/
theorem avail (I : S.Inv ds π ent un) {a b : α} (hu : Upto S ds (S.rank a b)) : Avail S.O π (S.O.ov a b) := by
  have key : ∀ (A B : List (List α)) (X : List α), π = A ++ X :: B → ∀ Y, Y ∈ A ++ B → ∀ x y,
      X.getLast? = some x → Y.head? = some y → S.O.ov x y ≤ S.O.ov a b := by
    intro A B X e Y hY x y hx hy
    have hXm : X ∈ π := by rw [e]; simp
    have hYm : Y ∈ π := by
      rw [e]; simp only [List.mem_append, List.mem_cons] at hY ⊢
      rcases hY with h | h <;> simp [h]
    have hdis : ∀ z, z ∈ X → z ∈ Y → False := by
      intro z h1 h2
      have hn := I.nodup
      rw [e] at hn
      have hp : (A ++ X :: B).Perm (X :: (A ++ B)) := List.perm_middle
      have hn' := (hp.flatten).nodup_iff.mp hn
      rw [List.flatten_cons, List.nodup_append] at hn'
      exact hn'.2.2 z h1 z (List.mem_flatten.mpr ⟨Y, hY, h2⟩) rfl
    have ndX : ∀ nd ∈ π, nd.Nodup := by
      intro nd h
      have := I.nodup
      rw [List.nodup_iff_pairwise_ne, List.pairwise_flatten] at this
      rw [List.nodup_iff_pairwise_ne]; exact this.1 nd h
    have xm : x ∈ X := List.mem_of_getLast? hx
    have ym : y ∈ Y := List.mem_of_head? hy
    have no1 : ∀ z, ¬ Adj π x z := by
      rintro z ⟨nd, hnd, h⟩
      have : nd = X := cyc_unique I.nodup hnd hXm (adjL_mem h).1 xm
      subst this; exact getLast_no_succ (ndX _ hnd) hx h
    have no2 : ∀ z, ¬ Adj π z y := by
      rintro z ⟨nd, hnd, h⟩
      have : nd = Y := cyc_unique I.nodup hnd hYm (adjL_mem h).2 ym
      subst this; exact head_no_pred (ndX _ hnd) hy h
    have xf : x ∈ π.flatten := List.mem_flatten.mpr ⟨X, hXm, xm⟩
    have yf : y ∈ π.flatten := List.mem_flatten.mpr ⟨Y, hYm, ym⟩
    by_cases hr : S.rank a b ≤ S.rank x y
    · exact S.anti _ _ _ _ hr
    have hr' : S.rank x y < S.rank a b := by omega
    exfalso
    by_cases hG : S.G x y
    · exact no1 y (I.adj_of_G hu hG hr' (Or.inl xf))
    have hu' : Upto S ds (S.rank x y) := fun p q e l => hu p q e (by omega)
    rcases S.greedy x y hG with ⟨z, e1, l⟩ | ⟨z, e1, l⟩ | p
    · exact no1 z (I.adj_of_G hu' e1 l (Or.inl xf))
    · exact no2 z (I.adj_of_G hu' e1 l (Or.inr yf))
    · exact hdis x xm (I.path_node hu' p Y hYm ym)
  intro A X B e Y hY
  have hYm : Y ∈ π := by
    rw [e]; simp only [List.mem_append, List.mem_cons] at hY ⊢
    rcases hY with h | h <;> simp [h]
  have hX0 : X ≠ [] := I.ne X (by rw [e]; simp)
  have hY0 : Y ≠ [] := I.ne Y hYm
  obtain ⟨X1, xl, hXl⟩ := exists_concat hX0
  obtain ⟨Y1, yl, hYl⟩ := exists_concat hY0
  obtain ⟨xh, X2, hXh⟩ := List.exists_cons_of_ne_nil hX0
  obtain ⟨yh, Y2, hYh⟩ := List.exists_cons_of_ne_nil hY0
  have lX : X.getLast? = some xl := by rw [hXl]; exact List.getLast?_concat
  have lY : Y.getLast? = some yl := by rw [hYl]; exact List.getLast?_concat
  have hX : X.head? = some xh := by rw [hXh]; rfl
  have hY' : Y.head? = some yh := by rw [hYh]; rfl
  constructor
  · rw [lk_eq lX hY']; exact key A B X e Y hY _ _ lX hY'
  · rw [lk_eq lY hX]
    -- decompose at `Y`
    rcases List.mem_append.mp hY with h | h
    · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem h
      exact key A1 (A2 ++ X :: B) Y (by rw [e]; simp) X (by simp) _ _ lY hX
    · obtain ⟨B1, B2, rfl⟩ := List.append_of_mem h
      exact key (A ++ X :: B1) B2 Y (by rw [e]; simp) X (by simp) _ _ lY hX

end Inv
end Run
end SCS.FH
