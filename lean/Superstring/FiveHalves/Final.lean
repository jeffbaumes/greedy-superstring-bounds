import Superstring.FiveHalves.Step
/-! # Start, loop, end: the main theorem for a `Run` -/
namespace SCS.FH
variable {α : Type}

/-- Length of the merged path. -/
def plen (O : OvSys α) (l : List α) : Int := tl O.len l - sumAdj O.ov l

theorem sumAdj_congr {f h : α → α → Int} : ∀ {L : List α}, (∀ u w, adjL L u w → f u w = h u w) → sumAdj f L = sumAdj h L
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, e => by
    simp only [sumAdj]
    rw [e a b (Or.inl ⟨rfl, rfl⟩), sumAdj_congr (L := b :: t) (fun u w h => e u w (Or.inr h))]

theorem tri_lk (O : OvSys α) (P l : List α) (x : α) : lk O.ov P [x] + lk O.ov [x] l ≤ lk O.ov P l + O.len x := by
  by_cases hP : P = []
  · subst hP
    cases l with
    | nil => simp; have := O.le_left x x; have := O.nonneg x x; omega
    | cons q l => simp [lk]; exact O.le_left x q
  · obtain ⟨P', p, rfl⟩ := exists_concat hP
    cases l with
    | nil => simp [lk_concat_cons]; exact O.le_right p x
    | cons q l =>
      have e : lk O.ov [x] (q :: l) = O.ov x q := by simp [lk]
      rw [lk_concat_cons, lk_concat_cons, e]; exact O.tri p x q

/-- Weight of a rotated cycle. -/
def wt (O : OvSys α) (T : List α) : Int := tl O.len T - csum O.ov T

/-- From an order of the strings to an arrangement of the rotated cycles. -/
theorem start_aux (O : OvSys α) : ∀ (σ : List α) (Ts : List (List α)), (∀ T ∈ Ts, ∃ x ∈ σ, T.head? = some x) →
    Ts.flatten.Nodup → (∀ T ∈ Ts, T ≠ []) → ∀ P : List α, ∃ π : List (List α), π.Perm Ts ∧
      plen O π.flatten - lk O.ov P π.flatten ≤ plen O σ - lk O.ov P σ + tl (wt O) Ts
  | [], Ts, hh, _, _, P => by
    have : Ts = [] := by
      cases Ts with
      | nil => rfl
      | cons T Ts => obtain ⟨x, hx, -⟩ := hh T (by simp); simp at hx
    subst this
    exact ⟨[], List.Perm.refl _, by simp [tl]⟩
  | x :: σ, Ts, hh, hn, hne, P => by
    have epl : ∀ l : List α, plen O (x :: l) = O.len x + plen O l - lk O.ov [x] l := by
      intro l
      have := sumAdj_append O.ov [x] l
      simp only [List.singleton_append] at this
      simp only [plen, tl, List.map_cons, List.sum_cons, this, sumAdj]; omega
    have elk : lk O.ov P (x :: σ) = lk O.ov P [x] := lk_app_r (B := [x]) (C := σ) O.ov (by simp)
    by_cases hx : ∃ T ∈ Ts, T.head? = some x
    · obtain ⟨T, hT, hTx⟩ := hx
      obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hT
      have hperm : (L1 ++ T :: L2).Perm (T :: (L1 ++ L2)) := List.perm_middle
      have hn' := (hperm.flatten).nodup_iff.mp hn
      rw [List.flatten_cons, List.nodup_append] at hn'
      have hT0 : T ≠ [] := hne T (by simp)
      obtain ⟨T', t, hTt⟩ := exists_concat hT0
      have hlast : T.getLast? = some t := by rw [hTt]; exact List.getLast?_concat
      have hxT : x ∈ T := List.mem_of_head? hTx
      obtain ⟨π, hp, hb⟩ := start_aux O σ (L1 ++ L2) (by
        intro Z hZ
        have hZ' : Z ∈ L1 ++ T :: L2 := by
          simp only [List.mem_append, List.mem_cons] at hZ ⊢; rcases hZ with h | h <;> simp [h]
        obtain ⟨z, hz, hzh⟩ := hh Z hZ'
        refine ⟨z, ?_, hzh⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd rfl (hn'.2.2 z hxT z (List.mem_flatten.mpr ⟨Z, hZ, List.mem_of_head? hzh⟩))
        · exact hz) hn'.2.1 (by
        intro Z hZ; refine hne Z ?_
        simp only [List.mem_append, List.mem_cons] at hZ ⊢; rcases hZ with h | h <;> simp [h]) [t]
      refine ⟨T :: π, (List.Perm.cons T hp).trans hperm.symm, ?_⟩
      have e1 : lk O.ov P (T :: π).flatten = lk O.ov P [x] := by
        rw [List.flatten_cons, lk_app_r _ hT0]
        obtain ⟨y, T2, e⟩ := List.exists_cons_of_ne_nil hT0
        rw [e] at hTx ⊢; simp at hTx; subst hTx
        exact lk_app_r (B := [y]) (C := T2) O.ov (by simp)
      have e2 : lk O.ov T π.flatten = lk O.ov [t] π.flatten := by
        rw [hTt]; exact lk_app_l O.ov (by simp)
      have e3 : plen O (T :: π).flatten = plen O T + plen O π.flatten - lk O.ov [t] π.flatten := by
        rw [← e2]; simp only [List.flatten_cons, plen, sumAdj_append, tl_append]; omega
      have e4 : lk O.ov T T = lk O.ov [t] [x] := by
        rw [lk_eq hlast hTx]; simp [lk]
      have e5 : tl (wt O) (L1 ++ T :: L2) = tl (wt O) (L1 ++ L2) + wt O T := by
        simp only [tl, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
      have e6 := tri_lk O [t] σ x
      have e7 := epl σ
      rw [e1, e3, elk, e5, e7]
      have e8 : plen O T = wt O T + lk O.ov [t] [x] := by
        simp only [plen, wt, csum, e4]; omega
      omega
    · obtain ⟨π, hp, hb⟩ := start_aux O σ Ts (by
        intro T hT
        obtain ⟨z, hz, hzh⟩ := hh T hT
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd ⟨T, hT, hzh⟩ hx
        · exact ⟨z, hz, hzh⟩) hn hne P
      refine ⟨π, hp, ?_⟩
      have e6 := tri_lk O P σ x
      rw [elk, epl σ]; omega

namespace Run
variable (S : Run α)

/-- Rotation of a `B` cycle at its cut edge. -/
theorem exists_T {c : List α} (hc : c ∈ S.cycles) (hB : S.isB c) : ∃ T : List α, T.Perm c ∧ T ≠ [] ∧
    (∃ x, T.head? = some x ∧ x ∈ c) ∧ (∀ u w, adjL T u w → S.G u w ∧ S.M u w) ∧
    (∀ u w, S.G u w → S.M u w → u ∈ c → adjL T u w) ∧ wt S.O T + plen S.O T = base S c ∧ wt S.O T = wt S.O c := by
  obtain ⟨x, y, hxy, hG, hall⟩ := hB
  obtain ⟨T, t, hT, hh, hl, hcyc, hrot, hcs⟩ := exists_rot (cAdj_mem hxy).2
  have ht : t = x := cAdj_left (S.cnodup hc) hcyc hxy
  subst ht
  have hTn : T.Nodup := hT.nodup_iff.mpr (S.cnodup hc)
  have hGT : ∀ u w, adjL T u w → S.G u w := by
    intro u w h
    refine (hall u w ((hrot u w).mpr (Or.inl h)) ?_).1
    rintro ⟨rfl, rfl⟩
    exact getLast_no_succ hTn hl h
  refine ⟨T, hT, ne_of_head hh, ⟨y, hh, (cAdj_mem hxy).2⟩, ?_, ?_, ?_, ?_⟩
  · intro u w h
    exact ⟨hGT u w h, c, hc, (hrot u w).mpr (Or.inl h)⟩
  · intro u w hg hm hu
    rcases (hrot u w).mp (S.M_in hc hm hu) with h | ⟨h1, h2⟩
    · exact h
    · rw [hl] at h1; rw [hh] at h2
      simp at h1 h2; subst h1; subst h2
      exact absurd hg hG
  · have hR : S.R t y := ⟨⟨c, hc, hxy⟩, hG⟩
    have e1 : sumAdj (theta S.O S.R) T = sumAdj S.O.ov T := by
      refine sumAdj_congr fun u w h => ?_
      exact theta_pos (fun hR' => hR'.2 (hGT u w h))
    have e2 := hcs S.O.ov
    have e3 := hcs (theta S.O S.R)
    have e4 := tl_perm (f := S.O.len) hT
    have e5 : csum (theta S.O S.R) T = sumAdj S.O.ov T := by
      simp only [csum, lk_eq hl hh, theta_zero hR, e1]; omega
    simp only [wt, plen, base]; omega
  · have e2 := hcs S.O.ov
    have e4 := tl_perm (f := S.O.len) hT
    simp only [wt]; omega

open Classical in
noncomputable def Bs : List (List α) := S.cycles.filter fun c => decide (S.isB c)
open Classical in
noncomputable def As : List (List α) := S.cycles.filter fun c => !decide (S.isB c)

theorem mem_Bs {c : List α} : c ∈ S.Bs ↔ c ∈ S.cycles ∧ S.isB c := by simp [Bs]
theorem mem_As {c : List α} : c ∈ S.As ↔ c ∈ S.cycles ∧ ¬ S.isB c := by simp [As]

/-- Rotating every cycle of a list. -/
theorem exists_Ts : ∀ (L : List (List α)), (∀ c ∈ L, c ∈ S.cycles ∧ S.isB c) → ∃ Ts : List (List α),
    Ts.flatten.Perm L.flatten ∧ (∀ T ∈ Ts, T ≠ []) ∧ (∀ T ∈ Ts, ∃ x, T.head? = some x ∧ x ∈ L.flatten) ∧
    (∀ T ∈ Ts, ∀ u w, adjL T u w → S.G u w ∧ S.M u w) ∧
    (∀ u w, S.G u w → S.M u w → u ∈ L.flatten → ∃ T ∈ Ts, adjL T u w) ∧
    tl (wt S.O) Ts + tl (plen S.O) Ts = tl (base S) L
  | [], _ => ⟨[], by simp [tl]⟩
  | c :: L, h => by
    obtain ⟨Ts, h1, h2, h3, h4, h5, h6⟩ := exists_Ts L (fun d hd => h d (List.mem_cons_of_mem _ hd))
    obtain ⟨T, g1, g2, ⟨x, g3, g3'⟩, g4, g5, g6, -⟩ := S.exists_T (h c (by simp)).1 (h c (by simp)).2
    refine ⟨T :: Ts, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.flatten_cons]; exact List.Perm.append g1 h1
    · intro Z hZ; rcases List.mem_cons.mp hZ with rfl | hZ
      · exact g2
      · exact h2 Z hZ
    · intro Z hZ; rcases List.mem_cons.mp hZ with rfl | hZ
      · exact ⟨x, g3, by simp [g3']⟩
      · obtain ⟨z, a, b⟩ := h3 Z hZ; exact ⟨z, a, by simp only [List.flatten_cons, List.mem_append]; exact Or.inr b⟩
    · intro Z hZ; rcases List.mem_cons.mp hZ with rfl | hZ
      · exact g4
      · exact h4 Z hZ
    · intro u w hg hm hu
      rw [List.flatten_cons, List.mem_append] at hu
      rcases hu with hu | hu
      · exact ⟨T, by simp, g5 u w hg hm hu⟩
      · obtain ⟨Z, hZ, e⟩ := h5 u w hg hm hu; exact ⟨Z, by simp [hZ], e⟩
    · simp only [tl, List.map_cons, List.sum_cons] at h6 ⊢; omega

/-- The initial state. `σ` is any order of the strings on `B` cycles. -/
theorem start {σ : List α} (hσ : σ.Perm S.Bs.flatten) : ∃ π : List (List α), S.Inv [] π S.Bs S.As ∧
    Phi S.O S.R π ≤ plen S.O σ + tl (base S) S.Bs := by
  have hpart : S.cycles.Perm (S.Bs ++ S.As) := by
    unfold Bs As; exact (List.filter_append_perm _ _).symm
  obtain ⟨Ts, h1, h2, h3, h4, h5, h6⟩ := S.exists_Ts S.Bs (fun c hc => (S.mem_Bs).mp hc)
  have hnd : S.Bs.flatten.Nodup := by
    have := (hpart.flatten).nodup_iff.mp S.nodup
    rw [List.flatten_append, List.nodup_append] at this; exact this.1
  obtain ⟨π, hp, hb⟩ := start_aux S.O σ Ts (by
    intro T hT; obtain ⟨x, a, b⟩ := h3 T hT; exact ⟨x, hσ.mem_iff.mpr b, a⟩) (h1.nodup_iff.mpr hnd) h2 []
  have hmem : ∀ T, T ∈ π ↔ T ∈ Ts := fun T => hp.mem_iff
  refine ⟨π, ⟨hpart, (hp.flatten).trans h1, fun nd h => h2 nd ((hmem nd).mp h), fun c hc => ((S.mem_As).mp hc).2,
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c _ e he; simp at he
  · intro e he; simp at he
  · rintro x y ⟨nd, hnd, e⟩; exact Or.inr (h4 nd ((hmem nd).mp hnd) x y e).2
  · intro e he; simp at he
  · intro x y hg hm hx
    obtain ⟨T, hT, e⟩ := h5 x y hg hm (((hp.flatten).trans h1).mem_iff.mp hx)
    exact ⟨T, (hmem T).mpr hT, e⟩
  · have e1 : nodeSum (theta S.O S.R) π = tl (sumAdj S.O.ov) π := by
      have : ∀ L : List (List α), (∀ T ∈ L, T ∈ Ts) → tl (sumAdj (theta S.O S.R)) L = tl (sumAdj S.O.ov) L := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons T L ih =>
          intro hL
          have i := ih (fun Z hZ => hL Z (List.mem_cons_of_mem _ hZ))
          have j : sumAdj (theta S.O S.R) T = sumAdj S.O.ov T :=
            sumAdj_congr fun u w h => theta_pos (fun hR => hR.2 (h4 T (hL T (by simp)) u w h).1)
          simp only [tl, List.map_cons, List.sum_cons] at i ⊢; omega
      exact this π (fun T h => (hmem T).mp h)
    have e2 : tl (plen S.O) π = tl S.O.len π.flatten - tl (sumAdj S.O.ov) π := by
      have : ∀ L : List (List α), tl (plen S.O) L = tl S.O.len L.flatten - tl (sumAdj S.O.ov) L := by
        intro L
        induction L with
        | nil => rfl
        | cons T L ih =>
          simp only [List.flatten_cons, tl_append]
          simp only [tl, List.map_cons, List.sum_cons, plen] at ih ⊢; omega
      exact this π
    have e3 : tl (plen S.O) π = tl (plen S.O) Ts := tl_perm hp
    simp only [lk_nil_left] at hb
    simp only [Phi, e1]
    simp only [plen] at hb e3 e2 h6 ⊢
    omega

/-- The cost of a cycle: `mx` is the overlap of one chosen cut edge on each cycle that is not `B`. -/
noncomputable def cost (mx : List α → Int) (c : List α) : Int := by
  classical exact if S.isB c then base S c else base S c - mx c

theorem loop [DecidableEq α] (mx : List α → Int)
    (hmx : ∀ c ∈ S.cycles, ¬ S.isB c → ∃ x y, S.R x y ∧ x ∈ c ∧ mx c = S.O.ov x y)
    {π0 : List (List α)} (I0 : S.Inv [] π0 S.Bs S.As) : ∀ n : Nat, ∃ ds π ent un, S.Inv ds π ent un ∧
      Inv.Upto S ds n ∧ (∀ e ∈ ds, S.rank e.1 e.2 < n) ∧
      Phi S.O S.R π + tl (S.cost mx) S.Bs ≤ Phi S.O S.R π0 + tl (S.cost mx) ent
  | 0 => ⟨[], π0, S.Bs, S.As, I0, fun _ _ _ h => by omega, by simp, by omega⟩
  | n + 1 => by
    obtain ⟨ds, π, ent, un, I, hu, hlt, hP⟩ := loop mx hmx I0 n
    by_cases h : ∃ a b, S.E2 a b ∧ S.rank a b = n
    · obtain ⟨a, b, hE, hr⟩ := h
      have hnew : (a, b) ∉ ds := fun hm => by have := hlt _ hm; simp at this; omega
      have hup : Inv.Upto S (ds ++ [(a, b)]) (n + 1) := by
        intro x y e l
        by_cases hl : S.rank x y < n
        · simp [hu x y e hl]
        · obtain ⟨rfl, rfl⟩ := S.inj x y a b (by omega); simp
      have hlt' : ∀ e ∈ ds ++ [(a, b)], S.rank e.1 e.2 < n + 1 := by
        intro e he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · have := hlt e he; omega
        · simp; omega
      rcases I.step hE (by rw [hr]; exact hu) hnew with ⟨π', I', hp⟩ | ⟨π', c, u1, u2, hun, I', hp, hsm⟩
      · exact ⟨_, π', ent, un, I', hup, hlt', by omega⟩
      · refine ⟨_, π', c :: ent, u1 ++ u2, I', hup, hlt', ?_⟩
        have hc : c ∈ un := by rw [hun]; simp
        have hB := I.unB c hc
        obtain ⟨x, y, hR, hx, hm⟩ := hmx c (I.un_cyc hc) hB
        have := hsm x y hR hx
        have e : tl (S.cost mx) (c :: ent) = (base S c - mx c) + tl (S.cost mx) ent := by
          simp [tl, cost, hB]
        rw [e]; omega
    · refine ⟨ds, π, ent, un, I, ?_, fun e he => by have := hlt e he; omega, hP⟩
      intro x y e l
      by_cases hl : S.rank x y < n
      · exact hu x y e hl
      · exact absurd ⟨x, y, e, by omega⟩ h

theorem rank_bound : ∃ N, ∀ x y, S.rank x y < N := by
  have h1 : ∀ (f : α → Nat) (L : List α), ∃ N, ∀ x ∈ L, f x < N := by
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
  have h2 : ∀ x, ∃ N, ∀ y, S.rank x y < N := by
    intro x
    obtain ⟨N, h⟩ := h1 (S.rank x) S.g
    exact ⟨N, fun y => h y (S.all y)⟩
  have h3 : ∀ L : List α, ∃ N, ∀ x ∈ L, ∀ y, S.rank x y < N := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons a L ih =>
      obtain ⟨N, h⟩ := ih
      obtain ⟨N', h'⟩ := h2 a
      refine ⟨N + N', ?_⟩
      intro x hx y
      rcases List.mem_cons.mp hx with rfl | hx
      · have := h' y; omega
      · have := h x hx y; omega
  obtain ⟨N, h⟩ := h3 S.g
  exact ⟨N, fun x y => h x (S.all x) y⟩

/-- At the end every cycle has entered and the only node is `g`. -/
theorem finish [DecidableEq α] {ds : List (α × α)} {π ent un : List (List α)} (I : S.Inv ds π ent un)
    (hall : ∀ r, Inv.Upto S ds r) : un = [] ∧ Phi S.O S.R π = 2 * plen S.O S.g := by
  have hcut : ∀ x y, S.R x y → x ∈ π.flatten ∧ ¬ Adj π x y := fun x y h =>
    ⟨I.cut_entered (hall (S.rank x y + 1)) h (by omega), I.cut_not_adj (hall (S.rank x y + 1)) h (by omega)⟩
  have hun : un = [] := by
    cases hu : un with
    | nil => rfl
    | cons c un' =>
      exfalso
      have hc : c ∈ un := by rw [hu]; simp
      have hcC := I.un_cyc hc
      obtain ⟨b, l, hcl⟩ := List.exists_cons_of_ne_nil (S.ne c hcC)
      have hno : ∀ u w, cAdj c u w → S.G u w := by
        intro u w h
        refine Classical.byContradiction fun hG => ?_
        have hR : S.R u w := ⟨⟨c, hcC, h⟩, hG⟩
        exact I.not_un (hcut u w hR).1 c hc (cAdj_mem h).1
      have hne : c ≠ [] := S.ne c hcC
      obtain ⟨c', a, hca⟩ := exists_concat hne
      have hl : c.getLast? = some a := by rw [hca]; exact List.getLast?_concat
      have hh : c.head? = some b := by rw [hcl]; rfl
      have i1 := Inv.chain_idx c (fun u w h => hno u w (Or.inl h)) hh hl
      have i2 := idx_adj S.gnodup (hno a b (Or.inr ⟨hl, hh⟩))
      omega
  refine ⟨hun, ?_⟩
  subst hun
  have hflat : π.flatten.Perm S.g := by
    refine I.flat.trans ?_
    have := I.part
    rw [List.append_nil] at this
    exact (this.flatten).symm.trans S.perm.symm
  have hAG : ∀ x y, Adj π x y → S.G x y := fun x y h => I.adj_G h (fun hR => (hcut x y hR).2 h)
  have hGA : ∀ x y, S.G x y → Adj π x y := fun x y h =>
    I.adj_of_G (hall (S.rank x y + 1)) h (by omega) (Or.inl (hflat.mem_iff.mpr (S.all x)))
  cases hg : S.g with
  | nil =>
    have hπ : π = [] := by
      cases hπ : π with
      | nil => rfl
      | cons X π' =>
        have hX := I.ne X (by rw [hπ]; simp)
        obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil hX
        have : x ∈ S.g := S.all x
        rw [hg] at this; simp at this
    subst hπ; simp [Phi, plen, tl, nodeSum, sumAdj]
  | cons x0 t =>
    obtain ⟨X, hX, hx0⟩ := List.mem_flatten.mp (hflat.mem_iff.mpr (S.all x0))
    have hchain : ∀ (L : List α) (z : α), L.head? = some z → z ∈ X → (∀ u w, adjL L u w → Adj π u w) → ∀ w ∈ L, w ∈ X := by
      intro L
      induction L with
      | nil => intro z h; simp at h
      | cons a L ih =>
        intro z h hz hA w hw
        simp at h; subst h
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hz
        · cases L with
          | nil => simp at hw
          | cons b L =>
            obtain ⟨nd, hnd, e⟩ := hA a b (Or.inl ⟨rfl, rfl⟩)
            have : nd = X := cyc_unique I.nodup hnd hX (adjL_mem e).1 hz
            subst this
            exact ih b rfl (adjL_mem e).2 (fun u w h => hA u w (Or.inr h)) w hw
    have hallX : ∀ w, w ∈ X := fun w => hchain S.g x0 (by rw [hg]; rfl) hx0 hGA w (S.all w)
    obtain ⟨A, B, hπ⟩ := List.append_of_mem hX
    have hAB : A ++ B = [] := by
      cases hAB : A ++ B with
      | nil => rfl
      | cons Y l =>
        exfalso
        have hY : Y ∈ A ++ B := by rw [hAB]; simp
        have hYπ : Y ∈ π := by
          rw [hπ]; simp only [List.mem_append, List.mem_cons] at hY ⊢; rcases hY with h | h <;> simp [h]
        obtain ⟨y, l', e⟩ := List.exists_cons_of_ne_nil (I.ne Y hYπ)
        have hn := I.nodup
        rw [hπ] at hn
        have hn' := ((List.perm_middle (a := X) (l₁ := A) (l₂ := B)).flatten).nodup_iff.mp hn
        rw [List.flatten_cons, List.nodup_append] at hn'
        have hyY : y ∈ Y := by rw [e]; simp
        exact hn'.2.2 y (hallX y) y (List.mem_flatten.mpr ⟨Y, hY, hyY⟩) rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hAB
    have hπ' : π = [X] := by simpa using hπ
    subst hπ'
    have hXg : X.Perm S.g := by simpa using hflat
    have hXn : X.Nodup := hXg.nodup_iff.mpr S.gnodup
    have hhead : X.head? = S.g.head? := by
      rcases exists_pred hx0 with h | ⟨y, h⟩
      · rw [h, hg]; rfl
      · exact absurd (hAG y x0 ⟨X, by simp, h⟩) (head_no_pred S.gnodup (by rw [hg]; rfl))
    have hEq : X = S.g := eq_of_adj hXn S.gnodup hXg.length_eq hhead (fun x y h => hAG x y ⟨X, by simp, h⟩)
    subst hEq
    have e1 : sumAdj (theta S.O S.R) S.g = sumAdj S.O.ov S.g :=
      sumAdj_congr fun u w h => theta_pos (fun hR => hR.2 h)
    rw [← hg]
    simp only [Phi, nodeSum, tl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil, e1, plen]
    omega

/-- **Main theorem.** `2|g| ≤ |σ| + Σ_c cost c`, where `σ` is any order of the strings on `B` cycles, `cost c = 2 w_c + o_c` for a
`B` cycle, and `cost c = 2 w_c + (sum of cut overlaps) - (one chosen cut overlap)` for every other cycle. -/
theorem main [DecidableEq α] (mx : List α → Int)
    (hmx : ∀ c ∈ S.cycles, ¬ S.isB c → ∃ x y, S.R x y ∧ x ∈ c ∧ mx c = S.O.ov x y)
    {σ : List α} (hσ : σ.Perm S.Bs.flatten) :
    2 * plen S.O S.g ≤ plen S.O σ + tl (S.cost mx) S.cycles := by
  obtain ⟨π0, I0, h0⟩ := S.start hσ
  obtain ⟨N, hN⟩ := S.rank_bound
  obtain ⟨ds, π, ent, un, I, hu, -, hP⟩ := S.loop mx hmx I0 N
  obtain ⟨rfl, hfin⟩ := S.finish I (fun r x y e _ => hu x y e (hN x y))
  have e1 : tl (S.cost mx) ent = tl (S.cost mx) S.cycles := by
    have := I.part; rw [List.append_nil] at this
    exact (tl_perm this).symm
  have e2 : tl (S.cost mx) S.Bs = tl (base S) S.Bs := by
    have : ∀ L : List (List α), (∀ c ∈ L, S.isB c) → tl (S.cost mx) L = tl (base S) L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons c L ih =>
        intro h
        have i := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
        have j : S.cost mx c = base S c := by simp [cost, h c (by simp)]
        simp only [tl, List.map_cons, List.sum_cons] at i ⊢; omega
    exact this _ (fun c hc => ((S.mem_Bs).mp hc).2)
  omega

end Run
end SCS.FH
