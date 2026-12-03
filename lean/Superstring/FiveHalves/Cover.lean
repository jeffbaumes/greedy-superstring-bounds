import Superstring.FiveHalves.Scan
/-! # The MGREEDY cover has minimum weight: `W ≤` any path length -/
namespace SCS.FH
variable {α : Type}

def adjP : List α → List (α × α)
  | a :: b :: t => (a, b) :: adjP (b :: t)
  | _ => []

theorem adjP_fst : ∀ l : List α, (adjP l).map Prod.fst = l.dropLast
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by simp [adjP, adjP_fst (b :: t)]
theorem adjP_snd : ∀ l : List α, (adjP l).map Prod.snd = l.tail
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by have := adjP_snd (b :: t); simp [adjP] at this ⊢; exact this
theorem adjP_mem : ∀ (l : List α) (x y : α), (x, y) ∈ adjP l ↔ adjL l x y
  | [], _, _ => by simp [adjP, adjL]
  | [_], _, _ => by simp [adjP, adjL]
  | a :: b :: t, x, y => by simp [adjP, adjL, adjP_mem (b :: t) x y]
theorem adjP_sum (f : α → α → Int) : ∀ l : List α, tl (fun e : α × α => f e.1 e.2) (adjP l) = sumAdj f l
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have := adjP_sum f (b :: t)
    simp only [tl, adjP, List.map_cons, List.sum_cons, sumAdj] at this ⊢; omega

/-- Pairs of a nonempty cycle, with first element `b` and last element `a`. -/
def cp (c : List α) : List (α × α) :=
  match c.getLast?, c.head? with
  | some a, some b => adjP c ++ [(a, b)]
  | _, _ => []

theorem cp_spec {c : List α} (hc : c ≠ []) : ∃ a b, c.getLast? = some a ∧ c.head? = some b ∧ cp c = adjP c ++ [(a, b)] := by
  obtain ⟨c', a, e⟩ := exists_concat hc
  obtain ⟨b, t, e'⟩ := List.exists_cons_of_ne_nil hc
  have h1 : c.getLast? = some a := by rw [e]; exact List.getLast?_concat
  have h2 : c.head? = some b := by rw [e']; rfl
  exact ⟨a, b, h1, h2, by simp [cp, h1, h2]⟩

theorem cp_fst {c : List α} (hc : c ≠ []) : (cp c).map Prod.fst = c := by
  obtain ⟨a, b, h1, h2, e⟩ := cp_spec hc
  rw [e, List.map_append, adjP_fst]
  obtain ⟨c', a', e'⟩ := exists_concat hc
  subst e'
  simp at h1; subst h1
  simp

theorem cp_snd {c : List α} (hc : c ≠ []) : ((cp c).map Prod.snd).Perm c := by
  obtain ⟨a, b, h1, h2, e⟩ := cp_spec hc
  rw [e, List.map_append, adjP_snd]
  obtain ⟨b', t, e'⟩ := List.exists_cons_of_ne_nil hc
  subst e'
  simp at h2; subst h2
  simp

theorem cp_mem {c : List α} (hc : c ≠ []) (x y : α) : (x, y) ∈ cp c ↔ cAdj c x y := by
  obtain ⟨a, b, h1, h2, e⟩ := cp_spec hc
  rw [e, List.mem_append, adjP_mem]
  simp only [cAdj, h1, h2, List.mem_singleton, Prod.mk.injEq, Option.some.injEq]
  grind

theorem cp_sum (f : α → α → Int) {c : List α} (hc : c ≠ []) : tl (fun e : α × α => f e.1 e.2) (cp c) = csum f c := by
  obtain ⟨a, b, h1, h2, e⟩ := cp_spec hc
  rw [e, tl_append, adjP_sum, csum, lk_eq h1 h2]; simp [tl]

theorem fst_unique {L : List (α × α)} (h : (L.map Prod.fst).Nodup) {x y z : α} (h1 : (x, y) ∈ L) (h2 : (x, z) ∈ L) : y = z := by
  induction L with
  | nil => simp at h1
  | cons e L ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
    · rw [← h1] at h2; simpa using h2.symm
    · exact absurd (List.mem_map.mpr ⟨_, h2, by rw [← h1]⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨_, h1, by rw [← h2]⟩) h.1
    · exact ih h.2 h1 h2

theorem snd_unique {L : List (α × α)} (h : (L.map Prod.snd).Nodup) {x y z : α} (h1 : (x, z) ∈ L) (h2 : (y, z) ∈ L) : x = y := by
  induction L with
  | nil => simp at h1
  | cons e L ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
    · rw [← h1] at h2; simpa using h2.symm
    · exact absurd (List.mem_map.mpr ⟨_, h2, by rw [← h1]⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨_, h1, by rw [← h2]⟩) h.1
    · exact ih h.2 h1 h2

theorem nodup_of_fst {L : List (α × α)} (h : (L.map Prod.fst).Nodup) : L.Nodup := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    exact ⟨fun he => h.1 (List.mem_map.mpr ⟨e, he, rfl⟩), ih h.2⟩

namespace Run
variable (S : Run α)

def sumP (L : List (α × α)) : Int := tl (fun e : α × α => S.O.ov e.1 e.2) L

theorem agree {L0 : List (α × α)} (h1 : (L0.map Prod.fst).Perm S.g) (h2 : (L0.map Prod.snd).Perm S.g) :
    ∀ k, ∃ L : List (α × α), (L.map Prod.fst).Perm S.g ∧ (L.map Prod.snd).Perm S.g ∧ S.sumP L0 ≤ S.sumP L ∧
      ∀ x y, S.M x y → S.rank x y < k → (x, y) ∈ L
  | 0 => ⟨L0, h1, h2, Int.le_refl _, fun _ _ _ h => by omega⟩
  | k + 1 => by
    obtain ⟨L, g1, g2, g3, g4⟩ := agree h1 h2 k
    by_cases hk : ∃ x y, S.M x y ∧ S.rank x y = k
    · obtain ⟨x, y, hM, hr⟩ := hk
      have done : (x, y) ∈ L → ∃ L : List (α × α), (L.map Prod.fst).Perm S.g ∧ (L.map Prod.snd).Perm S.g ∧ S.sumP L0 ≤ S.sumP L ∧
          ∀ x y, S.M x y → S.rank x y < k + 1 → (x, y) ∈ L := by
        intro hin
        refine ⟨L, g1, g2, g3, fun u w hu hl => ?_⟩
        by_cases hlt : S.rank u w < k
        · exact g4 u w hu hlt
        · obtain ⟨rfl, rfl⟩ := S.inj u w x y (by omega); exact hin
      have n1 := g1.nodup_iff.mpr S.gnodup
      have n2 := g2.nodup_iff.mpr S.gnodup
      obtain ⟨⟨x0, y'⟩, hxy', rfl⟩ := List.mem_map.mp (g1.mem_iff.mpr (S.all x))
      obtain ⟨⟨x', y0⟩, hx'y, rfl⟩ := List.mem_map.mp (g2.mem_iff.mpr (S.all y))
      simp only at hM hr done hxy' hx'y
      by_cases hy : y' = y0
      · subst hy; exact done hxy'
      by_cases hx : x' = x0
      · subst hx; exact done hx'y
      obtain ⟨A, B, hA⟩ := List.append_of_mem hxy'
      have hx2 : (x', y0) ∈ A ++ B := by
        rw [hA] at hx'y
        simp only [List.mem_append, List.mem_cons, Prod.mk.injEq] at hx'y ⊢
        rcases hx'y with h | ⟨h, -⟩ | h
        · exact Or.inl h
        · exact absurd h hx
        · exact Or.inr h
      obtain ⟨C, D, hC⟩ := List.append_of_mem hx2
      have hp : L.Perm ((x0, y') :: (x', y0) :: (C ++ D)) := by
        rw [hA]; refine List.perm_middle.trans (List.Perm.cons _ ?_)
        rw [hC]; exact List.perm_middle
      refine ⟨(x0, y0) :: (x', y') :: (C ++ D), ?_, ?_, ?_, ?_⟩
      · have := (hp.map Prod.fst).symm.trans g1
        simpa using this
      · have := (hp.map Prod.snd).symm.trans g2
        refine List.Perm.trans ?_ this
        simpa using List.Perm.swap _ _ _
      · have e := tl_perm (f := fun e : α × α => S.O.ov e.1 e.2) hp
        have b1 : S.O.ov x0 y' ≤ S.O.ov x0 y0 := by
          refine S.anti _ _ _ _ (Nat.not_lt.mp fun hlt => ?_)
          have hnM : ¬ S.M x0 y' := fun h => hy (S.M_right h hM)
          rcases S.mgreedy x0 y' hnM with ⟨z, hz, l⟩ | ⟨z, hz, l⟩
          · have : z = y0 := S.M_right hz hM
            subst this; omega
          · have : z = x0 := snd_unique n2 (g4 z y' hz (by omega)) hxy'
            subst this; exact hnM hz
        have b2 : S.O.ov x' y0 ≤ S.O.ov x0 y0 := by
          refine S.anti _ _ _ _ (Nat.not_lt.mp fun hlt => ?_)
          have hnM : ¬ S.M x' y0 := fun h => hx (S.M_left h hM)
          rcases S.mgreedy x' y0 hnM with ⟨z, hz, l⟩ | ⟨z, hz, l⟩
          · have : z = y0 := fst_unique n1 (g4 x' z hz (by omega)) hx'y
            subst this; exact hnM hz
          · have : z = x0 := S.M_left hz hM
            subst this; omega
        have mg := S.O.monge x0 y0 x' y' b1 b2
        simp only [sumP, tl, List.map_cons, List.sum_cons] at e g3 ⊢
        omega
      · intro u w hu hl
        by_cases hlt : S.rank u w < k
        · have hin := g4 u w hu hlt
          rw [hp.mem_iff] at hin
          simp only [List.mem_cons, Prod.mk.injEq] at hin ⊢
          rcases hin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
          · exact absurd (S.M_right hu hM) hy
          · exact absurd (S.M_left hu hM) hx
          · exact Or.inr (Or.inr h)
        · obtain ⟨rfl, rfl⟩ := S.inj u w x0 y0 (by omega); simp
    · refine ⟨L, g1, g2, g3, fun u w hu hl => ?_⟩
      by_cases hlt : S.rank u w < k
      · exact g4 u w hu hlt
      · exact absurd ⟨u, w, hu, by omega⟩ hk

/-- `W` is at most the length of any path through all strings. -/
theorem W_le {σ : List α} (hσ : σ.Perm S.g) : tl (wt S.O) S.cycles ≤ plen S.O σ := by
  by_cases h0 : σ = []
  · have hg : S.g = [] := by subst h0; simpa using hσ.symm
    have hc : S.cycles = [] := by
      cases hc : S.cycles with
      | nil => rfl
      | cons c l =>
        obtain ⟨x, t, e⟩ := List.exists_cons_of_ne_nil (S.ne c (by rw [hc]; simp))
        have := S.all x; rw [hg] at this; simp at this
    rw [hc, h0]; simp [tl, plen, sumAdj]
  obtain ⟨N, hN⟩ := S.rank_bound
  obtain ⟨L, g1, g2, g3, g4⟩ := S.agree (L0 := cp σ) (by rw [cp_fst h0]; exact hσ) ((cp_snd h0).trans hσ) N
  -- the pairs of the cover
  have key : ∀ C : List (List α), (∀ c ∈ C, c ≠ []) → ((C.map cp).flatten.map Prod.fst = C.flatten ∧
      tl (fun e : α × α => S.O.ov e.1 e.2) (C.map cp).flatten = tl (csum S.O.ov) C) := by
    intro C
    induction C with
    | nil => intro _; simp [tl]
    | cons c C ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      have hc := h c (by simp)
      refine ⟨by simp only [List.map_cons, List.flatten_cons, List.map_append, cp_fst hc, i1], ?_⟩
      simp only [List.map_cons, List.flatten_cons, tl_append, i2, cp_sum _ hc]
      simp [tl]
  obtain ⟨k1, k2⟩ := key S.cycles S.ne
  have nLM : ((S.cycles.map cp).flatten.map Prod.fst).Nodup := by rw [k1]; exact S.nodup
  have nL := g1.nodup_iff.mpr S.gnodup
  have hmem : ∀ x y, (x, y) ∈ (S.cycles.map cp).flatten ↔ S.M x y := by
    intro x y
    rw [List.mem_flatten]
    constructor
    · rintro ⟨l, hl, h⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact ⟨c, hc, (cp_mem (S.ne c hc) x y).mp h⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨cp c, List.mem_map.mpr ⟨c, hc, rfl⟩, (cp_mem (S.ne c hc) x y).mpr h⟩
  have hp : (S.cycles.map cp).flatten.Perm L := by
    rw [List.perm_ext_iff_of_nodup (nodup_of_fst nLM) (nodup_of_fst nL)]
    rintro ⟨x, y⟩
    rw [hmem]
    constructor
    · intro h; exact g4 x y h (hN x y)
    · intro h
      obtain ⟨c, hc, hx⟩ := S.mem_cyc x
      obtain ⟨z, hz⟩ := cAdj_succ hx
      have hM : S.M x z := ⟨c, hc, hz⟩
      have : y = z := fst_unique nL h (g4 x z hM (hN x z))
      subst this; exact hM
  have e1 := tl_perm (f := fun e : α × α => S.O.ov e.1 e.2) hp
  have e2 := cp_sum S.O.ov h0
  have e3 := lk_nonneg S.O.nonneg σ σ
  have e4 := tl_perm (f := S.O.len) (hσ.trans S.perm)
  have e5 : ∀ C : List (List α), tl (wt S.O) C = tl S.O.len C.flatten - tl (csum S.O.ov) C := by
    intro C
    induction C with
    | nil => rfl
    | cons c C ih =>
      simp only [List.flatten_cons, tl_append]
      simp only [tl, List.map_cons, List.sum_cons, wt] at ih ⊢; omega
  have e6 := e5 S.cycles
  simp only [sumP] at g3
  simp only [plen, csum] at *
  omega

end Run
end SCS.FH
