import Superstring.FiveHalves.Unroll
/-! # The cycle-cover inequality -/
namespace SCS.FH

section Cp
variable {α : Type}

theorem cps_fst : ∀ C : List (List α), (∀ c ∈ C, c ≠ []) → (C.map cp).flatten.map Prod.fst = C.flatten
  | [], _ => rfl
  | c :: C, h => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, cp_fst (h c (by simp)), cps_fst C (fun d hd => h d (List.mem_cons_of_mem _ hd))]
theorem cps_snd : ∀ C : List (List α), (∀ c ∈ C, c ≠ []) → ((C.map cp).flatten.map Prod.snd).Perm C.flatten
  | [], _ => List.Perm.refl _
  | c :: C, h => by
    simp only [List.map_cons, List.flatten_cons, List.map_append]
    exact List.Perm.append (cp_snd (h c (by simp))) (cps_snd C (fun d hd => h d (List.mem_cons_of_mem _ hd)))
theorem cps_sum (f : α → α → Int) : ∀ C : List (List α), (∀ c ∈ C, c ≠ []) →
    tl (fun e : α × α => f e.1 e.2) (C.map cp).flatten = tl (csum f) C
  | [], _ => rfl
  | c :: C, h => by
    simp only [List.map_cons, List.flatten_cons, tl_append, cp_sum f (h c (by simp)), cps_sum f C (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    simp [tl]
theorem wts (O : OvSys α) : ∀ C : List (List α), tl (wt O) C = tl O.len C.flatten - tl (csum O.ov) C
  | [] => rfl
  | c :: C => by
    have ih := wts O C
    simp only [List.flatten_cons, tl_append]
    simp only [tl, List.map_cons, List.sum_cons, wt] at ih ⊢; omega

theorem adjP_length : ∀ l : List α, (adjP l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by have := adjP_length (b :: t); simp [adjP] at this ⊢; omega
theorem adjP_get : ∀ (l : List α) (i : Nat) (h : i < (adjP l).length) (h1 : i < l.length) (h2 : i + 1 < l.length), (adjP l)[i] = (l[i], l[i + 1])
  | a :: b :: t, 0, _, _, _ => rfl
  | a :: b :: t, i + 1, h, h1, h2 => by
    have := adjP_get (b :: t) i (by simpa [adjP] using h) (by simpa using h1) (by simpa using h2)
    simpa [adjP] using this
  | [], _, h, _, _ => by simp [adjP] at h
  | [_], _, h, _, _ => by simp [adjP] at h

/-- The cycle as an infinite sequence. -/
def sqOf (c : List α) (hc : c ≠ []) (i : Nat) : α := c[i % c.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hc))

theorem sq_per (c : List α) (hc : c ≠ []) (i : Nat) : sqOf c hc (i + c.length) = sqOf c hc i := by
  simp [sqOf]
theorem sq_mem (c : List α) (hc : c ≠ []) (i : Nat) : sqOf c hc i ∈ c := List.getElem_mem _
theorem exists_sq {c : List α} (hc : c ≠ []) {x : α} (hx : x ∈ c) : ∃ i, sqOf c hc i = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, by simp [sqOf, Nat.mod_eq_of_lt hi]⟩

theorem cp_eq (c : List α) (hc : c ≠ []) : cp c = (List.range c.length).map fun i => (sqOf c hc i, sqOf c hc (i + 1)) := by
  obtain ⟨a, b, h1, h2, e⟩ := cp_spec hc
  have hk : 0 < c.length := List.length_pos_iff.mpr hc
  refine List.ext_getElem ?_ ?_
  · rw [e]; simp [adjP_length]; omega
  · intro i g1 g2
    simp only [List.length_map, List.length_range] at g2
    simp only [List.getElem_map, List.getElem_range, e]
    by_cases hi : i + 1 < c.length
    · rw [List.getElem_append_left (by rw [adjP_length]; omega), adjP_get c i (by rw [adjP_length]; omega) g2 hi]
      simp [sqOf, Nat.mod_eq_of_lt g2, Nat.mod_eq_of_lt hi]
    · have hi' : i = c.length - 1 := by omega
      rw [List.getElem_append_right (by rw [adjP_length]; omega)]
      have e1 : c[c.length - 1]? = some a := by rw [← List.getLast?_eq_getElem?]; exact h1
      have e2 : c[0]? = some b := by rw [← List.head?_eq_getElem?]; exact h2
      have e1' : c[c.length - 1]'(by omega) = a := by rw [List.getElem?_eq_getElem (by omega)] at e1; simpa using e1
      have e2' : c[0] = b := by rw [List.getElem?_eq_getElem hk] at e2; simpa using e2
      have m1 : i % c.length = c.length - 1 := by rw [hi']; exact Nat.mod_eq_of_lt (by omega)
      have m2 : (i + 1) % c.length = 0 := by rw [hi', show c.length - 1 + 1 = c.length by omega]; exact Nat.mod_self _
      simp only [List.getElem_singleton, sqOf, m1, m2, e1', e2']

theorem sq_adj (c : List α) (hc : c ≠ []) (i : Nat) : cAdj c (sqOf c hc i) (sqOf c hc (i + 1)) := by
  have hk : 0 < c.length := List.length_pos_iff.mpr hc
  rw [← cp_mem hc, cp_eq c hc, List.mem_map]
  refine ⟨i % c.length, by simpa using Nat.mod_lt _ hk, ?_⟩
  simp [sqOf]

theorem sta_wt {β : Type} [DecidableEq β] (s : α → List β) (c : List α) (hc : c ≠ []) :
    (sta s (sqOf c hc) c.length : Int) = wt (ofStrings s) c := by
  have h1 : ∀ j, (sta s (sqOf c hc) j : Int) = tl (fun e : α × α => (ofStrings s).len e.1 - (ofStrings s).ov e.1 e.2)
      ((List.range j).map fun i => (sqOf c hc i, sqOf c hc (i + 1))) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.range_succ, List.map_append, tl_append, ← ih]
      have := ov_le_left (s (sqOf c hc j)) (s (sqOf c hc (j + 1)))
      simp [tl, sta, ofStrings]; omega
  rw [h1, ← cp_eq]
  have h2 : ∀ L : List (α × α), tl (fun e : α × α => (ofStrings s).len e.1 - (ofStrings s).ov e.1 e.2) L =
      tl (ofStrings s).len (L.map Prod.fst) - tl (fun e : α × α => (ofStrings s).ov e.1 e.2) L := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih => simp only [tl, List.map_cons, List.sum_cons] at ih ⊢; omega
  rw [h2, cp_fst hc, cp_sum _ hc]; rfl

theorem wt_nonneg {β : Type} [DecidableEq β] (s : α → List β) (c : List α) (hc : c ≠ []) : 0 ≤ wt (ofStrings s) c := by
  rw [← sta_wt s c hc]; omega

end Cp

namespace Run
variable {α : Type} (S : Run α)

/-- The MGREEDY cover is a minimum-weight cycle cover. -/
theorem W_min {C : List (List α)} (hC : ∀ c ∈ C, c ≠ []) (hp : C.flatten.Perm S.g) : tl (wt S.O) S.cycles ≤ tl (wt S.O) C := by
  obtain ⟨N, hN⟩ := S.rank_bound
  obtain ⟨L, g1, g2, g3, g4⟩ := S.agree (L0 := (C.map cp).flatten) (by rw [cps_fst C hC]; exact hp) ((cps_snd C hC).trans hp) N
  have k1 := cps_fst S.cycles S.ne
  have k2 := cps_sum S.O.ov S.cycles S.ne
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
  have hperm : (S.cycles.map cp).flatten.Perm L := by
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
  have e1 := tl_perm (f := fun e : α × α => S.O.ov e.1 e.2) hperm
  have e2 := cps_sum S.O.ov C hC
  have e4 := tl_perm (f := S.O.len) (hp.trans S.perm)
  have e5 := wts S.O S.cycles
  have e6 := wts S.O C
  simp only [sumP] at g3
  omega

end Run

section Count2
/-- Number of `m ∈ [1, k]` with `w ≤ m ≤ o + 1`, for `o ≥ 1`. -/
def cnt (w o : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt w o k + if 1 ≤ o ∧ w ≤ k + 1 ∧ k + 1 ≤ o + 1 then 1 else 0

theorem cnt_ge (w o : Nat) (hw : 1 ≤ w) (ho : 1 ≤ o) : ∀ k, min k (o + 1) + 1 ≤ cnt w o k + w
  | 0 => by simp [cnt]; omega
  | k + 1 => by
    have ih := cnt_ge w o hw ho k
    simp only [cnt]
    split <;> omega

theorem tl_filter {J : Type} (p : J → Prop) [DecidablePred p] (f g : J → Int) (h : ∀ j, g j = f j + if p j then 1 else 0) :
    ∀ L : List J, tl g L = tl f L + (L.filter fun j => decide (p j)).length
  | [] => by simp [tl]
  | a :: L => by
    have ih := tl_filter p f g h L
    have ha := h a
    by_cases hp : p a
    · simp only [hp, ite_true] at ha
      simp only [tl, List.map_cons, List.sum_cons, List.filter_cons, hp, decide_true, ite_true, List.length_cons] at ih ⊢
      omega
    · simp only [hp, ite_false] at ha
      simp only [tl, List.map_cons, List.sum_cons, List.filter_cons, hp, decide_false] at ih ⊢
      simp at ih ⊢
      omega
end Count2

section Main
variable {β : Type} [DecidableEq β]

theorem cover_ineq {S : List (List β)} (hsf : SubstringFree S) {H : List β} (hH : IsSuperstring S H) (R : Run (Fin S.length))
    (hO : R.O = ofStrings (str S)) : R.CoverIneq H.length := by
  intro o ho
  have hin : ∀ i, str S i <:+: H := fun i => hH _ (List.getElem_mem i.isLt)
  have hwt : ∀ c, wt R.O c = wt (ofStrings (str S)) c := fun c => by rw [hO]
  let wN : List (Fin S.length) → Nat := fun c => (wt R.O c).toNat
  let oN : List (Fin S.length) → Nat := fun c => (o c).toNat
  -- overlaps on a cycle are at least the closing overlap
  have hov : ∀ c ∈ R.cycles, ∀ u w, cAdj c u w → oN c ≤ ov (str S u) (str S w) := by
    intro c hc u w huw
    obtain ⟨x, y, hxy, e, hmax⟩ := ho c hc
    have := R.anti u w x y (hmax u w huw)
    rw [hO] at this
    have e' : o c = (ov (str S x) (str S y) : Int) := by rw [e, hO]; rfl
    have e2 : ((ov (str S x) (str S y) : Nat) : Int) ≤ (ov (str S u) (str S w) : Nat) := this
    simp only [oN]; omega
  have hoN : ∀ c ∈ R.cycles, o c = oN c := by
    intro c hc
    obtain ⟨x, y, hxy, e, -⟩ := ho c hc
    have e' : o c = (ov (str S x) (str S y) : Int) := by rw [e, hO]; rfl
    simp only [oN]; omega
  have hwN : ∀ c ∈ R.cycles, wt R.O c = wN c := by
    intro c hc
    have := wt_nonneg (str S) c (R.ne c hc)
    simp only [wN]; rw [hwt]; omega
  by_cases hβ : ¬ Nonempty β
  · -- no letters: all strings are empty
    have hemp : ∀ l : List β, l = [] := by
      intro l; cases l with
      | nil => rfl
      | cons a l => exact absurd ⟨a⟩ hβ
    have z : ∀ L : List (List (Fin S.length)), (∀ c ∈ L, c ∈ R.cycles) → tl (fun c => max (o c - wt R.O c) 0) L ≤ 0 := by
      intro L
      induction L with
      | nil => intro _; simp [tl]
      | cons c L ih =>
        intro h
        have i := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
        have hc := h c (by simp)
        have e1 := hwN c hc
        have e2 : o c = 0 := by
          obtain ⟨x, y, hxy, e, -⟩ := ho c hc
          have e' : o c = (ov (str S x) (str S y) : Int) := by rw [e, hO]; rfl
          rw [e', hemp (str S x)]; simp [ov, ovGo]
        simp only [tl, List.map_cons, List.sum_cons] at i ⊢; omega
    have := z R.cycles (fun _ h => h)
    omega
  obtain ⟨b0⟩ := Classical.not_not.mp hβ
  -- the periodic word of a cycle with positive closing overlap
  have good : ∀ c, ∃ T : Nat → β, c ∈ R.cycles → 1 ≤ oN c → Per T (wN c) ∧ (∀ x ∈ c, ∃ a, str S x = win T a (str S x).length) ∧
      (∀ m, m ≤ oN c + 1 → ∀ y, win T y m <:+: H) := by
    intro c
    by_cases hcc : c ∈ R.cycles ∧ 1 ≤ oN c
    · obtain ⟨hc, ho1⟩ := hcc
      have hne := R.ne c hc
      have hd : ∀ i, ov (str S (sqOf c hne i)) (str S (sqOf c hne (i + 1))) < (str S (sqOf c hne i)).length := by
        intro i
        have := hov c hc _ _ (sq_adj c hne i)
        exact ov_lt_left (by omega)
      obtain ⟨T, hT, hper⟩ := unroll (str S) (sqOf c hne) hd (sq_per c hne)
      have hst : sta (str S) (sqOf c hne) c.length = wN c := by
        have e1 := sta_wt (str S) c hne
        have e2 := hwN c hc
        rw [hwt] at e2; omega
      rw [hst] at hper
      have hocc : ∀ x ∈ c, ∃ a, str S x = win T a (str S x).length := by
        intro x hx
        obtain ⟨i, rfl⟩ := exists_sq hne hx
        exact ⟨_, hT i⟩
      have hpos : 0 < wN c := by
        rw [← hst]
        have hk : 0 < c.length := List.length_pos_iff.mpr hne
        have := sta_mono (str S) (sqOf c hne) hd (show 1 ≤ c.length by omega)
        have := sta_lt (str S) (sqOf c hne) hd 0
        simp only [sta] at *; omega
      refine ⟨T, fun _ _ => ⟨⟨hpos, hper, ?_⟩, hocc, ?_⟩⟩
      · -- primitive, by minimality
        intro p hp0 hpw hT'
        obtain ⟨σ, hσ, hσ0, hσw⟩ := arrange (str S) hne (R.cnodup hc) (fun x _ y _ hxy => sf_ne hsf x y hxy) hp0 hT' hocc
        obtain ⟨A, B, hAB⟩ := List.append_of_mem hc
        have hmin := R.W_min (C := A ++ σ :: B) (by
          intro d hd
          simp only [List.mem_append, List.mem_cons] at hd
          rcases hd with h | rfl | h
          · exact R.ne d (by rw [hAB]; simp [h])
          · exact hσ0
          · exact R.ne d (by rw [hAB]; simp [h])) (by
          refine List.Perm.trans ?_ R.perm.symm
          rw [hAB]
          simp only [List.flatten_append, List.flatten_cons]
          exact List.Perm.append_left _ (List.Perm.append_right _ hσ))
        rw [hAB] at hmin
        simp only [tl, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hmin
        have e := hwN c hc
        rw [hwt σ] at hmin
        omega
      · intro m hm y
        obtain ⟨i, hi⟩ := win_in (str S) (sqOf c hne) hd hT (m := m) (fun i => by have := hov c hc _ _ (sq_adj c hne i); omega) y
        exact hi.trans (hin _)
    · exact ⟨fun _ => b0, fun h1 h2 => absurd ⟨h1, h2⟩ hcc⟩
  let T : List (Fin S.length) → Nat → β := fun c => Classical.choose (good c)
  have hT : ∀ c, c ∈ R.cycles → 1 ≤ oN c → Per (T c) (wN c) ∧ (∀ x ∈ c, ∃ a, str S x = win (T c) a (str S x).length) ∧
      (∀ m, m ≤ oN c + 1 → ∀ y, win (T c) y m <:+: H) := fun c => Classical.choose_spec (good c)
  -- different cycles carry different words
  have hnc : ∀ c ∈ R.cycles, ∀ d ∈ R.cycles, 1 ≤ oN c → 1 ≤ oN d → c ≠ d → wN c = wN d → ∀ r r', ¬ ∀ t, T c (r + t) = T d (r' + t) := by
    intro c hc d hd h1 h2 hcd hw r r' he
    obtain ⟨Pc, occ, -⟩ := hT c hc h1
    obtain ⟨Pd, occd, -⟩ := hT d hd h2
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hc
    have hd' : d ∈ A ++ B := by
      rw [hAB] at hd
      simp only [List.mem_append, List.mem_cons] at hd ⊢
      rcases hd with h | h | h
      · exact Or.inl h
      · exact absurd h.symm hcd
      · exact Or.inr h
    obtain ⟨C, D, hCD⟩ := List.append_of_mem hd'
    have hp : R.cycles.Perm (c :: d :: (C ++ D)) := by
      rw [hAB]; refine List.perm_middle.trans (List.Perm.cons _ ?_)
      rw [hCD]; exact List.perm_middle
    have hfn : (c ++ (d ++ (C ++ D).flatten)).Nodup := by
      have := hp.flatten.nodup_iff.mp R.nodup
      simpa using this
    have hX : (c ++ d).Nodup := by
      rw [← List.append_assoc, List.nodup_append] at hfn; exact hfn.1
    obtain ⟨σ, hσ, hσ0, hσw⟩ := arrange (str S) (X := c ++ d) (by simp [R.ne c hc]) hX (fun x _ y _ hxy => sf_ne hsf x y hxy) Pd.pos Pd.per (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨a, ha⟩ := occ x hx
        refine ⟨r' + (a + r * wN c - r), ha.trans (win_ext fun t _ => ?_)⟩
        have e1 := per_mul Pc.per (a + t) r
        have hle : r ≤ r * wN c := Nat.le_mul_of_pos_right r Pc.pos
        have e2 := he (a + r * wN c - r + t)
        rw [show r + (a + r * wN c - r + t) = a + t + r * wN c by omega] at e2
        rw [← e1, e2]; congr 1; omega
      · exact occd x hx)
    have hmin := R.W_min (C := σ :: (C ++ D)) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hσ0
      · exact R.ne z (by rw [hp.mem_iff]; simp only [List.mem_cons]; exact Or.inr (Or.inr hz))) (by
      refine List.Perm.trans ?_ R.perm.symm
      refine List.Perm.trans ?_ hp.flatten.symm
      simp only [List.flatten_cons]
      rw [← List.append_assoc]
      exact List.Perm.append_right _ hσ)
    rw [tl_perm hp] at hmin
    simp only [tl, List.map_cons, List.sum_cons] at hmin
    have e1 := hwN c hc; have e2 := hwN d hd
    rw [hwt σ] at hmin
    have := Pc.pos
    omega
  have hcyn : R.cycles.Nodup := by
    have h := R.nodup
    have key : ∀ L : List (List (Fin S.length)), (∀ c ∈ L, c ≠ []) → L.flatten.Nodup → L.Nodup := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons c L ih =>
        intro hne hn
        rw [List.flatten_cons, List.nodup_append] at hn
        refine List.nodup_cons.mpr ⟨fun hc => ?_, ih (fun d hd => hne d (List.mem_cons_of_mem _ hd)) hn.2.1⟩
        obtain ⟨x, t, e⟩ := List.exists_cons_of_ne_nil (hne c (by simp))
        exact hn.2.2 x (by rw [e]; simp) x (List.mem_flatten.mpr ⟨c, hc, by rw [e]; simp⟩) rfl
    exact key _ R.ne h
  have level : ∀ k, k ≤ H.length → tl (fun c => (cnt (wN c) (oN c) k : Int)) R.cycles + (subw H 0).length ≤ (subw H k).length + k := by
    intro k
    induction k with
    | zero =>
      intro _
      have : ∀ L : List (List (Fin S.length)), tl (fun c => (cnt (wN c) (oN c) 0 : Int)) L = 0 := by
        intro L; induction L with
        | nil => rfl
        | cons c L ih => simp [tl, cnt] at ih ⊢; exact ih
      rw [this]; omega
    | succ k ih =>
      intro hk
      have i := ih (by omega)
      let p : List (Fin S.length) → Prop := fun c => 1 ≤ oN c ∧ wN c ≤ k + 1 ∧ k + 1 ≤ oN c + 1
      have f := tl_filter p (fun c => (cnt (wN c) (oN c) k : Int)) (fun c => (cnt (wN c) (oN c) (k + 1) : Int)) (by
        intro c; simp only [cnt, p]; split <;> simp) R.cycles
      let A := R.cycles.filter fun c => decide (p c)
      have hA : ∀ c ∈ A, c ∈ R.cycles ∧ p c := by
        intro c hc; simp only [A, List.mem_filter, decide_eq_true_eq] at hc; exact hc
      have c1 := count_level A (hcyn.filter _) T wN (k + 1) (by omega) hk
        (fun c hc => (hT c (hA c hc).1 (hA c hc).2.1).1) (fun c hc => (hA c hc).2.2.1)
        (fun c hc y => by
          have hw := (hT c (hA c hc).1 (hA c hc).2.1).2.2 (k + 1) (hA c hc).2.2.2 y
          rw [mem_subw hk]
          obtain ⟨i, h1, h2⟩ := occ_of_infix hw
          rw [win_length] at h1 h2
          exact ⟨i, h1, h2⟩)
        (fun c hc d hd hcd hw => hnc c (hA c hc).1 d (hA d hd).1 (hA c hc).2.1 (hA d hd).2.1 hcd hw)
      simp only [Nat.add_sub_cancel] at c1
      have hlen : (R.cycles.filter fun c => decide (p c)).length = A.length := rfl
      rw [f, hlen]; omega
  have last := level H.length (Nat.le_refl _)
  have l0 : (subw H 0).length ≥ 1 := by
    have : ([] : List β) ∈ subw H 0 := (mem_subw (by omega)).mpr ⟨0, by omega, by simp⟩
    exact List.length_pos_of_mem this
  have lN : (subw H H.length).length ≤ 1 := by
    have hall : ∀ e ∈ subw H H.length, e = H := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := (mem_subw (Nat.le_refl _)).mp he
      have : i = 0 := by omega
      subst this; simp
    have hn := subw_nodup H H.length
    match hL : subw H H.length with
    | [] => simp
    | [_] => simp
    | a :: b :: t =>
      rw [hL] at hall hn
      have := hall a (by simp); have := hall b (by simp)
      subst_vars; simp at hn
  have fin : ∀ L : List (List (Fin S.length)), (∀ c ∈ L, c ∈ R.cycles) →
      tl (fun c => max (o c - wt R.O c) 0) L ≤ tl (fun c => (cnt (wN c) (oN c) H.length : Int)) L := by
    intro L
    induction L with
    | nil => intro _; simp [tl]
    | cons c L ih =>
      intro h
      have i := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      have hc := h c (by simp)
      have j : max (o c - wt R.O c) 0 ≤ (cnt (wN c) (oN c) H.length : Int) := by
        rw [hoN c hc, hwN c hc]
        by_cases h1 : 1 ≤ oN c
        · have hw := (hT c hc h1).1.pos
          have g := cnt_ge (wN c) (oN c) hw h1 H.length
          have hle : oN c + 1 ≤ H.length := by
            have := ((hT c hc h1).2.2 (oN c + 1) (Nat.le_refl _) 0).length_le
            simpa using this
          omega
        · omega
      simp only [tl, List.map_cons, List.sum_cons] at i ⊢; omega
  have f := fin R.cycles (fun _ h => h)
  omega

end Main
end SCS.FH

/-- **Greedy ≤ 5/2, with no outside assumption, for executions without open cycles.** For every greedy execution on a substring-free set and
every common superstring `H` there is a run `R` (greedy's own order and an MGREEDY cover for the same edge order) with `|g|` its length such that, if every
cycle of the cover is `B` (cut once, at its last edge) or has charge at most its closing overlap or its weight, then `2|g| ≤ 5|H|`. -/
theorem SCS.FH.greedy_five_halves {β : Type} [DecidableEq β] {S : List (List β)} (hsf : SCS.FH.SubstringFree S) {g H : List β}
    (hg : SCS.GreedyOutput S g) (hH : SCS.IsSuperstring S H) :
    ∃ R : SCS.FH.Run (Fin S.length), R.O = SCS.FH.ofStrings (SCS.FH.str S) ∧ (g.length : Int) = SCS.FH.plen R.O R.g ∧
      R.CoverIneq H.length ∧
      ((∀ c ∈ R.cycles, R.isB c ∨ R.chargeOK c) → 2 * g.length ≤ 5 * H.length) := by
  obtain ⟨R, hO, hlen, -, -, h⟩ := SCS.FH.greedy_end_to_end hsf hg hH
  have hc := SCS.FH.cover_ineq hsf hH R hO
  exact ⟨R, hO, hlen, hc, h hc⟩

#print axioms SCS.FH.cover_ineq
#print axioms SCS.FH.greedy_five_halves
