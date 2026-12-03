import Superstring.FiveHalves.Order
/-! # End-to-end statements about greedy outputs of string sets -/
namespace SCS.FH

theorem mul_key {A B K : Nat} (h : A < B) : A * K + K ≤ B * K := by
  have : (A + 1) * K ≤ B * K := Nat.mul_le_mul_right K h
  rw [Nat.add_mul, Nat.one_mul] at this; exact this

section Rank
variable {n : Nat} (f : Fin n → Fin n → Nat) (N0 : Nat) (G : Fin n → Fin n → Prop)

open Classical in
/-- Larger overlap first; at equal overlap greedy's edges first; then by index. -/
noncomputable def rk (x y : Fin n) : Nat :=
  (N0 - f x y) * (2 * (n * n)) + ((if G x y then 0 else n * n) + (x.val * n + y.val))

theorem code_lt (x y : Fin n) : x.val * n + y.val < n * n := by
  have h1 := x.isLt; have h2 := y.isLt
  have := mul_key (K := n) h1
  omega

theorem off_lt (x y : Fin n) : (open Classical in if G x y then 0 else n * n) + (x.val * n + y.val) < 2 * (n * n) := by
  have := code_lt x y
  split <;> omega

theorem rk_anti (hN : ∀ x y, f x y < N0) (x y z w : Fin n) (h : rk f N0 G x y ≤ rk f N0 G z w) : f z w ≤ f x y := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have h1 := hN x y; have h2 := hN z w
  have k := mul_key (A := N0 - f z w) (B := N0 - f x y) (K := 2 * (n * n)) (by omega)
  have o := off_lt G z w
  simp only [rk] at h
  omega

theorem rk_inj (hN : ∀ x y, f x y < N0) (x y z w : Fin n) (h : rk f N0 G x y = rk f N0 G z w) : x = z ∧ y = w := by
  have e : f x y = f z w := Nat.le_antisymm (rk_anti f N0 G hN z w x y (by omega)) (rk_anti f N0 G hN x y z w (by omega))
  have c1 := code_lt x y; have c2 := code_lt z w
  have hc : x.val * n + y.val = z.val * n + w.val := by
    simp only [rk, e] at h
    split at h <;> split at h <;> omega
  have hy := y.isLt; have hw := w.isLt
  have hx : x.val = z.val := by
    rcases Nat.lt_trichotomy x.val z.val with hl | he | hl
    · have := mul_key (K := n) hl; omega
    · exact he
    · have := mul_key (K := n) hl; omega
  refine ⟨Fin.ext hx, Fin.ext ?_⟩
  rw [hx] at hc; omega

theorem rk_lt (hN : ∀ x y, f x y < N0) {x y u w : Fin n} (hG : ¬ G x y) (hG' : G u w) (h : f x y ≤ f u w) : rk f N0 G u w < rk f N0 G x y := by
  have c1 := code_lt x y; have c2 := code_lt u w
  simp only [rk, hG, hG', ite_true, ite_false]
  rcases Nat.lt_or_ge (f x y) (f u w) with hl | hl
  · have h1 := hN u w
    have k := mul_key (A := N0 - f u w) (B := N0 - f x y) (K := 2 * (n * n)) (by omega)
    omega
  · have e : f x y = f u w := by omega
    rw [e]; omega

end Rank

section Strings
variable {β : Type} [DecidableEq β]

/-- No string of the list is inside another one (at a different position). -/
def SubstringFree (S : List (List β)) : Prop := S.Pairwise fun u w => ¬ u <:+: w ∧ ¬ w <:+: u

def str (S : List (List β)) (i : Fin S.length) : List β := S[i]

omit [DecidableEq β] in
theorem sf_ne {S : List (List β)} (h : SubstringFree S) (i j : Fin S.length) (hij : i ≠ j) : ¬ str S i <:+: str S j := by
  unfold SubstringFree at h
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne (fun e => hij (Fin.ext e) : i.val ≠ j.val) with hl | hl
  · exact (h i j i.isLt j.isLt hl).1
  · exact (h j i j.isLt i.isLt hl).2

theorem conn_rpath {ι : Type} {E E' : ι → ι → Prop} {rank : ι → ι → Nat} {r : Nat} (h : ∀ u w, E u w → E' u w ∧ rank u w < r)
    {x y : ι} (c : Conn E x y) : RPath E' rank r x y := by
  induction c with
  | refl a => exact .refl a
  | step e _ ih => exact .step (h _ _ e).1 (h _ _ e).2 ih

/-- **Gap 1.** Every greedy execution on a substring-free set gives a `Run` whose path length is the length of the output. -/
theorem exists_run {S : List (List β)} (hsf : SubstringFree S) {g : List β} (hg : GreedyOutput S g) :
    ∃ R : Run (Fin S.length), R.O = ofStrings (str S) ∧ (g.length : Int) = plen R.O R.g := by
  let xs := List.finRange S.length
  have hall : ∀ x : Fin S.length, x ∈ xs := fun x => List.mem_finRange x
  have hxn : xs.Nodup := List.nodup_finRange S.length
  let ents := xs.map fun i => (([i] : List (Fin S.length)), str S i)
  have hfst : (ents.map Prod.fst).flatten = xs := by
    have : ∀ L : List (Fin S.length), ((L.map fun i => (([i] : List (Fin S.length)), str S i)).map Prod.fst).flatten = L := by
      intro L; induction L with
      | nil => rfl
      | cons a L ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl
    exact this xs
  have hsnd : ents.map Prod.snd = S := by
    simp only [ents, List.map_map, xs]
    refine List.ext_getElem (by simp) ?_
    intro k h1 h2
    simp [str]
  have hI : SI (str S) ents := by
    refine ⟨?_, ?_, ?_⟩
    · have hp : xs.Pairwise (fun i j => i ≠ j) := by rw [← List.nodup_iff_pairwise_ne]; exact hxn
      refine List.pairwise_map.mpr (hp.imp ?_)
      intro i j hij
      refine ⟨⟨sf_ne hsf i j hij, sf_ne hsf j i (Ne.symm hij)⟩, ?_, ?_⟩
      · simp [lk, ofStrings]
      · simp [lk, ofStrings]
    · intro e he; obtain ⟨i, -, rfl⟩ := List.mem_map.mp he; simp
    · intro e he; obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
      simp [plen, tl, sumAdj, ofStrings]
  obtain ⟨path, p1, p2, -, p4⟩ := exec (str S) hg ents hI hsnd (by rw [hfst]; exact hxn)
  rw [hfst] at p1
  have pall : ∀ x, x ∈ path := fun x => p1.mem_iff.mpr (hall x)
  let f : Fin S.length → Fin S.length → Nat := fun x y => ov (str S x) (str S y)
  obtain ⟨N0, hN⟩ := bound2 xs hall f
  let rank := rk f N0 (adjL path)
  have inj := rk_inj f N0 (adjL path) hN
  obtain ⟨cs, c1, c2, c3⟩ := exists_cover xs hxn hall rank inj
  have hAdj : ∀ u w, ¬ Adj (ents.map Prod.fst) u w := by
    rintro u w ⟨nd, hnd, h⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hnd
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    exact h.elim
  have conv : ∀ x y, ¬ adjL path x y → ∀ u w, EE (str S) path ents ((ofStrings (str S)).ov x y) u w → adjL path u w ∧ rank u w < rank x y := by
    rintro x y hA u w ⟨h1, h2⟩
    refine ⟨h1, rk_lt f N0 (adjL path) hN hA h1 ?_⟩
    rcases h2 with h2 | h2
    · exact absurd h2 (hAdj u w)
    · simp only [ofStrings] at h2; simp only [f]; omega
  refine ⟨{ O := ofStrings (str S), cycles := cs, g := path, rank := rank, ne := c1, nodup := c2.nodup_iff.mpr hxn,
            perm := p1.trans c2.symm, all := pall, anti := ?_, inj := inj, greedy := ?_, mgreedy := c3 }, rfl, p2⟩
  · intro x y z w h
    have := rk_anti f N0 (adjL path) hN x y z w h
    simp only [ofStrings]; simp only [f] at this; omega
  · intro x y hA
    rcases p4 x y (pall x) (pall y) hA with ⟨z, h⟩ | ⟨z, h⟩ | h
    · exact Or.inl ⟨z, conv x y hA _ _ h⟩
    · exact Or.inr (Or.inl ⟨z, conv x y hA _ _ h⟩)
    · exact Or.inr (Or.inr (conn_rpath (conv x y hA) h))

end Strings

namespace Run
variable {α : Type} (S : Run α)

/-- `o` is the overlap of the last edge of `c`. -/
def closing (c : List α) (o : Int) : Prop := ∃ x y, cAdj c x y ∧ o = S.O.ov x y ∧ ∀ u w, cAdj c u w → S.rank u w ≤ S.rank x y

theorem exists_closing {c : List α} (hc : c ≠ []) : ∃ o, S.closing c o := by
  have : ∀ L : List (α × α), L ≠ [] → ∃ e ∈ L, ∀ d ∈ L, S.rank d.1 d.2 ≤ S.rank e.1 e.2 := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a L ih =>
      intro _
      by_cases hL : L = []
      · subst hL; exact ⟨a, by simp, by simp⟩
      · obtain ⟨e, he, h⟩ := ih hL
        by_cases hle : S.rank a.1 a.2 ≤ S.rank e.1 e.2
        · refine ⟨e, List.mem_cons_of_mem _ he, ?_⟩
          intro d hd; rcases List.mem_cons.mp hd with rfl | hd
          · exact hle
          · exact h d hd
        · refine ⟨a, by simp, ?_⟩
          intro d hd; rcases List.mem_cons.mp hd with rfl | hd
          · exact Nat.le_refl _
          · have := h d hd; omega
  obtain ⟨x0, t, e0⟩ := List.exists_cons_of_ne_nil hc
  obtain ⟨y0, hy0⟩ := cAdj_succ (c := c) (x := x0) (by rw [e0]; simp)
  have hne : cp c ≠ [] := by
    intro h; have := (cp_mem hc x0 y0).mpr hy0; rw [h] at this; simp at this
  obtain ⟨⟨x, y⟩, he, h⟩ := this (cp c) hne
  exact ⟨S.O.ov x y, x, y, (cp_mem hc x y).mp he, rfl, fun u w huw => h (u, w) ((cp_mem hc u w).mpr huw)⟩

theorem base_B {c : List α} (hc : c ∈ S.cycles) (hB : S.isB c) {o : Int} (ho : S.closing c o) : base S c = 2 * wt S.O c + o := by
  obtain ⟨x, y, hxy, hG, hall⟩ := hB
  obtain ⟨p, q, hpq, rfl, hmax⟩ := ho
  have hpx : p = x ∧ q = y := by
    refine Classical.byContradiction fun hne => ?_
    have h1 := (hall p q hpq hne).2
    have h2 := hmax x y hxy
    omega
  obtain ⟨rfl, rfl⟩ := hpx
  obtain ⟨T, t, hT, hh, hl, hcyc, hrot, hcs⟩ := exists_rot (cAdj_mem hxy).2
  have ht : t = p := cAdj_left (S.cnodup hc) hcyc hxy
  subst ht
  have hTn : T.Nodup := hT.nodup_iff.mpr (S.cnodup hc)
  have hR : S.R t q := ⟨⟨c, hc, hxy⟩, hG⟩
  have e1 : sumAdj (theta S.O S.R) T = sumAdj S.O.ov T := by
    refine sumAdj_congr fun u w h => theta_pos fun hR' => hR'.2 ?_
    refine (hall u w ((hrot u w).mpr (Or.inl h)) ?_).1
    rintro ⟨rfl, rfl⟩
    exact getLast_no_succ hTn hl h
  have e2 := hcs S.O.ov
  have e3 := hcs (theta S.O S.R)
  have e4 : csum (theta S.O S.R) T = sumAdj S.O.ov T := by
    simp only [csum, lk_eq hl hh, theta_zero hR, e1]; omega
  have e5 : csum S.O.ov T = sumAdj S.O.ov T + S.O.ov t q := by simp only [csum, lk_eq hl hh]
  simp only [wt, base]; omega

/-- The charge of `c` (cut overlaps minus one of them) is at most its closing overlap or its weight. -/
def chargeOK (c : List α) : Prop :=
  ∃ o, S.closing c o ∧ ∃ x y, S.R x y ∧ x ∈ c ∧ base S c - 2 * wt S.O c - S.O.ov x y ≤ max o (wt S.O c)

/-- The cycle-cover inequality of arXiv 2609.01365 in the form its proof gives: `Σ max(o_c - w_c, 0) ≤ h`. -/
def CoverIneq (h : Int) : Prop :=
  ∀ o : List α → Int, (∀ c ∈ S.cycles, S.closing c (o c)) → tl (fun c => max (o c - wt S.O c) 0) S.cycles ≤ h

theorem closing_unique {c : List α} {o o' : Int} (h : S.closing c o) (h' : S.closing c o') : o = o' := by
  obtain ⟨x, y, h1, rfl, h2⟩ := h
  obtain ⟨u, w, g1, rfl, g2⟩ := h'
  have a := h2 u w g1; have b := g2 x y h1
  obtain ⟨rfl, rfl⟩ := S.inj x y u w (by omega); rfl

theorem five_halves' [DecidableEq α] (OPT : Int) {σ τ : List α} (hσ : σ.Perm S.Bs.flatten) (h1 : plen S.O σ ≤ OPT)
    (hτ : τ.Perm S.g) (h2 : plen S.O τ ≤ OPT) (h3 : S.CoverIneq OPT) (hc : ∀ c ∈ S.cycles, S.isB c ∨ S.chargeOK c) :
    2 * plen S.O S.g ≤ 5 * OPT := by
  classical
  have hcl : ∀ c : List α, ∃ o, c ∈ S.cycles → S.closing c o := by
    intro c
    by_cases h : c ∈ S.cycles
    · obtain ⟨o, ho⟩ := S.exists_closing (S.ne c h); exact ⟨o, fun _ => ho⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  let o : List α → Int := fun c => Classical.choose (hcl c)
  have ho : ∀ c ∈ S.cycles, S.closing c (o c) := fun c h => Classical.choose_spec (hcl c) h
  have hm : ∀ c : List α, ∃ m : Int, c ∈ S.cycles → ¬ S.isB c → (∃ x y, S.R x y ∧ x ∈ c ∧ m = S.O.ov x y) ∧
      base S c - m - 2 * wt S.O c ≤ max (o c) (wt S.O c) := by
    intro c
    by_cases h : c ∈ S.cycles ∧ ¬ S.isB c
    · obtain ⟨o', ho', x, y, hR, hx, hle⟩ := (hc c h.1).resolve_left h.2
      have : o c = o' := S.closing_unique (ho c h.1) ho'
      refine ⟨S.O.ov x y, fun _ _ => ⟨⟨x, y, hR, hx, rfl⟩, ?_⟩⟩
      rw [this]; omega
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  let mx : List α → Int := fun c => Classical.choose (hm c)
  have hmx : ∀ c ∈ S.cycles, ¬ S.isB c → (∃ x y, S.R x y ∧ x ∈ c ∧ mx c = S.O.ov x y) ∧
      base S c - mx c - 2 * wt S.O c ≤ max (o c) (wt S.O c) := fun c h1 h2 => Classical.choose_spec (hm c) h1 h2
  have hW := S.W_le hτ
  exact S.five_halves mx o OPT (fun c h1 h2 => (hmx c h1 h2).1) hσ h1 (by omega) (h3 o ho)
    (fun c h1 h2 => S.base_B h1 h2 (ho c h1)) (fun c h1 h2 => (hmx c h1 h2).2)

end Run

section Final
variable {β : Type} [DecidableEq β]

/-- **End-to-end.** For every greedy execution on a substring-free set and every common superstring `H` there is a run `R` (greedy's
own order and an MGREEDY cover for the same edge order) with `|g|` its length, such that
(1) `W ≤ |H|`; (2) `2|g| ≤ |H| + Σ cost c`, with one cut edge per non-`B` cycle subtracted;
(3) if every cycle is `B` or has charge at most its closing overlap or weight, and the cycle-cover inequality holds, then `2|g| ≤ 5|H|`. -/
theorem greedy_end_to_end {S : List (List β)} (hsf : SubstringFree S) {g H : List β} (hg : GreedyOutput S g) (hH : IsSuperstring S H) :
    ∃ R : Run (Fin S.length), R.O = ofStrings (str S) ∧ (g.length : Int) = plen R.O R.g ∧
      tl (wt R.O) R.cycles ≤ H.length ∧
      (∀ mx : List (Fin S.length) → Int, (∀ c ∈ R.cycles, ¬ R.isB c → ∃ x y, R.R x y ∧ x ∈ c ∧ mx c = R.O.ov x y) →
        2 * (g.length : Int) ≤ H.length + tl (R.cost mx) R.cycles) ∧
      (R.CoverIneq H.length → (∀ c ∈ R.cycles, R.isB c ∨ R.chargeOK c) → 2 * g.length ≤ 5 * H.length) := by
  obtain ⟨R, hO, hlen⟩ := exists_run hsf hg
  have hin : ∀ i, str S i <:+: H := fun i => hH _ (List.getElem_mem i.isLt)
  have hord : ∀ xs : List (Fin S.length), xs.Nodup → ∃ σ : List (Fin S.length), σ.Perm xs ∧ plen R.O σ ≤ H.length := by
    intro xs hn
    rw [hO]; exact exists_order (str S) (sf_ne hsf) xs hn hin
  obtain ⟨τ, hτ, hτ'⟩ := hord R.g R.gnodup
  have hBn : R.Bs.flatten.Nodup := by
    have hpart : R.cycles.Perm (R.Bs ++ R.As) := by
      unfold Run.Bs Run.As; exact (List.filter_append_perm _ _).symm
    have := (hpart.flatten).nodup_iff.mp R.nodup
    rw [List.flatten_append, List.nodup_append] at this; exact this.1
  obtain ⟨σ, hσ, hσ'⟩ := hord R.Bs.flatten hBn
  refine ⟨R, hO, hlen, ?_, ?_, ?_⟩
  · have := R.W_le hτ; omega
  · intro mx hmx
    have := R.main mx hmx hσ; omega
  · intro h3 hc
    have := R.five_halves' H.length hσ hσ' hτ hτ' h3 hc
    omega

end Final
end SCS.FH

section Sanity
/-- The hypotheses hold for an actual execution: `abc, bbab, abbcabb` is substring-free and greedy can output 12 letters. -/
def exS : List (List Nat) := [[0, 1, 2], [1, 1, 0, 1], [0, 1, 1, 2, 0, 1, 1]]

theorem exS_sf : SCS.FH.SubstringFree exS := by
  have h : ∀ u w : List Nat, SCS.infixB u w = false → ¬ u <:+: w := by
    intro u w hb ⟨a, c, e⟩
    have : SCS.infixB u w = true := by
      simp only [SCS.infixB, List.any_eq_true, beq_iff_eq, List.mem_range]
      refine ⟨a.length, ?_, ?_⟩
      · rw [← e]; simp only [List.length_append]; omega
      · rw [← e]; simp
    rw [hb] at this; exact absurd this (by simp)
  simp only [SCS.FH.SubstringFree, exS, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    false_imp_iff, implies_true, List.Pairwise.nil, and_true]
  refine ⟨⟨⟨h _ _ (by decide), h _ _ (by decide)⟩, h _ _ (by decide), h _ _ (by decide)⟩, h _ _ (by decide), h _ _ (by decide)⟩

theorem exS_out : SCS.GreedyOutput exS [1, 1, 0, 1, 1, 2, 0, 1, 1, 0, 1, 2] :=
  SCS.runTrace_sound [(1, 2), (0, 1)] exS _ (by decide)
end Sanity

#print axioms SCS.FH.greedy_end_to_end
#print axioms exS_sf
#print axioms exS_out
