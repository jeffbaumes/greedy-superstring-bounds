import Superstring.FiveHalves.Count
/-! # Unrolling a cycle into a periodic word; re-arranging strings of one periodic word -/
namespace SCS.FH

section Unroll
variable {ι β : Type} [DecidableEq β] (s : ι → List β) (sq : Nat → ι)

/-- Start positions. -/
def sta : Nat → Nat
  | 0 => 0
  | i + 1 => sta i + ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1))))

variable (hd : ∀ i, ov (s (sq i)) (s (sq (i + 1))) < (s (sq i)).length)
include hd

theorem sta_lt (i : Nat) : sta s sq i < sta s sq (i + 1) := by
  have := hd i; simp only [sta]; omega
theorem sta_mono {i j : Nat} (h : i ≤ j) : sta s sq i ≤ sta s sq j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge j i with h' | h'
    · have : i = j + 1 := by omega
      subst this; exact Nat.le_refl _
    · have := ih h'; have := sta_lt s sq hd j; omega
theorem exists_idx (n : Nat) : ∃ i, sta s sq i ≤ n ∧ n < sta s sq (i + 1) := by
  induction n with
  | zero => exact ⟨0, by simp [sta], by have := sta_lt s sq hd 0; simp only [sta] at this ⊢; omega⟩
  | succ n ih =>
    obtain ⟨i, h1, h2⟩ := ih
    by_cases h : n + 1 < sta s sq (i + 1)
    · exact ⟨i, by omega, h⟩
    · exact ⟨i + 1, by omega, by have := sta_lt s sq hd (i + 1); omega⟩
theorem idx_unique {n i j : Nat} (h1 : sta s sq i ≤ n) (h2 : n < sta s sq (i + 1)) (h3 : sta s sq j ≤ n) (h4 : n < sta s sq (j + 1)) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := sta_mono s sq hd (show i + 1 ≤ j by omega); omega
  · exact h
  · have := sta_mono s sq hd (show j + 1 ≤ i by omega); omega

theorem unroll {k : Nat} (hk : ∀ i, sq (i + k) = sq i) : ∃ T : Nat → β,
    (∀ i, s (sq i) = win T (sta s sq i) (s (sq i)).length) ∧ (∀ n, T (n + sta s sq k) = T n) := by
  have hne : s (sq 0) ≠ [] := by
    intro h; have := hd 0; rw [h] at this; simp at this
  obtain ⟨x0, -, -⟩ := List.exists_cons_of_ne_nil hne
  let idx : Nat → Nat := fun n => Classical.choose (exists_idx s sq hd n)
  have hidx : ∀ n, sta s sq (idx n) ≤ n ∧ n < sta s sq (idx n + 1) := fun n => Classical.choose_spec (exists_idx s sq hd n)
  let T : Nat → β := fun n => (s (sq (idx n))).getD (n - sta s sq (idx n)) x0
  have key : ∀ t i, t < (s (sq i)).length → T (sta s sq i + t) = (s (sq i)).getD t x0 := by
    intro t
    induction t using Nat.strongRecOn with
    | _ t ih =>
      intro i ht
      by_cases h : sta s sq i + t < sta s sq (i + 1)
      · have e := idx_unique s sq hd (hidx (sta s sq i + t)).1 (hidx (sta s sq i + t)).2 (by omega) h
        simp only [T, e, Nat.add_sub_cancel_left]
      · have hdi := hd i
        have hst : sta s sq (i + 1) = sta s sq i + ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1)))) := rfl
        have hr := ov_le_right (s (sq i)) (s (sq (i + 1)))
        have := ih (t - ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1))))) (by omega) (i + 1) (by omega)
        rw [show sta s sq (i + 1) + (t - ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1))))) = sta s sq i + t by omega] at this
        rw [this]
        have e := drop_eq_take (s (sq i)) (s (sq (i + 1)))
        have e1 : ((s (sq i)).drop ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1)))))[t - ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1))))]? = (s (sq i))[t]? := by
          rw [List.getElem?_drop]; congr 1; omega
        have e2 : ((s (sq (i + 1))).take (ov (s (sq i)) (s (sq (i + 1)))))[t - ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1))))]? = (s (sq (i + 1)))[t - ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1))))]? := by
          rw [List.getElem?_take]; rw [if_pos (by omega)]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← e2, ← e, e1]
  have hshift : ∀ i, sta s sq (i + k) = sta s sq i + sta s sq k := by
    intro i
    induction i with
    | zero => simp [sta]
    | succ i ih =>
      have e1 := hk i; have e2 := hk (i + 1)
      rw [show i + 1 + k = (i + k) + 1 by omega] at e2 ⊢
      simp only [sta, ih, e1, e2]; omega
  refine ⟨T, ?_, ?_⟩
  · intro i
    refine List.ext_getElem (by simp) ?_
    intro t h1 h2
    rw [win_get, key t i h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  · intro n
    obtain ⟨h1, h2⟩ := hidx n
    have hu : n - sta s sq (idx n) < (s (sq (idx n))).length := by
      have : sta s sq (idx n + 1) = sta s sq (idx n) + ((s (sq (idx n))).length - ov (s (sq (idx n))) (s (sq (idx n + 1)))) := rfl
      omega
    have e1 := key (n - sta s sq (idx n)) (idx n) hu
    have e2 := key (n - sta s sq (idx n)) (idx n + k) (by rw [hk]; exact hu)
    rw [hshift, hk] at e2
    rw [show sta s sq (idx n) + (n - sta s sq (idx n)) = n by omega] at e1
    rw [show sta s sq (idx n) + sta s sq k + (n - sta s sq (idx n)) = n + sta s sq k by omega] at e2
    rw [e1, e2]

/-- Short windows lie inside a string. -/
theorem win_in {T : Nat → β} (hT : ∀ i, s (sq i) = win T (sta s sq i) (s (sq i)).length) {m : Nat}
    (hm : ∀ i, m ≤ ov (s (sq i)) (s (sq (i + 1))) + 1) (y : Nat) : ∃ i, win T y m <:+: s (sq i) := by
  obtain ⟨i, h1, h2⟩ := exists_idx s sq hd y
  refine ⟨i, ?_⟩
  have hst : sta s sq (i + 1) = sta s sq i + ((s (sq i)).length - ov (s (sq i)) (s (sq (i + 1)))) := rfl
  have hmi := hm i; have hdi := hd i
  have e : win T y m = ((s (sq i)).drop (y - sta s sq i)).take m := by
    conv => rhs; rw [hT i]
    rw [win_drop _ _ (by omega), win_take _ _ (by omega)]
    congr 1; omega
  rw [e]
  exact ((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix

end Unroll

section Opt
variable {ι β : Type} [DecidableEq β] (s : ι → List β)

theorem chain_le {H : List β} (pos : ι → Nat) : ∀ (l : List ι) (i z : ι), (i :: l).getLast? = some z →
    (∀ x ∈ i :: l, Occ H (pos x) (s x)) → (∀ x ∈ i :: l, ∀ y ∈ i :: l, x ≠ y → ¬ s x <:+: s y) → (i :: l).Nodup →
    (i :: l).Pairwise (fun a b => pos a ≤ pos b) → plen (ofStrings s) (i :: l) + pos i ≤ pos z + (s z).length
  | [], i, z, hz, _, _, _, _ => by
    simp at hz; subst hz
    simp [plen, tl, sumAdj, ofStrings]; omega
  | j :: l, i, z, hz, ho, hsf, hn, hp => by
    rw [List.nodup_cons] at hn
    rw [List.pairwise_cons] at hp
    have ih := chain_le pos l j z (by simpa using hz) (fun x hx => ho x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hsf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) hn.2 hp.2
    have hij : i ≠ j := fun e => hn.1 (by simp [e])
    have o := occ_ov (ho i (by simp)) (ho j (by simp)) (hp.1 j (by simp)) (hsf i (by simp) j (by simp) hij) (hsf j (by simp) i (by simp) (Ne.symm hij))
    have e : (ofStrings s).ov i j = (ov (s i) (s j) : Int) := rfl
    have e' : (ofStrings s).len i = ((s i).length : Int) := rfl
    simp only [plen, tl, List.map_cons, List.sum_cons, sumAdj] at ih ⊢
    rw [e, e']; omega

omit [DecidableEq β] in
theorem len_bound : ∀ X : List ι, ∃ N, ∀ x ∈ X, (s x).length ≤ N
  | [] => ⟨0, by simp⟩
  | a :: X => by
    obtain ⟨N, h⟩ := len_bound X
    refine ⟨N + (s a).length, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := h x hx; omega

/-- Strings that all occur in one word of period `p` can be arranged in one cycle of weight at most `p`. -/
theorem arrange {X : List ι} (hX : X ≠ []) (hn : X.Nodup) (hsf : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ s x <:+: s y) {T : Nat → β} {p : Nat} (hp : 0 < p)
    (hT : ∀ n, T (n + p) = T n) (hocc : ∀ x ∈ X, ∃ a, s x = win T a (s x).length) :
    ∃ σ : List ι, σ.Perm X ∧ σ ≠ [] ∧ wt (ofStrings s) σ ≤ p := by
  have hc : ∀ x : ι, ∃ a, x ∈ X → (a < p ∧ s x = win T a (s x).length) := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨a, ha⟩ := hocc x hx
      refine ⟨a % p, fun _ => ⟨Nat.mod_lt _ hp, ?_⟩⟩
      refine ha.trans (win_ext fun t _ => ?_)
      have := per_mul hT (a % p + t) (a / p)
      rw [← this]; congr 1
      have := Nat.mod_add_div a p
      rw [Nat.mul_comm] at this; omega
    · exact ⟨0, fun h => absurd h hx⟩
  let pos : ι → Nat := fun x => Classical.choose (hc x)
  have hpos : ∀ x ∈ X, pos x < p ∧ s x = win T (pos x) (s x).length := fun x hx => Classical.choose_spec (hc x) hx
  -- a long finite word
  obtain ⟨N, hN⟩ := len_bound s X
  let HH := win T 0 (2 * p + N)
  have occ : ∀ a w, a + w.length ≤ 2 * p + N → w = win T a w.length → Occ HH a w := by
    intro a w h1 h2
    refine ⟨by simpa [HH] using h1, ?_⟩
    simp only [HH]
    rw [win_drop _ _ (by omega), win_take _ _ (by omega), Nat.zero_add]; exact h2
  let le : ι → ι → Bool := fun a b => decide (pos a ≤ pos b)
  have hperm := List.mergeSort_perm X le
  have hsort := List.pairwise_mergeSort (le := le) (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) X
  refine ⟨X.mergeSort le, hperm, ?_, ?_⟩
  · intro h; rw [h] at hperm; exact hX (by simpa using hperm.symm)
  have hmem : ∀ x, x ∈ X.mergeSort le → x ∈ X := fun x h => hperm.mem_iff.mp h
  have hn' := hperm.nodup_iff.mpr hn
  cases hl : X.mergeSort le with
  | nil => rw [hl] at hperm; exact absurd (by simpa using hperm.symm) hX
  | cons i l =>
    rw [hl] at hsort hn' hmem
    obtain ⟨l', z, hz⟩ := exists_concat (l := i :: l) (by simp)
    have hlast : (i :: l).getLast? = some z := by rw [hz]; exact List.getLast?_concat
    have hzm : z ∈ i :: l := List.mem_of_getLast? hlast
    have hiX := hmem i (by simp)
    have hzX := hmem z hzm
    have hi := hpos i hiX; have hzp := hpos z hzX
    have Ni := hN i hiX; have Nz := hN z hzX
    have ch := chain_le s pos l i z hlast (H := HH) (fun x hx => occ _ _ (by have := (hpos x (hmem x hx)).1; have := hN x (hmem x hx); omega) (hpos x (hmem x hx)).2)
      (fun x hx y hy => hsf x (hmem x hx) y (hmem y hy)) hn' (hsort.imp (by intro a b h; simpa [le] using h))
    have hend : (s z).length + pos z ≤ pos i + p + ov (s z) (s i) := by
      by_cases hzi : z = i
      · subst hzi
        by_cases hlen : (s z).length ≤ p
        · omega
        · have hx : (s z).drop p = (s z).take ((s z).length - p) := by
            conv => lhs; rw [hzp.2]
            conv => rhs; rw [hzp.2]
            simp only [win_length]
            rw [win_drop _ _ (by omega), win_take _ _ (by omega)]
            refine win_ext fun t _ => ?_
            have := hT (pos z + t); rw [← this]; congr 1; omega
          have hl1 : ((s z).take ((s z).length - p)).length = (s z).length - p := by rw [List.length_take]; omega
          have := le_ov (s := s z) (t := s z) (x := (s z).take ((s z).length - p)) (by omega) (by omega) (by omega)
            (by rw [← hx]; exact List.drop_suffix _ _) (List.take_prefix _ _)
          omega
      · have o2 : Occ HH (pos i + p) (s i) := by
          refine occ _ _ (by omega) ?_
          conv => lhs; rw [hi.2]
          refine win_ext fun t _ => ?_
          have := hT (pos i + t); rw [← this]; congr 1; omega
        have := occ_ov (occ _ _ (by omega) hzp.2) o2 (by omega) (hsf z hzX i hiX hzi) (hsf i hiX z hzX (Ne.symm hzi))
        omega
    have e : lk (ofStrings s).ov (i :: l) (i :: l) = (ov (s z) (s i) : Int) := by
      rw [lk_eq hlast (by simp : (i :: l).head? = some i)]; rfl
    simp only [wt, csum, e]
    simp only [plen] at ch
    omega

end Opt
end SCS.FH
