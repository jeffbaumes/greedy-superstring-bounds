import Superstring.FiveHalves.Cover
/-! # An order of the strings from a common superstring -/
namespace SCS.FH
section
variable {ι β : Type} [DecidableEq β] (s : ι → List β)

/-- `s a` occurs in `H` at position `p`. -/
def Occ (H : List β) (p : Nat) (w : List β) : Prop := p + w.length ≤ H.length ∧ w = (H.drop p).take w.length

omit [DecidableEq β] in
theorem occ_of_infix {w H : List β} (h : w <:+: H) : ∃ p, Occ H p w := by
  obtain ⟨u, v, e⟩ := h
  refine ⟨u.length, ?_, ?_⟩
  · rw [← e]; simp only [List.length_append]; omega
  · rw [← e]; simp

/-- Overlap of two occurrences. -/
theorem occ_ov {H u w : List β} {p q : Nat} (hu : Occ H p u) (hw : Occ H q w) (hpq : p ≤ q) (h1 : ¬ u <:+: w) (h2 : ¬ w <:+: u) :
    p + u.length ≤ q + ov u w := by
  by_cases hle : p + u.length ≤ q
  · omega
  -- the two ends are ordered strictly, otherwise one contains the other
  have hend : p + u.length < q + w.length := by
    refine Nat.lt_of_not_le fun hc => h2 ?_
    refine ⟨u.take (q - p), u.drop (q - p + w.length), ?_⟩
    have e : w = (u.drop (q - p)).take w.length := by
      rw [hu.2, List.drop_take, List.take_take, List.drop_drop]
      have : min w.length (u.length - (q - p)) = w.length := by omega
      rw [this, show p + (q - p) = q by omega]; exact hw.2
    have e2 : u.drop (q - p + w.length) = (u.drop (q - p)).drop w.length := by rw [List.drop_drop]
    rw [e2, List.append_assoc]
    conv => lhs; rhs; lhs; rw [e]
    rw [List.take_append_drop, List.take_append_drop]
  have hstart : p < q := by
    refine Nat.lt_of_not_le fun hc => h1 ?_
    have hpq' : p = q := by omega
    subst hpq'
    have : u = w.take u.length := by
      rw [hw.2, List.take_take]
      have : min u.length w.length = u.length := by omega
      rw [this]; exact hu.2
    rw [this]; exact (List.take_prefix _ _).isInfix
  -- the common part
  have hx : w.take (p + u.length - q) = u.drop (q - p) := by
    rw [hw.2, List.take_take]
    have m : min (p + u.length - q) w.length = p + u.length - q := by omega
    rw [m]
    conv => rhs; rw [hu.2]
    rw [List.drop_take, List.drop_drop, show p + (q - p) = q by omega, show u.length - (q - p) = p + u.length - q by omega]
  have hl : (w.take (p + u.length - q)).length = p + u.length - q := by rw [List.length_take]; omega
  have := le_ov (s := u) (t := w) (x := w.take (p + u.length - q)) (by omega) (by omega) (by omega)
    (by rw [hx]; exact List.drop_suffix _ _) (List.take_prefix _ _)
  omega

theorem path_le {H : List β} (pos : ι → Nat) (hocc : ∀ i, Occ H (pos i) (s i)) (hsf : ∀ i j, i ≠ j → ¬ s i <:+: s j) :
    ∀ (l : List ι) (i : ι), (i :: l).Nodup → (i :: l).Pairwise (fun a b => pos a ≤ pos b) →
      plen (ofStrings s) (i :: l) + pos i ≤ H.length
  | [], i, _, _ => by
    have := (hocc i).1
    simp [plen, tl, sumAdj, ofStrings]; omega
  | j :: l, i, hn, hp => by
    rw [List.nodup_cons] at hn
    rw [List.pairwise_cons] at hp
    have ih := path_le pos hocc hsf l j hn.2 hp.2
    have hij : i ≠ j := fun e => hn.1 (by simp [e])
    have o := occ_ov (hocc i) (hocc j) (hp.1 j (by simp)) (hsf i j hij) (hsf j i (Ne.symm hij))
    have e : (ofStrings s).ov i j = (ov (s i) (s j) : Int) := rfl
    have e' : (ofStrings s).len i = ((s i).length : Int) := rfl
    simp only [plen, tl, List.map_cons, List.sum_cons, sumAdj] at ih ⊢
    rw [e, e']; omega

theorem exists_order {H : List β} (hsf : ∀ i j, i ≠ j → ¬ s i <:+: s j) (xs : List ι) (hn : xs.Nodup) (hH : ∀ i, s i <:+: H) :
    ∃ σ : List ι, σ.Perm xs ∧ plen (ofStrings s) σ ≤ H.length := by
  have hc : ∀ i, ∃ p, Occ H p (s i) := fun i => occ_of_infix (hH i)
  let pos : ι → Nat := fun i => Classical.choose (hc i)
  have hpos : ∀ i, Occ H (pos i) (s i) := fun i => Classical.choose_spec (hc i)
  let le : ι → ι → Bool := fun a b => decide (pos a ≤ pos b)
  have hperm := List.mergeSort_perm xs le
  have hsort := List.pairwise_mergeSort (le := le) (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) xs
  refine ⟨xs.mergeSort le, hperm, ?_⟩
  have hn' := hperm.nodup_iff.mpr hn
  cases hl : xs.mergeSort le with
  | nil => simp [plen, tl, sumAdj]
  | cons i l =>
    rw [hl] at hsort hn'
    have := path_le s pos hpos hsf l i hn' (hsort.imp (by intro a b h; simpa [le] using h))
    omega

end
end SCS.FH
