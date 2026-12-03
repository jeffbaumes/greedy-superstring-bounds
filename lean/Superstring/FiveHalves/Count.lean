import Superstring.FiveHalves.Rauzy
/-! # The counting lemma: `a_m + |Sub_{m-1}| ≤ |Sub_m| + 1` -/
namespace SCS.FH
section
variable {β : Type} [DecidableEq β]

/-- Distinct factors of length `m`. -/
def subw (H : List β) (m : Nat) : List (List β) := dd ((List.range (H.length + 1 - m)).map fun i => (H.drop i).take m)

theorem mem_subw {H : List β} {m : Nat} (hm : m ≤ H.length) {e : List β} : e ∈ subw H m ↔ ∃ i, i + m ≤ H.length ∧ e = (H.drop i).take m := by
  simp only [subw, dd_mem, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨i, by omega, rfl⟩

theorem subw_len {H : List β} {m : Nat} (hm : m ≤ H.length) {e : List β} (h : e ∈ subw H m) : e.length = m := by
  obtain ⟨i, hi, rfl⟩ := (mem_subw hm).mp h
  rw [List.length_take, List.length_drop]; omega

theorem subw_letters {H : List β} {m : Nat} (hm : m ≤ H.length) {e : List β} (h : e ∈ subw H m) : ∀ a ∈ e, a ∈ H := by
  obtain ⟨i, hi, rfl⟩ := (mem_subw hm).mp h
  intro a ha
  exact List.mem_of_mem_drop (List.mem_of_mem_take ha)

theorem subw_nodup (H : List β) (m : Nat) : (subw H m).Nodup := dd_nodup _

/-- A primitive periodic word. -/
structure Per (T : Nat → β) (w : Nat) : Prop where
  pos : 0 < w
  per : ∀ n, T (n + w) = T n
  prim : ∀ p, 0 < p → p < w → ¬ ∀ n, T (n + p) = T n

omit [DecidableEq β] in
theorem per_mul {T : Nat → β} {w : Nat} (h : ∀ n, T (n + w) = T n) (n k : Nat) : T (n + k * w) = T n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

omit [DecidableEq β] in
/-- Two words of period `w` that agree on `w` letters agree for ever. -/
theorem agree_ever {T T' : Nat → β} {w : Nat} (hw : 0 < w) (h : ∀ n, T (n + w) = T n) (h' : ∀ n, T' (n + w) = T' n) {x x' : Nat}
    (e : ∀ t < w, T (x + t) = T' (x' + t)) : ∀ t, T (x + t) = T' (x' + t) := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases ht : t < w
    · exact e t ht
    · have := ih (t - w) (by omega)
      have e1 := h (x + (t - w)); have e2 := h' (x' + (t - w))
      rw [show x + (t - w) + w = x + t by omega] at e1
      rw [show x' + (t - w) + w = x' + t by omega] at e2
      rw [e1, e2, this]

omit [DecidableEq β] in
/-- Windows at different rotations differ. -/
theorem Per.ne {T : Nat → β} {w : Nat} (P : Per T w) {x p m : Nat} (hm : w ≤ m) (h0 : 0 < p) (hp : p < w) : win T x m ≠ win T (x + p) m := by
  intro he
  refine P.prim p h0 hp ?_
  have h1 := win_eq_iff he
  have h2 := agree_ever P.pos P.per P.per (x := x) (x' := x + p) (fun t ht => h1 t (by omega))
  intro n
  have e1 := per_mul P.per n x
  have e2 := per_mul P.per (n + p) x
  have hle : x ≤ x * w := Nat.le_mul_of_pos_right x P.pos
  have := h2 (n + x * w - x)
  rw [show x + (n + x * w - x) = n + x * w by omega, show x + p + (n + x * w - x) = n + p + x * w by omega] at this
  rw [← e1, ← e2, this]

theorem exists_min (f : Nat → Nat) : ∃ x, ∀ y, f x ≤ f y := by
  have : ∀ n, ∀ x, f x = n → ∃ x, ∀ y, f x ≤ f y := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro x hx
      by_cases h : ∃ y, f y < f x
      · obtain ⟨y, hy⟩ := h; exact ih (f y) (by omega) y rfl
      · exact ⟨x, fun y => Nat.le_of_not_lt fun hlt => h ⟨y, hlt⟩⟩
  exact this (f 0) 0 rfl

variable {H : List β}

/-- `x` is a minimal position of `T` at length `m`. -/
def MinPos (H : List β) (T : Nat → β) (m x : Nat) : Prop := ∀ y, key H (win T x m) ≤ key H (win T y m)

theorem min_strict {T : Nat → β} {w m x : Nat} (P : Per T w) (hm : w ≤ m) (hmH : m ≤ H.length)
    (hin : ∀ y, win T y m ∈ subw H m) (hx : MinPos H T m x) {p : Nat} (h0 : 0 < p) (hp : p < w) {q : Nat} (hq : w ≤ q) (hqm : q ≤ m) :
    key H (win T x q) < key H (win T (x + p) q) := by
  have let1 : ∀ y, ∀ a ∈ win T y q, a ∈ H := by
    intro y a ha
    refine subw_letters hmH (hin y) a ?_
    rw [← win_take T y hqm] at ha
    exact List.mem_of_mem_take ha
  have hle : key H (win T x q) ≤ key H (win T (x + p) q) := by
    have h := hx (x + p)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hqm
    rw [win_add, win_add T (x + p)] at h
    exact key_take_le H (by simp) h
  refine Nat.lt_of_le_of_ne hle fun he => ?_
  exact P.ne (x := x) hq h0 hp (key_inj H (by simp) (let1 x) (let1 (x + p)) he)

/-- Minimal windows of two different cycles differ. -/
theorem min_ne {T T' : Nat → β} {p q m x x' : Nat} (P : Per T p) (P' : Per T' q) (hm : p ≤ m) (hm' : q ≤ m) (hmH : m ≤ H.length)
    (hin' : ∀ y, win T' y m ∈ subw H m) (hx' : MinPos H T' m x') (hpq : p < q) : win T x m ≠ win T' x' m := by
  intro he
  have e := win_eq_iff he
  have hz : ∀ t, t + p < m → T' (x' + t) = T' (x' + t + p) := by
    intro t ht
    have e1 := e t (by omega)
    have e2 := e (t + p) ht
    have e3 := P.per (x + t)
    rw [← e1, show x' + t + p = x' + (t + p) by omega, ← e2, show x + (t + p) = x + t + p by omega, e3]
  have hp0 := P.pos
  -- v, y, X
  have hv : win T' x' (q - p) = win T' (x' + p) (q - p) := by
    refine win_ext fun t ht => ?_
    have := hz t (by omega)
    rw [this]; congr 1; omega
  have hy : win T' (x' + q) p = win T' x' p := by
    refine win_ext fun t _ => ?_
    have := P'.per (x' + t)
    rw [← this]; congr 1; omega
  have hv2 : win T' (x' + q) (q - p) = win T' x' (q - p) := by
    refine win_ext fun t _ => ?_
    have := P'.per (x' + t)
    rw [← this]; congr 1; omega
  have d1 : win T' x' q = win T' x' (q - p) ++ win T' (x' + (q - p)) p := by
    rw [← win_add]; congr 1; omega
  have d2 : win T' x' q = win T' x' p ++ win T' x' (q - p) := by
    conv => lhs; rw [show q = p + (q - p) by omega]
    rw [win_add, ← hv]
  have r1 : win T' (x' + p) q = win T' x' (q - p) ++ win T' x' p := by
    conv => lhs; rw [show q = (q - p) + p by omega]
    rw [win_add, ← hv, show x' + p + (q - p) = x' + q by omega, hy]
  have r2 : win T' (x' + (q - p)) q = win T' (x' + (q - p)) p ++ win T' x' (q - p) := by
    have e1 : win T' (x' + (q - p)) q = win T' (x' + (q - p)) p ++ win T' (x' + (q - p) + p) (q - p) := by
      rw [← win_add]; congr 1; omega
    rw [e1, show x' + (q - p) + p = x' + q by omega, hv2]
  have s1 := min_strict P' hm' hmH hin' hx' hp0 hpq (Nat.le_refl q) hm'
  have s2 := min_strict P' hm' hmH hin' hx' (p := q - p) (by omega) (by omega) (Nat.le_refl q) hm'
  rw [d1, r1] at s1
  rw [d2, r2] at s2
  have a := key_prefix_lt H (by simp) s1
  have b := key_suffix_lt H s2
  omega

theorem count_level {J : Type} (A : List J) (hA : A.Nodup) (T : J → Nat → β) (w : J → Nat) (m : Nat) (hm1 : 1 ≤ m) (hmH : m ≤ H.length)
    (hP : ∀ j ∈ A, Per (T j) (w j)) (hw : ∀ j ∈ A, w j ≤ m) (hin : ∀ j ∈ A, ∀ y, win (T j) y m ∈ subw H m)
    (hnc : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → w i = w j → ∀ r r', ¬ ∀ t, T i (r + t) = T j (r' + t)) :
    A.length + (subw H (m - 1)).length ≤ (subw H m).length + 1 := by
  have hmin : ∀ j, ∃ x, MinPos H (T j) m x := fun j => exists_min fun x => key H (win (T j) x m)
  let pos : J → Nat := fun j => Classical.choose (hmin j)
  have hpos : ∀ j, MinPos H (T j) m (pos j) := fun j => Classical.choose_spec (hmin j)
  let b : J → List β := fun j => win (T j) (pos j) m
  let Bs := A.map b
  have hBn : Bs.Nodup := by
    rw [List.nodup_iff_pairwise_ne] at hA ⊢
    refine List.pairwise_map.mpr (hA.imp_of_mem ?_)
    intro i j hi hj hij he
    rcases Nat.lt_trichotomy (w i) (w j) with h | h | h
    · exact min_ne (hP i hi) (hP j hj) (hw i hi) (hw j hj) hmH (hin j hj) (hpos j) h he
    · refine hnc i hi j hj hij h (pos i) (pos j) ?_
      have e := win_eq_iff he
      refine agree_ever (hP i hi).pos (hP i hi).per (by rw [h]; exact (hP j hj).per) fun t ht => e t ?_
      have := hw i hi; omega
    · exact min_ne (hP j hj) (hP i hi) (hw j hj) (hw i hi) hmH (hin i hi) (hpos i) h he.symm
  have hBsub : ∀ e ∈ Bs, e ∈ subw H m := by
    intro e he; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he; exact hin j hj _
  have hcount := filter_count (subw_nodup H m) hBn hBsub
  let E' := (rem (subw H m) Bs).map fun e => (e.take (m - 1), e.drop 1)
  -- every edge has its ends connected in `E'`
  have key1 : ∀ k, ∀ e ∈ subw H m, (H.length + 1) ^ m - key H e = k → UC E' (e.take (m - 1)) (e.drop 1) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro e he hk
      by_cases hB : e ∈ Bs
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hB
        have P := hP j hj
        have up : ∀ p, 0 < p → p < w j → UC E' (win (T j) (pos j + p) (m - 1)) (win (T j) (pos j + p + 1) (m - 1)) := by
          intro p h0 hp
          have hs := min_strict P (hw j hj) hmH (hin j hj) (hpos j) h0 hp (hw j hj) (Nat.le_refl m)
          have hlt := key_lt H (win (T j) (pos j + p) m)
          rw [win_length] at hlt
          have := ih ((H.length + 1) ^ m - key H (win (T j) (pos j + p) m)) (by simp only [b] at hk; omega)
            (win (T j) (pos j + p) m) (hin j hj _) rfl
          rwa [win_take _ _ (by omega), win_drop _ _ (by omega)] at this
        have chain : ∀ p, p < w j → UC E' (win (T j) (pos j + 1) (m - 1)) (win (T j) (pos j + 1 + p) (m - 1)) := by
          intro p
          induction p with
          | zero => intro _; exact .refl _
          | succ p ihp =>
            intro hp
            have a := ihp (by omega)
            have b := up (p + 1) (by omega) hp
            rw [show pos j + (p + 1) = pos j + 1 + p by omega] at b
            exact a.trans b
        have last := chain (w j - 1) (by have := P.pos; omega)
        have hper : win (T j) (pos j + 1 + (w j - 1)) (m - 1) = win (T j) (pos j) (m - 1) := by
          refine win_ext fun t _ => ?_
          have := P.per (pos j + t)
          rw [← this]; congr 1; have := P.pos; omega
        rw [hper] at last
        show UC E' ((win (T j) (pos j) m).take (m - 1)) ((win (T j) (pos j) m).drop 1)
        rw [win_take _ _ (by omega), win_drop _ _ (by omega)]
        exact last.symm
      · refine UC.one (List.mem_map.mpr ⟨e, ?_, rfl⟩)
        exact mem_rem.mpr ⟨he, hB⟩
  have edge : ∀ e ∈ subw H m, UC E' (e.take (m - 1)) (e.drop 1) := fun e he => key1 _ e he rfl
  have hV : ∀ i, i + (m - 1) ≤ H.length → UC E' ((H.drop 0).take (m - 1)) ((H.drop i).take (m - 1)) := by
    intro i
    induction i with
    | zero => intro _; exact .refl _
    | succ i ih =>
      intro h
      have a := ih (by omega)
      have b := edge ((H.drop i).take m) ((mem_subw hmH).mpr ⟨i, by omega, rfl⟩)
      rw [List.take_take, show min (m - 1) m = m - 1 by omega, List.drop_take, List.drop_drop] at b
      exact a.trans b
  have hconn : ∀ x ∈ subw H (m - 1), ∀ y ∈ subw H (m - 1), UC E' x y := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := (mem_subw (by omega)).mp hx
    obtain ⟨j, hj, rfl⟩ := (mem_subw (by omega)).mp hy
    exact (hV i hi).symm.trans (hV j hj)
  have := connected_count (subw_nodup H (m - 1)) hconn
  have l1 : E'.length = (rem (subw H m) Bs).length := by simp [E']
  have l2 : Bs.length = A.length := by simp [Bs]
  omega

end
end SCS.FH
