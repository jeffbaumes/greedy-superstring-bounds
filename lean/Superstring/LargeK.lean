import Superstring.Runs

/-!
# Theorem C: `ρ_{2s+e} ≥ (9s+6e+1)/(4s+3e+2)` for `s ≥ 4`

Common letters `x, y, a, z` are `0, 1, 2, 3`; the private letter of block `i` is `i + 4`.

All three cycle words of a block are prefixes of the single word `T = b z^e P y P`, where
`P = x a X_{s-3}`:  `U = T` (length `2s+e`), `V = b z^e P` (length `s+e`) and
`W = b z^e P y x` (length `s+e+2`). Letters are computed by `T s e b : Nat → Nat`.
-/

namespace SCS.C
open SCS

/-- `P = x a X_{s-3}`. -/
def PL (s q : Nat) : Nat := if q = 0 then 0 else if q = 1 then 2 else (s + q) % 2

/-- The word `b z^e P y P`. -/
def T (s e b o : Nat) : Nat :=
  if o = 0 then b else if o ≤ e then 3 else if o < e + s then PL s (o - e - 1)
  else if o = e + s then 1 else PL s (o - e - s - 1)

inductive Cyc | U | V | W
  deriving DecidableEq

/-- Cycle lengths. -/
def N (s e : Nat) : Cyc → Nat
  | .U => 2 * s + e
  | .V => s + e
  | .W => s + e + 2

/-- Phase at which the base vertex of each cycle starts. -/
def ph (s e : Nat) : Cyc → Nat
  | .U => s + e + 4
  | .V => e + 2
  | .W => e + 6

/-- The word `f 0, f 1, …, f (n-1)`. -/
def word (f : Nat → Nat) (n : Nat) : List Nat := (List.range n).map f

@[simp] theorem word_length (f : Nat → Nat) (n : Nat) : (word f n).length = n := by simp [word]

theorem word_getElem? (f : Nat → Nat) (n q : Nat) :
    (word f n)[q]? = if q < n then some (f q) else none := by
  by_cases h : q < n <;> simp [word, h]

theorem word_slice (f : Nat → Nat) (n i k : Nat) (h : i + k ≤ n) :
    ((word f n).drop i).take k = word (fun q => f (i + q)) k := by
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_take, List.getElem?_drop, word_getElem?, word_getElem?]
  by_cases hq : q < k
  · simp [hq, show i + q < n by omega]
  · simp [hq]

theorem word_inj {f h : Nat → Nat} {n : Nat} (he : word f n = word h n) : ∀ q, q < n → f q = h q := by
  intro q hq
  have h1 := word_getElem? f n q
  rw [he, word_getElem?, ite_eq_left hq, ite_eq_left hq] at h1
  exact (Option.some.inj h1).symm

theorem word_congr {f h : Nat → Nat} {n : Nat} (he : ∀ q, q < n → f q = h q) : word f n = word h n := by
  unfold word
  exact List.map_congr_left fun q hq => he q (by simpa using hq)

theorem windows_word (f : Nat → Nat) (n k : Nat) (h : k ≤ n + 1) :
    windows k (word f n) = (List.range (n + 1 - k)).map fun i => word (fun q => f (i + q)) k := by
  unfold windows
  rw [word_length]
  refine List.map_congr_left fun i hi => ?_
  have : i < n + 1 - k := by simpa using hi
  exact word_slice f n i k (by omega)

theorem word_infix {f h : Nat → Nat} {n m i : Nat} (hi : i + n ≤ m)
    (he : ∀ q, q < n → f (i + q) = h q) : word h n <:+: word f m := by
  have := word_slice f m i n hi
  rw [word_congr he] at this
  rw [← this]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

/-- Letters of the closed walk of cycle `c` in the block with letter `b`. -/
def cl (s e b : Nat) (c : Cyc) (q : Nat) : Nat := T s e b ((ph s e c + q) % N s e c)

/-- The closed walk string (length `N + d`, `d = 2s+e-1`). -/
def walk (s e b : Nat) (c : Cyc) : List Nat := word (cl s e b c) (N s e c + (2 * s + e - 1))

/-- The edge of cycle `c` at phase `t` after the base. -/
def edge (s e b : Nat) (c : Cyc) (t : Nat) : List Nat :=
  word (fun q => cl s e b c (t + q)) (2 * s + e)

theorem windows_walk {s e b : Nat} (hs : 4 ≤ s) (c : Cyc) :
    windows (2 * s + e - 1 + 1) (walk s e b c) = (List.range (N s e c)).map (edge s e b c) := by
  unfold walk edge
  rw [windows_word _ _ _ (by omega),
    show N s e c + (2 * s + e - 1) + 1 - (2 * s + e - 1 + 1) = N s e c by omega,
    show 2 * s + e - 1 + 1 = 2 * s + e by omega]

/-! ### Reading an edge relative to its first private letter -/

/-- Offsets along a cycle of length `n` read so that offset 0 is at position `q0`. -/
def off (n q0 q : Nat) : Nat :=
  if q < q0 then n + q - q0 else if q - q0 < n then q - q0 else q - q0 - n

theorem exists_off {n : Nat} (u : Nat) (hn : 0 < n) :
    ∃ q0, q0 < n ∧ (u + q0) % n = 0 ∧ ∀ q, q < 2 * n → (u + q) % n = off n q0 q := by
  have hr := Nat.mod_lt u hn
  have key : ∃ q0, q0 < n ∧ (u + q0) % n = 0 := by
    by_cases h0 : u % n = 0
    · exact ⟨0, hn, by simpa using h0⟩
    · refine ⟨n - u % n, by omega, ?_⟩
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show n - u % n < n by omega),
        show u % n + (n - u % n) = n by omega, Nat.mod_self]
  obtain ⟨q0, h1, h2⟩ := key
  refine ⟨q0, h1, h2, fun q hq => ?_⟩
  unfold off
  split
  · rename_i hlt
    have : (u + q + (q0 - q)) % n = 0 := by rw [show u + q + (q0 - q) = u + q0 by omega]; exact h2
    have hm := Nat.mod_lt (u + q) hn
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show q0 - q < n by omega)] at this
    by_cases hc : (u + q) % n + (q0 - q) < n
    · rw [Nat.mod_eq_of_lt hc] at this; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  · have e1 : u + q = (u + q0) + (q - q0) := by omega
    have e2 : (u + q) % n = (q - q0) % n := by
      rw [e1, Nat.add_mod, h2, Nat.zero_add, Nat.mod_mod]
    rw [e2]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem N_bounds {s e : Nat} (hs : 4 ≤ s) (c : Cyc) :
    s + e ≤ N s e c ∧ N s e c ≤ 2 * s + e ∧ 2 * s + e ≤ 2 * N s e c ∧ 0 < N s e c := by
  cases c <;> simp only [N] <;> omega

/-- Letters of an edge, in terms of the position `q0 < N` of its first private letter. -/
theorem edge_letters {s e : Nat} (hs : 4 ≤ s) (c : Cyc) (t : Nat) :
    ∃ q0, q0 < N s e c ∧ (ph s e c + t + q0) % N s e c = 0 ∧
      ∀ b q, q < 2 * s + e → cl s e b c (t + q) = T s e b (off (N s e c) q0 q) := by
  obtain ⟨h1, h2, h3, h4⟩ := N_bounds (e := e) hs c
  obtain ⟨q0, a1, a2, a3⟩ := exists_off (ph s e c + t) h4
  refine ⟨q0, a1, a2, fun b q hq => ?_⟩
  unfold cl
  rw [← Nat.add_assoc, a3 q (by omega)]

theorem T_lt {s e b o : Nat} (ho : o ≠ 0) : T s e b o < 4 := by
  unfold T PL
  repeat' split
  all_goals omega

theorem T_zero {s e b : Nat} : T s e b 0 = b := by simp [T]

theorem T_big {s e b o : Nat} (h : 4 ≤ T s e b o) : o = 0 := by
  by_cases ho : o = 0
  · exact ho
  · have := T_lt (s := s) (e := e) (b := b) ho; omega

theorem off_self (n q0 : Nat) (hn : 0 < n) : off n q0 q0 = 0 := by unfold off; simp [hn]

theorem off_eq_zero {n q0 q : Nat} (h0 : q0 < n) (h : off n q0 q = 0) : q = q0 ∨ q = q0 + n := by
  unfold off at h
  split at h
  · omega
  · split at h <;> omega

theorem T_z {s e b o : Nat} (h1 : 1 ≤ o) (h2 : o ≤ e) : T s e b o = 3 := by
  simp [T, show o ≠ 0 by omega, h2]

theorem T_p0 {s e b o : Nat} (hs : 4 ≤ s) (h : o = e + 1) : T s e b o = 0 := by
  subst h
  simp [T, PL, show e + 1 < e + s by omega]

theorem T_p1 {s e b o : Nat} (hs : 4 ≤ s) (h : o = e + 2) : T s e b o = 2 := by
  subst h
  simp [T, PL, show e + 2 < e + s by omega]

theorem T_p {s e b o : Nat} (h1 : e + 3 ≤ o) (h2 : o < e + s) : T s e b o = (s + o + e + 1) % 2 := by
  simp only [T, PL]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

theorem T_y {s e b o : Nat} (hs : 4 ≤ s) (h : o = e + s) : T s e b o = 1 := by
  simp only [T]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

theorem T_q0 {s e b o : Nat} (h : o = e + s + 1) : T s e b o = 0 := by
  simp only [T, PL]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem T_q1 {s e b o : Nat} (h : o = e + s + 2) : T s e b o = 2 := by
  simp only [T, PL]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]

theorem T_q {s e b o : Nat} (h : e + s + 3 ≤ o) : T s e b o = (o + e + 1) % 2 := by
  simp only [T, PL]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

/-- All values of `T`, as one statement `omega` can use. -/
theorem T_cases {s e b : Nat} (hs : 4 ≤ s) (o : Nat) :
    (o = 0 ∧ T s e b o = b) ∨ (1 ≤ o ∧ o ≤ e ∧ T s e b o = 3) ∨ (o = e + 1 ∧ T s e b o = 0) ∨
    (o = e + 2 ∧ T s e b o = 2) ∨
    (e + 3 ≤ o ∧ o < e + s ∧ T s e b o = (s + o + e + 1) % 2) ∨
    (o = e + s ∧ T s e b o = 1) ∨ (o = e + s + 1 ∧ T s e b o = 0) ∨
    (o = e + s + 2 ∧ T s e b o = 2) ∨ (e + s + 3 ≤ o ∧ T s e b o = (o + e + 1) % 2) := by
  by_cases h0 : o = 0
  · exact Or.inl ⟨h0, h0 ▸ T_zero⟩
  by_cases h1 : o ≤ e
  · exact .inr (.inl ⟨by omega, h1, T_z (by omega) h1⟩)
  by_cases h2 : o = e + 1
  · exact .inr (.inr (.inl ⟨h2, T_p0 hs h2⟩))
  by_cases h3 : o = e + 2
  · exact .inr (.inr (.inr (.inl ⟨h3, T_p1 hs h3⟩)))
  by_cases h4 : o < e + s
  · exact .inr (.inr (.inr (.inr (.inl ⟨by omega, h4, T_p (by omega) h4⟩))))
  by_cases h5 : o = e + s
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h5, T_y hs h5⟩)))))
  by_cases h6 : o = e + s + 1
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h6, T_q0 h6⟩))))))
  by_cases h7 : o = e + s + 2
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h7, T_q1 h7⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, T_q (by omega)⟩)))))))

theorem off_add {n q0 r : Nat} (h : r < n) : off n q0 (q0 + r) = r := by
  unfold off
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega

theorem off_sub {n q0 l : Nat} (h0 : q0 < n) (h1 : 1 ≤ l) (h2 : l ≤ q0) :
    off n q0 (q0 - l) = n - l := by
  unfold off
  rw [ite_eq_left (by omega)]; omega

theorem off_wrap {n q0 r : Nat} (h : n ≤ r) : off n q0 (q0 + r) = r - n := by
  unfold off
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega

theorem sep_UV {s e b q0 : Nat} (hs : 4 ≤ s) (hb : 4 ≤ b) (h0 : q0 < s + e)
    (h : ∀ q, q < 2 * s + e → T s e b (off (2 * s + e) q0 q) = T s e b (off (s + e) q0 q)) : False := by
  by_cases hq : q0 < s
  · have := h (q0 + (s + e)) (by omega)
    rw [off_add (by omega), off_wrap (by omega), T_y hs (by omega), Nat.sub_self, T_zero] at this
    omega
  · have := h (q0 - s) (by omega)
    rw [off_sub (by omega) (by omega) (by omega), off_sub (by omega) (by omega) (by omega),
      T_y hs (by omega)] at this
    have := T_cases (b := b) (e := e) hs (s + e - s)
    omega

theorem sep_UW {s e b q0 : Nat} (hs : 4 ≤ s) (hb : 4 ≤ b) (h0 : q0 < s + e + 2)
    (h : ∀ q, q < 2 * s + e → T s e b (off (2 * s + e) q0 q) = T s e b (off (s + e + 2) q0 q)) :
    False := by
  by_cases hq : q0 + 2 < s
  · have := h (q0 + (s + e + 2)) (by omega)
    rw [off_add (by omega), off_wrap (by omega), T_q1 (by omega), Nat.sub_self, T_zero] at this
    omega
  · have := h (q0 - (s - 2)) (by omega)
    rw [off_sub (by omega) (by omega) (by omega), off_sub (by omega) (by omega) (by omega),
      T_q1 (by omega)] at this
    have := T_cases (b := b) (e := e) hs (s + e + 2 - (s - 2))
    omega

theorem sep_VW {s e b q0 : Nat} (hs : 4 ≤ s) (hb : 4 ≤ b) (h0 : q0 < s + e)
    (h : ∀ q, q < 2 * s + e → T s e b (off (s + e) q0 q) = T s e b (off (s + e + 2) q0 q)) :
    False := by
  by_cases hq : q0 < s
  · have := h (q0 + (s + e)) (by omega)
    rw [off_wrap (by omega), off_add (by omega), Nat.sub_self, T_zero, T_y hs (by omega)] at this
    omega
  · have := h (q0 - (s - 2)) (by omega)
    rw [off_sub (by omega) (by omega) (by omega), off_sub (by omega) (by omega) (by omega),
      T_p1 hs (by omega)] at this
    have := T_cases (b := b) (e := e) hs (s + e + 2 - (s - 2))
    omega

/-- The three cycles of a block share no edge. -/
theorem sep {s e b q0 : Nat} (hs : 4 ≤ s) (hb : 4 ≤ b) (c c' : Cyc)
    (h0 : q0 < N s e c) (h0' : q0 < N s e c')
    (h : ∀ q, q < 2 * s + e → T s e b (off (N s e c) q0 q) = T s e b (off (N s e c') q0 q)) :
    c = c' := by
  cases c <;> cases c' <;> first | rfl | skip
  all_goals simp only [N] at h0 h0' h
  · exact (sep_UV hs hb h0' h).elim
  · exact (sep_UW hs hb h0' h).elim
  · exact (sep_UV hs hb h0 fun q hq => (h q hq).symm).elim
  · exact (sep_VW hs hb h0 h).elim
  · exact (sep_UW hs hb h0 fun q hq => (h q hq).symm).elim
  · exact (sep_VW hs hb h0' fun q hq => (h q hq).symm).elim

theorem edge_inj {s e b b' t t' : Nat} {c c' : Cyc} (hs : 4 ≤ s) (hb : 4 ≤ b) (hb' : 4 ≤ b')
    (ht : t < N s e c) (ht' : t' < N s e c') (h : edge s e b c t = edge s e b' c' t') :
    b = b' ∧ c = c' ∧ t = t' := by
  obtain ⟨q0, a1, a2, a3⟩ := edge_letters (e := e) hs c t
  obtain ⟨q1, b1, b2, b3⟩ := edge_letters (e := e) hs c' t'
  obtain ⟨n1, n2, n3, n4⟩ := N_bounds (e := e) hs c
  obtain ⟨m1, m2, m3, m4⟩ := N_bounds (e := e) hs c'
  have hw := word_inj h
  have hT : ∀ q, q < 2 * s + e → T s e b (off (N s e c) q0 q) = T s e b' (off (N s e c') q1 q) := by
    intro q hq
    rw [← a3 b q hq, ← b3 b' q hq]; exact hw q hq
  -- first private letters agree
  have h0 := hT q0 (by omega)
  rw [off_self _ _ n4, T_zero] at h0
  have z0 := T_big (by rw [← h0]; exact hb)
  have h1 := hT q1 (by omega)
  rw [off_self _ _ m4, T_zero] at h1
  have z1 := T_big (by rw [h1]; exact hb')
  have hq : q0 = q1 := by
    rcases off_eq_zero b1 z0 with h | h <;> rcases off_eq_zero a1 z1 with h' | h' <;> omega
  subst hq
  rw [z0, T_zero] at h0
  subst h0
  have hc := sep hs hb c c' a1 b1 hT
  subst hc
  refine ⟨rfl, rfl, ?_⟩
  -- same phase
  have hd : ∀ p a b' n : Nat, a < n → b' < n → a ≤ b' → (p + a) % n = 0 → (p + b') % n = 0 → a = b' := by
    intro p a b' n ha hb' hab h1 h2
    rw [show p + b' = (p + a) + (b' - a) by omega, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega)] at h2
    omega
  rw [show ph s e c + t + q0 = (ph s e c + q0) + t by omega] at a2
  rw [show ph s e c + t' + q0 = (ph s e c + q0) + t' by omega] at b2
  rcases Nat.le_total t t' with hle | hle
  · exact hd _ _ _ _ ht ht' hle a2 b2
  · exact (hd _ _ _ _ ht' ht hle b2 a2).symm

/-! ### Bases and their overlaps -/

/-- Letters of the base vertex of cycle `c`, read without `%`. -/
def bs (s e b : Nat) : Cyc → Nat → Nat
  | .U, q => if q < s - 4 then T s e b (s + e + 4 + q) else T s e b (q - (s - 4))
  | .V, q => if q < s - 2 then T s e b (e + 2 + q) else
      if q = 2 * s + e - 2 then b else T s e b (q - (s - 2))
  | .W, q => if q < s - 4 then T s e b (e + 6 + q) else
      if q = 2 * s + e - 2 then b else T s e b (q - (s - 4))

theorem mod_one {n x : Nat} (h1 : n ≤ x) (h2 : x < 2 * n) : x % n = x - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem cl_eq_bs {s e b : Nat} (hs : 4 ≤ s) (c : Cyc) {q : Nat} (hq : q < 2 * s + e - 1) :
    cl s e b c q = bs s e b c q := by
  cases c <;> simp only [cl, bs, ph, N]
  · split
    · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [mod_one (by omega) (by omega)]; congr 1; omega
  · split
    · rw [Nat.mod_eq_of_lt (by omega)]
    · split
      · rw [show e + 2 + q = 2 * (s + e) by omega, Nat.mul_mod_left, T_zero]
      · rw [mod_one (by omega) (by omega)]; congr 1; omega
  · split
    · rw [Nat.mod_eq_of_lt (by omega)]
    · split
      · rw [show e + 6 + q = 2 * (s + e + 2) by omega, Nat.mul_mod_left, T_zero]
      · rw [mod_one (by omega) (by omega)]; congr 1; omega

/-- Letters of `U'`. -/
theorem bU_cases {s e b : Nat} (hs : 4 ≤ s) (q : Nat) (_hq : q < 2 * s + e - 1) :
    (q = s - 4 ∧ bs s e b .U q = b) ∨
    (bs s e b .U q < 4 ∧ q ≠ s - 4 ∧ (bs s e b .U q = 2 ↔ q = s - 2 + e ∨ q = 2 * s + e - 2) ∧
      (q < s - 4 → bs s e b .U q = (s + q + 1) % 2)) := by
  simp only [bs]
  split
  · have := T_cases (b := b) (e := e) hs (s + e + 4 + q); omega
  · have := T_cases (b := b) (e := e) hs (q - (s - 4)); omega

/-- Letters of `V'`. -/
theorem bV_cases {s e b : Nat} (hs : 4 ≤ s) (q : Nat) (hq : q < 2 * s + e - 1) :
    ((q = s - 2 ∨ q = 2 * s + e - 2) ∧ bs s e b .V q = b) ∨
    (bs s e b .V q < 4 ∧ q ≠ s - 2 ∧ q ≠ 2 * s + e - 2 ∧
      (bs s e b .V q = 2 ↔ q = 0 ∨ q = s + e) ∧
      (s + e + 1 ≤ q → bs s e b .V q = (e + q + 1) % 2)) := by
  simp only [bs]
  split
  · have := T_cases (b := b) (e := e) hs (e + 2 + q); omega
  · split
    · omega
    · have := T_cases (b := b) (e := e) hs (q - (s - 2)); omega

/-- Letters of `W'`. -/
theorem bW_cases {s e b : Nat} (hs : 4 ≤ s) (q : Nat) (hq : q < 2 * s + e - 1) :
    ((q = s - 4 ∨ q = 2 * s + e - 2) ∧ bs s e b .W q = b) ∨
    (bs s e b .W q < 4 ∧ q ≠ s - 4 ∧ q ≠ 2 * s + e - 2 ∧
      (bs s e b .W q = 2 ↔ q = s - 2 + e) ∧
      (q < s - 4 → bs s e b .W q = (s + q + 1) % 2) ∧
      (s + e - 1 ≤ q → bs s e b .W q = (e + q + 1) % 2)) := by
  simp only [bs]
  split
  · have := T_cases (b := b) (e := e) hs (e + 6 + q); omega
  · split
    · omega
    · have := T_cases (b := b) (e := e) hs (q - (s - 4)); omega

theorem bU_two {s e b : Nat} (hs : 4 ≤ s) (hb : 4 ≤ b) {q : Nat} (hq : q < 2 * s + e - 1)
    (h : bs s e b .U q = 2) : q = s - 2 + e ∨ q = 2 * s + e - 2 := by
  rcases bU_cases (b := b) hs q hq with h1 | h1
  · omega
  · exact h1.2.2.1.1 h

theorem bU_big {s e b : Nat} (hs : 4 ≤ s) {q : Nat} (hq : q < 2 * s + e - 1)
    (h : 4 ≤ bs s e b .U q) : q = s - 4 ∧ bs s e b .U q = b := by
  rcases bU_cases (b := b) hs q hq with h1 | h1
  · exact h1
  · omega

theorem bV_two {s e b : Nat} (hs : 4 ≤ s) (hb : 4 ≤ b) {q : Nat} (hq : q < 2 * s + e - 1)
    (h : bs s e b .V q = 2) : q = 0 ∨ q = s + e := by
  rcases bV_cases (b := b) hs q hq with h1 | h1
  · omega
  · exact h1.2.2.2.1.1 h

theorem bV_big {s e b : Nat} (hs : 4 ≤ s) {q : Nat} (hq : q < 2 * s + e - 1)
    (h : 4 ≤ bs s e b .V q) : (q = s - 2 ∨ q = 2 * s + e - 2) ∧ bs s e b .V q = b := by
  rcases bV_cases (b := b) hs q hq with h1 | h1
  · exact h1
  · omega

theorem bW_two {s e b : Nat} (hs : 4 ≤ s) (hb : 4 ≤ b) {q : Nat} (hq : q < 2 * s + e - 1)
    (h : bs s e b .W q = 2) : q = s - 2 + e := by
  rcases bW_cases (b := b) hs q hq with h1 | h1
  · omega
  · exact h1.2.2.2.1.1 h

theorem bW_big {s e b : Nat} (hs : 4 ≤ s) {q : Nat} (hq : q < 2 * s + e - 1)
    (h : 4 ≤ bs s e b .W q) : (q = s - 4 ∨ q = 2 * s + e - 2) ∧ bs s e b .W q = b := by
  rcases bW_cases (b := b) hs q hq with h1 | h1
  · exact h1
  · omega

theorem bU_last {s e b : Nat} (hs : 4 ≤ s) : bs s e b .U (2 * s + e - 2) = 2 := by
  rcases bU_cases (b := b) (e := e) hs (2 * s + e - 2) (by omega) with h1 | h1
  · omega
  · exact h1.2.2.1.2 (.inr rfl)

theorem bV_last {s e b : Nat} (hs : 4 ≤ s) : bs s e b .V (2 * s + e - 2) = b := by
  simp only [bs]; rw [ite_eq_right (by omega)]; simp

theorem bW_last {s e b : Nat} (hs : 4 ≤ s) : bs s e b .W (2 * s + e - 2) = b := by
  simp only [bs]; rw [ite_eq_right (by omega)]; simp

theorem bU_b {s e b : Nat} (_hs : 4 ≤ s) : bs s e b .U (s - 4) = b := by
  simp only [bs]; rw [ite_eq_right (by omega), Nat.sub_self, T_zero]

theorem bV_b {s e b : Nat} (_hs : 4 ≤ s) : bs s e b .V (s - 2) = b := by
  simp only [bs]; rw [ite_eq_right (by omega)]
  split
  · rfl
  · rw [Nat.sub_self, T_zero]

theorem bW_b {s e b : Nat} (hs : 4 ≤ s) : bs s e b .W (s - 4) = b := by
  simp only [bs]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_self, T_zero]

theorem bV_zero {s e b : Nat} (hs : 4 ≤ s) : bs s e b .V 0 = 2 := by
  rcases bV_cases (b := b) (e := e) hs 0 (by omega) with h1 | h1
  · omega
  · exact h1.2.2.2.1.2 (.inl rfl)

/-- The base-overlap table (§3.3 of PROOFS.md): an overlap of length `l` between two bases is one of
the listed ones, or a self-overlap. -/
theorem table {s e b b' l : Nat} (hs : 4 ≤ s) (hb : 4 ≤ b) (hb' : 4 ≤ b') (c c' : Cyc)
    (hl : 1 ≤ l) (hl' : l ≤ 2 * s + e - 1)
    (h : ∀ q, q < l → bs s e b c (2 * s + e - 1 - l + q) = bs s e b' c' q) :
    (c = c' ∧ b = b') ∨ (c = .U ∧ c' = .V ∧ l = 1) ∨
    (b = b' ∧ l = s - 3 ∧ ((c = .V ∧ c' = .U) ∨ (c = .V ∧ c' = .W) ∨ (c = .W ∧ c' = .U))) := by
  have h1 := h (l - 1) (by omega)
  rw [show 2 * s + e - 1 - l + (l - 1) = 2 * s + e - 2 by omega] at h1
  have hl1 : l - 1 < 2 * s + e - 1 := by omega
  cases c <;> cases c'
  · left
    rw [bU_last hs] at h1
    have h2 := h (s - 4) (by have := bU_two hs hb' hl1 h1.symm; omega)
    rw [bU_b hs] at h2
    have := bU_big (b := b) (q := 2 * s + e - 1 - l + (s - 4)) hs (by have := bU_two hs hb' hl1 h1.symm; omega) (by rw [h2]; exact hb')
    exact ⟨rfl, by rw [← h2]; exact this.2.symm⟩
  · right; left
    rw [bU_last hs] at h1
    rcases bV_two hs hb' hl1 h1.symm with h3 | h3
    · exact ⟨rfl, rfl, by omega⟩
    · exfalso
      have h2 := h (s - 2) (by omega)
      rw [bV_b hs] at h2
      have := bU_big (b := b) (q := 2 * s + e - 1 - l + (s - 2)) hs (by omega) (by rw [h2]; exact hb')
      omega
  · exfalso
    rw [bU_last hs] at h1
    have h3 := bW_two hs hb' hl1 h1.symm
    have h2 := h (s - 4) (by omega)
    rw [bW_b hs] at h2
    have := bU_big (b := b) (q := 2 * s + e - 1 - l + (s - 4)) hs (by omega) (by rw [h2]; exact hb')
    omega
  · right; right
    rw [bV_last hs] at h1
    obtain ⟨h3, h4⟩ := bU_big (b := b') hs hl1 (by rw [← h1]; exact hb)
    exact ⟨by rw [h1]; exact h4, by omega, .inl ⟨rfl, rfl⟩⟩
  · left
    rw [bV_last hs] at h1
    obtain ⟨h3, h4⟩ := bV_big (b := b') hs hl1 (by rw [← h1]; exact hb)
    exact ⟨rfl, by rw [h1]; exact h4⟩
  · right; right
    rw [bV_last hs] at h1
    obtain ⟨h3, h4⟩ := bW_big (b := b') hs hl1 (by rw [← h1]; exact hb)
    rcases h3 with h3 | h3
    · exact ⟨by rw [h1]; exact h4, by omega, .inr (.inl ⟨rfl, rfl⟩)⟩
    · exfalso
      have h2 := h 0 (by omega)
      rw [show 2 * s + e - 1 - l + 0 = 0 by omega, bV_zero hs] at h2
      have := bW_two hs hb' (by omega) h2.symm
      omega
  · right; right
    rw [bW_last hs] at h1
    obtain ⟨h3, h4⟩ := bU_big (b := b') hs hl1 (by rw [← h1]; exact hb)
    exact ⟨by rw [h1]; exact h4, by omega, .inr (.inr ⟨rfl, rfl⟩)⟩
  · exfalso
    rw [bW_last hs] at h1
    obtain ⟨h3, h4⟩ := bV_big (b := b') hs hl1 (by rw [← h1]; exact hb)
    have h2 := h 0 (by omega)
    rw [bV_zero hs] at h2
    have := bW_two hs hb (by omega) h2
    omega
  · left
    rw [bW_last hs] at h1
    obtain ⟨h3, h4⟩ := bW_big (b := b') hs hl1 (by rw [← h1]; exact hb)
    exact ⟨rfl, by rw [h1]; exact h4⟩

/-! ### End bases of merged strings -/

/-- `X` starts with the base read by `f` and ends with the base read by `g`. -/
structure Ends (d : Nat) (X : List Nat) (f g : Nat → Nat) : Prop where
  le : d < X.length
  first : ∀ q, q < d → X[q]? = some (f q)
  last : ∀ q, q < d → X[X.length - d + q]? = some (g q)

theorem Ends.match {d l : Nat} {X Y : List Nat} {f g f' g' : Nat → Nat} (hX : Ends d X f g)
    (hY : Ends d Y f' g') (hl : l ≤ d) (h : X.drop (X.length - l) = Y.take l) :
    ∀ q, q < l → g (d - l + q) = f' q := by
  intro q hq
  have h1 := congrArg (fun z => z[q]?) h
  simp only [List.getElem?_drop, List.getElem?_take, hq, ite_true] at h1
  have hd := hX.le
  rw [hY.first q (by omega), show X.length - l + q = X.length - d + (d - l + q) by omega,
    hX.last _ (by omega)] at h1
  exact Option.some.inj h1

theorem Ends.shared {d l : Nat} {X Y : List Nat} {f g f' g' : Nat → Nat} (hX : Ends d X f g)
    (hY : Ends d Y f' g') (hl : l ≤ d) (h : ∀ q, q < l → g (d - l + q) = f' q) :
    Shared l X Y := by
  have hd := hX.le
  have hd' := hY.le
  refine ⟨by omega, by omega, ?_⟩
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_drop, List.getElem?_take]
  by_cases hq : q < l
  · rw [ite_eq_left hq, hY.first q (by omega),
      show X.length - l + q = X.length - d + (d - l + q) by omega, hX.last _ (by omega), h q hq]
  · rw [ite_eq_right hq]
    exact List.getElem?_eq_none (by omega)

theorem Ends.noMatch {d m m' : Nat} {X Y : List Nat} {f g f' g' : Nat → Nat} (hX : Ends d X f g)
    (hY : Ends d Y f' g') (hm' : m' ≤ d)
    (h : ∀ l, 1 ≤ l → l ≤ d → (∀ q, q < l → g (d - l + q) = f' q) → l ≤ m) : NoMatch m m' X Y := by
  intro l h1 h2 _ _ he
  have := h l (by omega) (by omega) (hX.match hY (by omega) he)
  omega

theorem Ends.join {d m : Nat} {X Y : List Nat} {f g f' g' : Nat → Nat} (hX : Ends d X f g)
    (hY : Ends d Y f' g') (hsh : Shared m X Y) : Ends d (X ++ Y.drop m) f g' := by
  have hd := hX.le
  have hd' := hY.le
  obtain ⟨s1, s2, s3⟩ := hsh
  have he : X ++ Y.drop m = X.take (X.length - m) ++ Y := by
    calc X ++ Y.drop m = (X.take (X.length - m) ++ X.drop (X.length - m)) ++ Y.drop m := by
          rw [List.take_append_drop]
      _ = X.take (X.length - m) ++ Y := by
          rw [s3, List.append_assoc, List.take_append_drop]
  refine ⟨by rw [List.length_append]; omega, fun q hq => ?_, fun q hq => ?_⟩
  · rw [List.getElem?_append_left (by omega)]; exact hX.first q hq
  · rw [he, List.length_append, List.length_take,
      List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take,
      show min (X.length - m) X.length + Y.length - d + q - min (X.length - m) X.length
        = Y.length - d + q by omega]
    exact hY.last q hq

theorem walk_length {s e b : Nat} (c : Cyc) :
    (walk s e b c).length = N s e c + (2 * s + e - 1) := by simp [walk]

theorem walk_ends {s e b : Nat} (hs : 4 ≤ s) (c : Cyc) :
    Ends (2 * s + e - 1) (walk s e b c) (bs s e b c) (bs s e b c) := by
  have hN := N_bounds (e := e) hs c
  refine ⟨by rw [walk_length]; omega, fun q hq => ?_, fun q hq => ?_⟩
  · rw [walk, word_getElem?, ite_eq_left (by omega), cl_eq_bs hs c hq]
  · rw [walk_length, walk, word_getElem?, ite_eq_left (by omega),
      ← cl_eq_bs hs c hq, show N s e c + (2 * s + e - 1) - (2 * s + e - 1) + q = N s e c + q by omega]
    simp only [cl]
    rw [show ph s e c + (N s e c + q) = ph s e c + q + N s e c by omega, Nat.add_mod_right]

/-- `V'` ends with the first `s - 3` letters of `U'`. -/
theorem vu_match {s e b : Nat} (hs : 4 ≤ s) : ∀ q, q < s - 3 →
    bs s e b .V (2 * s + e - 1 - (s - 3) + q) = bs s e b .U q := by
  intro q hq
  by_cases h : q = s - 4
  · rw [h, bU_b hs, show 2 * s + e - 1 - (s - 3) + (s - 4) = 2 * s + e - 2 by omega, bV_last hs]
  · simp only [bs]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      T_p (by omega) (by omega), T_q (by omega)]
    omega

/-- `U'` ends with the first letter of every `V'`. -/
theorem uv_match {s e b b' : Nat} (hs : 4 ≤ s) : ∀ q, q < 1 →
    bs s e b .U (2 * s + e - 1 - 1 + q) = bs s e b' .V q := by
  intro q hq
  rw [show q = 0 by omega, bV_zero hs, show 2 * s + e - 1 - 1 + 0 = 2 * s + e - 2 by omega,
    bU_last hs]

/-! ### The short superstring -/

/-- Offsets in `hub · V · W · U`. -/
def og (s e q : Nat) : Nat :=
  if q < 2 * s + e - 1 then q + 1
  else if q < (2 * s + e - 1) + (s + e) then q - (2 * s + e - 1)
  else if q < (2 * s + e - 1) + (2 * (s + e) + 2) then q - (2 * s + e - 1) - (s + e)
  else q - (2 * s + e - 1) - (2 * (s + e) + 2)

theorem og_hub {s e q : Nat} (h : q < 2 * s + e - 1) : og s e q = q + 1 := by
  simp [og, h]

theorem og_V {s e r : Nat} (h : r < s + e) : og s e ((2 * s + e - 1) + r) = r := by
  unfold og
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega

theorem og_W {s e r : Nat} (h : r < s + e + 2) :
    og s e ((2 * s + e - 1) + (s + e) + r) = r := by
  unfold og
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega

theorem og_U {s e r : Nat} : og s e ((2 * s + e - 1) + (2 * (s + e) + 2) + r) = r := by
  unfold og
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- `P` occurs twice in `T`. -/
theorem T_shift {s e b o : Nat} (hs : 4 ≤ s) (h1 : e + 1 ≤ o) (h2 : o < e + s) :
    T s e b (o + s) = T s e b o := by
  have h3 := T_cases (b := b) (e := e) hs o
  by_cases c1 : o = e + 1
  · rw [T_p0 hs c1, T_q0 (by omega)]
  by_cases c2 : o = e + 2
  · rw [T_p1 hs c2, T_q1 (by omega)]
  · rw [T_p (by omega) h2, T_q (by omega)]; omega

/-- The alternating tail of `P y x` continues the tail of `P`. -/
theorem T_two {s e b o : Nat} (hs : 4 ≤ s) (h1 : e + 3 ≤ o) (h2 : o < e + s) :
    T s e b (o + 2) = T s e b o := by
  rw [T_p h1 h2]
  by_cases c1 : o + 2 < e + s
  · rw [T_p (by omega) c1]; omega
  by_cases c2 : o + 2 = e + s
  · rw [T_y hs c2]; omega
  · rw [T_q0 (by omega)]; omega

/-- Every edge of the block occurs in `hub · V · W · U`. -/
theorem edge_in_tour {s e b q0 : Nat} (hs : 4 ≤ s) (c : Cyc) (h0 : q0 < N s e c) :
    ∃ i, i + (2 * s + e) ≤ (2 * s + e - 1) + (4 * s + 3 * e + 2) ∧
      ∀ q, q < 2 * s + e → T s e b (og s e (i + q)) = T s e b (off (N s e c) q0 q) := by
  -- split a position into "before", "at or after" the first private letter
  have split : ∀ (n i : Nat), n = N s e c →
      (∀ l, 1 ≤ l → l ≤ q0 → T s e b (og s e (i + (q0 - l))) = T s e b (n - l)) →
      (∀ r, q0 + r < 2 * s + e → T s e b (og s e (i + (q0 + r)))
        = T s e b (if r < n then r else r - n)) →
      ∀ q, q < 2 * s + e → T s e b (og s e (i + q)) = T s e b (off (N s e c) q0 q) := by
    intro n i hn hl hr q hq
    subst hn
    by_cases hc : q < q0
    · have := hl (q0 - q) (by omega) (by omega)
      rw [show q0 - (q0 - q) = q by omega] at this
      rw [this]; unfold off; rw [ite_eq_left hc]; congr 1; omega
    · have := hr (q - q0) (by omega)
      rw [show q0 + (q - q0) = q by omega] at this
      rw [this]; unfold off; rw [ite_eq_right hc]
  cases c <;> simp only [N] at h0
  · -- U
    by_cases c1 : s ≤ q0
    · refine ⟨2 * s + e - 1 - q0, by omega, split (2 * s + e) _ rfl (fun l h1 h2 => ?_) (fun r h1 => ?_)⟩
      · rw [og_hub (by omega)]; congr 1; omega
      · rw [show 2 * s + e - 1 - q0 + (q0 + r) = (2 * s + e - 1) + r by omega, og_V (by omega),
          ite_eq_left (by omega)]
    · by_cases c2 : s - 2 ≤ q0
      · refine ⟨(2 * s + e - 1) + (s + e) - q0, by omega,
          split (2 * s + e) _ rfl (fun l h1 h2 => ?_) (fun r h1 => ?_)⟩
        · rw [show (2 * s + e - 1) + (s + e) - q0 + (q0 - l) = (2 * s + e - 1) + (s + e - l) by omega,
            og_V (by omega), show 2 * s + e - l = (s + e - l) + s by omega,
            T_shift hs (by omega) (by omega)]
        · rw [show (2 * s + e - 1) + (s + e) - q0 + (q0 + r) = (2 * s + e - 1) + (s + e) + r by omega,
            og_W (by omega), ite_eq_left (by omega)]
      · refine ⟨(2 * s + e - 1) + (2 * (s + e) + 2) - q0, by omega,
          split (2 * s + e) _ rfl (fun l h1 h2 => ?_) (fun r h1 => ?_)⟩
        · rw [show (2 * s + e - 1) + (2 * (s + e) + 2) - q0 + (q0 - l)
              = (2 * s + e - 1) + (s + e) + (s + e + 2 - l) by omega,
            og_W (by omega), show 2 * s + e - l = (s + e - l) + s by omega,
            T_shift hs (by omega) (by omega), show s + e + 2 - l = (s + e - l) + 2 by omega,
            T_two hs (by omega) (by omega)]
        · rw [show (2 * s + e - 1) + (2 * (s + e) + 2) - q0 + (q0 + r)
              = (2 * s + e - 1) + (2 * (s + e) + 2) + r by omega,
            og_U, ite_eq_left (by omega)]
  · -- V
    by_cases c1 : q0 < s
    · refine ⟨2 * s + e - 1 - q0, by omega, split (s + e) _ rfl (fun l h1 h2 => ?_) (fun r h1 => ?_)⟩
      · rw [show 2 * s + e - 1 - q0 + (q0 - l) = 2 * s + e - 1 - l by omega, og_hub (by omega),
          show 2 * s + e - 1 - l + 1 = (s + e - l) + s by omega, T_shift hs (by omega) (by omega)]
      · by_cases hr : r < s + e
        · rw [show 2 * s + e - 1 - q0 + (q0 + r) = (2 * s + e - 1) + r by omega, og_V hr,
            ite_eq_left hr]
        · rw [show 2 * s + e - 1 - q0 + (q0 + r) = (2 * s + e - 1) + (s + e) + (r - (s + e)) by omega,
            og_W (by omega), ite_eq_right hr]
    · refine ⟨(2 * s + e - 1) + (s + e) - q0, by omega,
        split (s + e) _ rfl (fun l h1 h2 => ?_) (fun r h1 => ?_)⟩
      · rw [show (2 * s + e - 1) + (s + e) - q0 + (q0 - l) = (2 * s + e - 1) + (s + e - l) by omega,
          og_V (by omega)]
      · rw [show (2 * s + e - 1) + (s + e) - q0 + (q0 + r) = (2 * s + e - 1) + (s + e) + r by omega,
          og_W (by omega), ite_eq_left (by omega)]
  · -- W
    by_cases c1 : q0 < s - 2
    · refine ⟨(2 * s + e - 1) + (s + e) - q0, by omega,
        split (s + e + 2) _ rfl (fun l h1 h2 => ?_) (fun r h1 => ?_)⟩
      · rw [show (2 * s + e - 1) + (s + e) - q0 + (q0 - l) = (2 * s + e - 1) + (s + e - l) by omega,
          og_V (by omega), show s + e + 2 - l = (s + e - l) + 2 by omega,
          T_two hs (by omega) (by omega)]
      · by_cases hr : r < s + e + 2
        · rw [show (2 * s + e - 1) + (s + e) - q0 + (q0 + r) = (2 * s + e - 1) + (s + e) + r by omega,
            og_W hr, ite_eq_left hr]
        · rw [show (2 * s + e - 1) + (s + e) - q0 + (q0 + r)
              = (2 * s + e - 1) + (2 * (s + e) + 2) + (r - (s + e + 2)) by omega,
            og_U, ite_eq_right hr]
    · refine ⟨(2 * s + e - 1) + (2 * (s + e) + 2) - q0, by omega,
        split (s + e + 2) _ rfl (fun l h1 h2 => ?_) (fun r h1 => ?_)⟩
      · rw [show (2 * s + e - 1) + (2 * (s + e) + 2) - q0 + (q0 - l)
            = (2 * s + e - 1) + (s + e) + (s + e + 2 - l) by omega, og_W (by omega)]
      · rw [show (2 * s + e - 1) + (2 * (s + e) + 2) - q0 + (q0 + r)
            = (2 * s + e - 1) + (2 * (s + e) + 2) + r by omega, og_U, ite_eq_left (by omega)]

/-- The hub vertex `z^e P y P`. -/
def hub (s e : Nat) : List Nat := word (fun q => T s e 0 (q + 1)) (2 * s + e - 1)

/-- One block of the superstring: `V · W · U`. -/
def block (s e b : Nat) : List Nat :=
  word (fun r => T s e b (og s e (2 * s + e - 1 + r))) (4 * s + 3 * e + 2)

theorem T_indep {s e b b' o : Nat} (h : o ≠ 0) : T s e b o = T s e b' o := by
  simp [T, h]

theorem hub_block {s e : Nat} (b : Nat) (hs : 4 ≤ s) : hub s e ++ block s e b =
    word (fun q => T s e b (og s e q)) ((2 * s + e - 1) + (4 * s + 3 * e + 2)) := by
  apply List.ext_getElem?
  intro q
  by_cases hq : q < 2 * s + e - 1
  · rw [List.getElem?_append_left (by simpa [hub] using hq), hub, word_getElem?, word_getElem?,
      ite_eq_left hq, ite_eq_left (by omega), og_hub hq, T_indep (by omega)]
  · rw [List.getElem?_append_right (by simp [hub]; omega), block, word_getElem?, word_getElem?]
    simp only [hub, word_length]
    by_cases h2 : q - (2 * s + e - 1) < 4 * s + 3 * e + 2
    · rw [ite_eq_left h2, ite_eq_left (by omega), show 2 * s + e - 1 + (q - (2 * s + e - 1)) = q by omega]
    · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem hub_suffix {s e : Nat} (b : Nat) (hs : 4 ≤ s) : hub s e <:+ hub s e ++ block s e b := by
  rw [hub_block b hs]
  have h : word (fun q => T s e b (og s e q)) ((2 * s + e - 1) + (4 * s + 3 * e + 2)) =
      word (fun q => T s e b (og s e q)) (4 * s + 3 * e + 2) ++ hub s e := by
    apply List.ext_getElem?
    intro q
    rw [List.getElem?_append, word_length, word_getElem?, word_getElem?]
    by_cases hq : q < 4 * s + 3 * e + 2
    · simp only [hq, ite_true]; rw [ite_eq_left (by omega)]
    · simp only [hq, ite_false, hub]
      rw [word_getElem?]
      by_cases h2 : q - (4 * s + 3 * e + 2) < 2 * s + e - 1
      · rw [ite_eq_left h2, ite_eq_left (by omega),
          show q = (2 * s + e - 1) + (2 * (s + e) + 2) + (q - (4 * s + 3 * e + 2) + 1) by omega, og_U,
          T_indep (b' := 0) (by omega)]
        congr 3; omega
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  rw [h]
  exact List.suffix_append _ _

theorem edge_infix {s e b : Nat} (hs : 4 ≤ s) (c : Cyc) (t : Nat) :
    edge s e b c t <:+: hub s e ++ block s e b := by
  obtain ⟨q0, a1, -, a3⟩ := edge_letters (e := e) hs c t
  obtain ⟨i, h1, h2⟩ := edge_in_tour (b := b) hs c a1
  rw [hub_block b hs, edge]
  exact word_infix h1 fun q hq => by rw [h2 q hq, a3 b q hq]

/-! ### The greedy run -/

/-- `V̂ ⊙ Û`. -/
def M (s e b : Nat) : List Nat := walk s e b .V ++ (walk s e b .U).drop (s - 3)

theorem M_shared {s e b : Nat} (hs : 4 ≤ s) : Shared (s - 3) (walk s e b .V) (walk s e b .U) :=
  (walk_ends hs .V).shared (walk_ends hs .U) (by omega) (vu_match hs)

theorem M_ends {s e b : Nat} (hs : 4 ≤ s) :
    Ends (2 * s + e - 1) (M s e b) (bs s e b .V) (bs s e b .U) :=
  (walk_ends hs .V).join (walk_ends hs .U) (M_shared hs)

theorem M_length {s e b : Nat} (hs : 4 ≤ s) : (M s e b).length = 6 * s + 4 * e + 1 := by
  simp only [M, List.length_append, List.length_drop, walk_length, N]; omega

/-- Stage 2b: the strings `M_0, …, M_n` are chained with overlap 1. -/
theorem chain_M {s e : Nat} (hs : 4 ≤ s) : ∀ n : Nat, ∃ X,
    Ends (2 * s + e - 1) X (bs s e 4 .V) (bs s e (n + 4) .U) ∧
    Local 1 ((List.range (n + 1)).map fun i => M s e (i + 4)) [X] ∧
    X.length + n = (6 * s + 4 * e + 1) * (n + 1)
  | 0 => ⟨M s e 4, M_ends hs, by simpa using Local.refl 1 [M s e 4], by rw [M_length hs]; omega⟩
  | n + 1 => by
    obtain ⟨X, hX, hL, hlen⟩ := chain_M (e := e) hs n
    have hM : Ends (2 * s + e - 1) (M s e (n + 1 + 4)) _ _ := M_ends hs
    have hsh : Shared 1 X (M s e (n + 1 + 4)) := hX.shared hM (by omega) (uv_match hs)
    refine ⟨X ++ (M s e (n + 1 + 4)).drop 1, hX.join hM hsh, ?_, ?_⟩
    · rw [List.range_succ, List.map_append]
      have h1 := hL.append (Local.refl 1 [M s e (n + 1 + 4)])
      exact h1.trans (Local.step hsh.le_ov)
    · rw [List.length_append, List.length_drop, M_length hs, Nat.mul_succ, ← hlen]; omega

theorem pairs_perm (f h : Nat → List Nat) : ∀ l : List Nat,
    (l.flatMap fun i => [f i, h i]).Perm (l.map f ++ l.map h)
  | [] => by simp
  | i :: l => by
    have ih := pairs_perm f h l
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    refine List.Perm.cons _ ((ih.cons _).trans ?_)
    exact List.perm_middle.symm

/-- **Theorem C, exact form.** For `s ≥ 4`, any `e`, and every `t ≥ 1` there are `(4s+3e+2) t`
distinct strings of length `k = 2s+e` with `OPT = (4s+3e+2) t + k - 1` on which greedy may output a
string of length `(9s+6e+1) t + 1`. -/
theorem theoremC (s e t : Nat) (hs : 4 ≤ s) (ht : 0 < t) :
    ∃ S g, S.length = (4 * s + 3 * e + 2) * t ∧
      Instance (2 * s + e) S ((4 * s + 3 * e + 2) * t + (2 * s + e - 1)) g ∧
      g.length = (9 * s + 6 * e + 1) * t + 1 := by
  let cs : List Cyc := [.V, .U, .W]
  let Wk : Nat → List (List Nat) := fun i => cs.map (walk s e (i + 4))
  let E : Nat → List (List Nat) := fun i => (Wk i).flatMap (windows (2 * s + e - 1 + 1))
  let S := (List.range t).flatMap E
  have hd1 : 2 * s + e - 1 + 1 = 2 * s + e := by omega
  have hE : ∀ i, E i = cs.flatMap fun c => (List.range (N s e c)).map (edge s e (i + 4) c) := by
    intro i
    simp only [E, Wk, List.flatMap_map]
    congr 1
    funext c
    exact windows_walk hs c
  have hmem : ∀ i, ∀ x ∈ E i, ∃ c u, u < N s e c ∧ x = edge s e (i + 4) c u := by
    intro i x hx
    rw [hE, List.mem_flatMap] at hx
    obtain ⟨c, -, hx⟩ := hx
    rw [List.mem_map] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨c, u, by simpa using hu, rfl⟩
  have hElen : ∀ i, (E i).length = 4 * s + 3 * e + 2 := by
    intro i
    rw [hE]; simp [cs, N]; omega
  have hSlen : S.length = (4 * s + 3 * e + 2) * t := length_blocks E _ hElen t
  have hk : ∀ x ∈ S, x.length = 2 * s + e - 1 + 1 := by
    intro x hx
    simp only [S, E, List.mem_flatMap] at hx
    obtain ⟨i, -, w, -, hx⟩ := hx
    exact mem_windows_length hx
  have hnd : S.Nodup := by
    refine List.pairwise_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · rw [hE]
      refine List.pairwise_flatMap.2 ⟨fun c _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := N s e c))
        intro u v hu hv huv he
        exact huv (edge_inj hs (by omega) (by omega) (by simpa using hu) (by simpa using hv) he).2.2
      · have hcs : cs.Pairwise (· ≠ ·) := by decide
        refine hcs.imp fun {c c'} hcc x hx y hy hxy => hcc ?_
        rw [List.mem_map] at hx hy
        obtain ⟨u, hu, rfl⟩ := hx
        obtain ⟨v, hv, rfl⟩ := hy
        exact (edge_inj hs (by omega) (by omega) (by simpa using hu) (by simpa using hv) hxy).2.1
    · refine List.nodup_range.imp fun {i j} hij x hx y hy hxy => hij ?_
      obtain ⟨c, u, hu, rfl⟩ := hmem i x hx
      obtain ⟨c', v, hv, rfl⟩ := hmem j y hy
      have := (edge_inj hs (by omega) (by omega) hu hv hxy).1
      omega
  have hne : S ≠ [] := by
    intro h0
    have := Nat.mul_pos (show 0 < 4 * s + 3 * e + 2 by omega) ht
    rw [h0] at hSlen
    simp only [List.length_nil] at hSlen
    omega
  -- optimum
  have hopt : OptLen S ((4 * s + 3 * e + 2) * t + (2 * s + e - 1)) := by
    rw [← hSlen]
    refine optLen_of (H := hub s e ++ (List.range t).flatMap fun i => block s e (i + 4))
      hne hnd hk ?_ ?_
    · intro x hx
      simp only [S, List.mem_flatMap, List.mem_range] at hx
      obtain ⟨i, hi, hx⟩ := hx
      obtain ⟨c, u, -, rfl⟩ := hmem i x hx
      exact (edge_infix hs c u).trans
        ((hub_chain (B := fun i => block s e (i + 4)) (fun i => hub_suffix _ hs) t).2 i hi)
    · rw [List.length_append, length_blocks _ (4 * s + 3 * e + 2) (fun i => by simp [block]) t,
        hSlen]
      simp only [hub, word_length]; omega
  -- stage 1
  have hinv0 : Inv (2 * s + e - 1) S := Inv.init (k := 2 * s + e - 1 + 1) hnd hk
  have hrun1 : Run (2 * s + e - 1) S ((List.range t).flatMap Wk) := by
    refine (Local.flatMap _ fun i _ => local_walks fun w hw => ?_).run
    simp only [Wk, List.mem_map] at hw
    obtain ⟨c, -, rfl⟩ := hw
    have := N_bounds (e := e) hs c
    rw [walk_length]; omega
  obtain ⟨hinv1, hg1⟩ := hrun1 hinv0
  -- overlap bounds after stage 1
  have nm1 : ∀ i j c c', ¬ (c = c' ∧ i = j) →
      NoMatch (s - 3) (2 * s + e - 1) (walk s e (i + 4) c) (walk s e (j + 4) c') := by
    intro i j c c' hne
    refine (walk_ends hs c).noMatch (walk_ends hs c') (Nat.le_refl _) fun l h1 h2 h => ?_
    rcases table hs (by omega) (by omega) c c' h1 h2 h with h | h | h
    · exact absurd ⟨h.1, by omega⟩ hne
    · omega
    · omega
  have hinv1' : Inv (s - 3) ((List.range t).flatMap Wk) := by
    refine hinv1.lower_of (List.pairwise_flatMap.2 ⟨fun i _ => ?_, ?_⟩)
    · rw [List.pairwise_map]
      have hcs : cs.Pairwise (· ≠ ·) := by decide
      exact hcs.imp fun {c c'} hcc =>
        ⟨nm1 i i c c' fun h => hcc h.1, nm1 i i c' c fun h => hcc h.1.symm⟩
    · refine List.nodup_range.imp fun {i j} hij x hx y hy => ?_
      simp only [Wk, List.mem_map] at hx hy
      obtain ⟨c, -, rfl⟩ := hx
      obtain ⟨c', -, rfl⟩ := hy
      exact ⟨nm1 i j c c' fun h => hij h.2, nm1 j i c' c fun h => hij h.2.symm⟩
  -- stage 2a
  let W2 : Nat → List (List Nat) := fun i => [M s e (i + 4), walk s e (i + 4) .W]
  have hrun2 : Run (s - 3) ((List.range t).flatMap Wk) ((List.range t).flatMap W2) := by
    refine (Local.flatMap _ fun i _ => ?_).run
    exact (Local.step (M_shared hs).le_ov).append (Local.refl _ [walk s e (i + 4) .W])
  obtain ⟨hinv2, hg2⟩ := hrun2 hinv1'
  -- overlap bounds after stage 2a
  have mm : ∀ i j, NoMatch 1 (s - 3) (M s e (i + 4)) (M s e (j + 4)) := by
    intro i j
    refine (M_ends hs).noMatch (M_ends hs) (by omega) fun l h1 h2 h => ?_
    rcases table hs (by omega) (by omega) .U .V h1 h2 h with h | h | h
    · exact absurd h.1 (by decide)
    · omega
    · exact absurd h.2.2 (by decide)
  have mw : ∀ i j, NoMatch 0 (s - 3) (M s e (i + 4)) (walk s e (j + 4) .W) := by
    intro i j
    refine (M_ends hs).noMatch (walk_ends hs .W) (by omega) fun l h1 h2 h => ?_
    rcases table hs (by omega) (by omega) .U .W h1 h2 h with h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.2.1 (by decide)
    · exact absurd h.2.2 (by decide)
  have wm : ∀ i j, NoMatch 0 (s - 3) (walk s e (i + 4) .W) (M s e (j + 4)) := by
    intro i j
    refine (walk_ends hs .W).noMatch (M_ends hs) (by omega) fun l h1 h2 h => ?_
    rcases table hs (by omega) (by omega) .W .V h1 h2 h with h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.2.2 (by decide)
  have ww : ∀ i j, i ≠ j → NoMatch 0 (s - 3) (walk s e (i + 4) .W) (walk s e (j + 4) .W) := by
    intro i j hij
    refine (walk_ends hs .W).noMatch (walk_ends hs .W) (by omega) fun l h1 h2 h => ?_
    rcases table hs (by omega) (by omega) .W .W h1 h2 h with h | h | h
    · omega
    · exact absurd h.1 (by decide)
    · exact absurd h.2.2 (by decide)
  have hinv2' : Inv 1 ((List.range t).flatMap W2) := by
    refine hinv2.lower_of (List.pairwise_flatMap.2 ⟨fun i _ => ?_, ?_⟩)
    · simp only [W2, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil,
        false_imp_iff, implies_true, and_true, List.Pairwise.nil]
      exact ⟨(mw i i).mono (by omega) (by omega), (wm i i).mono (by omega) (by omega)⟩
    · refine List.nodup_range.imp fun {i j} hij x hx y hy => ?_
      simp only [W2, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact ⟨mm i j, mm j i⟩
      · exact ⟨(mw i j).mono (by omega) (by omega), (wm j i).mono (by omega) (by omega)⟩
      · exact ⟨(wm i j).mono (by omega) (by omega), (mw j i).mono (by omega) (by omega)⟩
      · exact ⟨(ww i j hij).mono (by omega) (by omega),
          (ww j i (Ne.symm hij)).mono (by omega) (by omega)⟩
  -- stage 2b
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  obtain ⟨X, hX, hXL, hXlen⟩ := chain_M (e := e) hs n
  let Ws : List (List Nat) := (List.range (n + 1)).map fun i => walk s e (i + 4) .W
  have hrun3 : Run 1 ((List.range (n + 1)).flatMap W2) ([X] ++ Ws) :=
    (Run.perm (pairs_perm _ _ _)).trans (hXL.append (Local.refl 1 Ws)).run
  obtain ⟨hinv3, hg3⟩ := hrun3 hinv2'
  have hinv3' : Inv 0 ([X] ++ Ws) := by
    refine hinv3.lower_of ?_
    show List.Pairwise _ (X :: Ws)
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ?_⟩
    · simp only [Ws, List.mem_map] at hy
      obtain ⟨j, -, rfl⟩ := hy
      constructor
      · refine hX.noMatch (walk_ends hs .W) (by omega) fun l h1 h2 h => ?_
        rcases table hs (by omega) (by omega) .U .W h1 h2 h with h | h | h
        · exact absurd h.1 (by decide)
        · exact absurd h.2.1 (by decide)
        · exact absurd h.2.2 (by decide)
      · refine (walk_ends hs .W).noMatch hX (by omega) fun l h1 h2 h => ?_
        rcases table hs (by omega) (by omega) .W .V h1 h2 h with h | h | h
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact absurd h.2.2 (by decide)
    · rw [List.pairwise_map]
      exact List.nodup_range.imp fun {i j} hij =>
        ⟨(ww i j hij).mono (by omega) (by omega), (ww j i (Ne.symm hij)).mono (by omega) (by omega)⟩
  -- stage 3
  refine ⟨S, _, hSlen, ⟨hnd, fun x hx => (hk x hx).trans hd1, hopt,
    hg1 _ (hg2 _ (hg3 _ (greedyOutput_flatten (by simp) hinv3')))⟩, ?_⟩
  have hWs : Ws.flatten.length = (3 * s + 2 * e + 1) * (n + 1) := by
    have := length_blocks (fun i => walk s e (i + 4) .W) (3 * s + 2 * e + 1)
      (fun i => by rw [walk_length]; simp only [N]; omega) (n + 1)
    rwa [List.flatMap_def] at this
  rw [List.flatten_append, List.length_append, hWs]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  have e1 : (9 * s + 6 * e + 1) * (n + 1) + (n + 1)
      = (6 * s + 4 * e + 1) * (n + 1) + (3 * s + 2 * e + 1) * (n + 1) := by
    rw [← Nat.add_mul, ← Nat.succ_mul]; congr 1; omega
  omega

/-- **ρ_k ≥ (9s+6e+1)/(4s+3e+2)** for `k = 2s+e`, `s ≥ 4`. -/
theorem rhoC_ge (s e : Nat) (hs : 4 ≤ s) :
    RhoGe (2 * s + e) (9 * s + 6 * e + 1) (4 * s + 3 * e + 2) :=
  rhoGe_of_family (c := 2 * s + e - 1) fun t ht => by
    obtain ⟨S, g, -, h, hl⟩ := theoremC s e t hs ht
    exact ⟨S, g, h, by omega⟩

end SCS.C

namespace SCS

/-- **ρ₈ ≥ 37/18.** -/
theorem rho8_ge : RhoGe 8 37 18 := C.rhoC_ge 4 0 (by omega)

/-- **Even `k ≥ 8`: ρ_k ≥ (9k+2)/(4k+4).** -/
theorem rho_even_ge (k : Nat) (hk : 8 ≤ k) (h2 : k % 2 = 0) : RhoGe k (9 * k + 2) (4 * k + 4) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s := ⟨k / 2, by omega⟩
  refine (C.rhoC_ge s 0 (by omega)).scale (by omega) ?_
  rw [show 9 * (2 * s) + 2 = 2 * (9 * s + 6 * 0 + 1) by omega,
    show 4 * (2 * s) + 4 = 2 * (4 * s + 3 * 0 + 2) by omega]
  rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- **Odd `k ≥ 9`: ρ_k ≥ (9k+5)/(4k+6).** -/
theorem rho_odd_ge (k : Nat) (hk : 9 ≤ k) (h2 : k % 2 = 1) : RhoGe k (9 * k + 5) (4 * k + 6) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = 2 * s + 1 := ⟨k / 2, by omega⟩
  refine (C.rhoC_ge s 1 (by omega)).scale (by omega) ?_
  rw [show 9 * (2 * s + 1) + 5 = 2 * (9 * s + 6 * 1 + 1) by omega,
    show 4 * (2 * s + 1) + 6 = 2 * (4 * s + 3 * 1 + 2) by omega]
  rw [Nat.mul_left_comm, Nat.mul_assoc]

/-- **ρ_k > 2 for every `k ≥ 8`.** -/
theorem rho_gt_two (k : Nat) (hk : 8 ≤ k) : RhoGt k 2 1 := by
  obtain ⟨s, e, rfl, hs⟩ : ∃ s e, k = 2 * s + e ∧ 4 ≤ s := ⟨4, k - 8, by omega, by omega⟩
  exact (C.rhoC_ge s e hs).gt (by omega)

end SCS
