/-!
# Arrangements of nodes and the five moves

A node is a nonempty list of strings. `sumAdj f l` adds `f` over consecutive pairs of `l`, and `lk f A B` is `f` at the
junction of `A` and `B` (0 if one of them is empty). The path length of `l` is `tl l - sumAdj ov l`.
-/
namespace SCS.FH

/-- The overlap system used by the argument: only these four facts about overlaps are needed. -/
structure OvSys (α : Type) where
  len : α → Int
  ov : α → α → Int
  nonneg : ∀ a b, 0 ≤ ov a b
  le_left : ∀ a b, ov a b ≤ len a
  le_right : ∀ a b, ov a b ≤ len b
  monge : ∀ a b c d, ov a d ≤ ov a b → ov c b ≤ ov a b → ov a d + ov c b ≤ ov a b + ov c d
  tri : ∀ p s q, ov p s + ov s q ≤ ov p q + len s

variable {α : Type}

def sumAdj (f : α → α → Int) : List α → Int
  | a :: b :: t => f a b + sumAdj f (b :: t)
  | _ => 0

/-- Value of `f` at the junction of two lists. -/
def lk (f : α → α → Int) (A B : List α) : Int :=
  match A.getLast?, B.head? with
  | some a, some b => f a b
  | _, _ => 0

@[simp] theorem lk_nil_left (f : α → α → Int) (B : List α) : lk f [] B = 0 := by simp [lk]
@[simp] theorem lk_nil_right (f : α → α → Int) (A : List α) : lk f A [] = 0 := by
  cases h : A.getLast? <;> simp [lk, h]

theorem lk_app_l (f : α → α → Int) {A B C : List α} (hB : B ≠ []) : lk f (A ++ B) C = lk f B C := by
  have : (A ++ B).getLast? = B.getLast? := by
    rw [List.getLast?_append]
    cases h : B.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hB
    | some x => simp
  simp [lk, this]

theorem lk_app_r (f : α → α → Int) {A B C : List α} (hB : B ≠ []) : lk f A (B ++ C) = lk f A B := by
  have : (B ++ C).head? = B.head? := by
    cases B with
    | nil => exact absurd rfl hB
    | cons x t => simp
  simp [lk, this]

theorem lk_concat_cons (f : α → α → Int) (A B : List α) (a b : α) :
    lk f (A ++ [a]) (b :: B) = f a b := by simp [lk]

theorem lk_nonneg {f : α → α → Int} (hf : ∀ a b, 0 ≤ f a b) (A B : List α) : 0 ≤ lk f A B := by
  unfold lk; split
  · exact hf _ _
  · exact Int.le_refl 0

theorem sumAdj_append (f : α → α → Int) : ∀ A B : List α,
    sumAdj f (A ++ B) = sumAdj f A + sumAdj f B + lk f A B
  | [], B => by simp [sumAdj]
  | [a], [] => by simp [sumAdj]
  | [a], b :: t => by simp [sumAdj, lk]; omega
  | a :: b :: t, B => by
    have ih := sumAdj_append f (b :: t) B
    have e : lk f (a :: b :: t) B = lk f (b :: t) B :=
      lk_app_l (A := [a]) (B := b :: t) f (by simp)
    simp only [List.cons_append] at ih ⊢
    simp only [sumAdj]
    rw [ih, e]; omega

theorem exists_concat {l : List α} (h : l ≠ []) : ∃ l' b, l = l' ++ [b] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_concat_getLast h).symm⟩

theorem lk_monge (O : OvSys α) {X Y : List α} (hX : X ≠ []) (hY : Y ≠ []) (a q : List α)
    (h1 : lk O.ov X q ≤ lk O.ov X Y) (h2 : lk O.ov a Y ≤ lk O.ov X Y) :
    lk O.ov X q + lk O.ov a Y ≤ lk O.ov X Y + lk O.ov a q := by
  have n1 := lk_nonneg O.nonneg a q
  by_cases ha : a = []
  · subst ha; simp at *; omega
  by_cases hq : q = []
  · subst hq; simp at *; omega
  obtain ⟨X', x, rfl⟩ := exists_concat hX
  obtain ⟨a', a0, rfl⟩ := exists_concat ha
  obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hY
  obtain ⟨q0, q', rfl⟩ := List.exists_cons_of_ne_nil hq
  simp only [lk_concat_cons] at *
  exact O.monge x y a0 q0 h1 h2

section Moves
variable (O : OvSys α)
local notation "S" => sumAdj O.ov
local notation "K" => lk O.ov

/-- (a), `X` before `Y`. -/
theorem move_a1 {X Y : List α} (hX : X ≠ []) (hY : Y ≠ []) (a q c : List α)
    (h1 : K X q ≤ K X Y) (h2 : K q Y ≤ K X Y) :
    S (a ++ (X ++ (q ++ (Y ++ c)))) ≤ S (a ++ ((X ++ Y) ++ (c ++ q))) + K X Y := by
  have nn := lk_nonneg O.nonneg
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hX, lk_app_r _ hY]
  have n1 := nn c q; have n2 := nn X Y
  by_cases hq : q = []
  · subst hq
    simp [lk_app_r _ hY, sumAdj]; omega
  · rw [lk_app_r _ hq]
    by_cases hc : c = []
    · subst hc; simp [sumAdj]; have := nn Y q; omega
    · rw [lk_app_r _ hc]; omega

/-- (a), `Y` before `X`. -/
theorem move_a2 {X Y : List α} (hX : X ≠ []) (hY : Y ≠ []) (a m c : List α)
    (h1 : K X c ≤ K X Y) (h2 : K a Y ≤ K X Y) (h3 : K Y (m ++ X) ≤ K X Y) :
    S (a ++ (Y ++ (m ++ (X ++ c)))) ≤ S (a ++ (c ++ (m ++ (X ++ Y)))) + K X Y := by
  have nn := lk_nonneg O.nonneg
  have mg := lk_monge O hX hY a c h1 h2
  have e1 : K Y (m ++ (X ++ c)) = K Y (m ++ X) := by
    rw [← List.append_assoc]; exact lk_app_r _ (by simp [hX])
  have e2 : K a (Y ++ (m ++ (X ++ c))) = K a Y := lk_app_r _ hY
  simp only [sumAdj_append, e1, e2, lk_app_r _ hX]
  have n1 := nn c (m ++ (X ++ Y)); have n2 := nn c (m ++ X)
  by_cases hc : c = []
  · subst hc; simp [sumAdj] at *
    have := nn a (m ++ (X ++ Y))
    omega
  · have : K a (c ++ (m ++ (X ++ Y))) = K a c := lk_app_r _ hc
    rw [this]; omega

/-- (b): entry of `T` after `X`. -/
theorem move_b {X T : List α} (hX : X ≠ []) (hT : T ≠ []) (a c : List α)
    (h1 : K X c ≤ K X T) (h2 : K T T ≤ K X T) :
    S (a ++ (X ++ c)) + S T + K T T ≤ S (a ++ ((X ++ T) ++ c)) := by
  have mg := lk_monge O hX hT T c h1 h2
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hX, lk_app_r _ hT]
  omega

/-- (b'): entry of `T` before `X`. -/
theorem move_b' {X T : List α} (hX : X ≠ []) (hT : T ≠ []) (a c : List α)
    (h1 : K a X ≤ K T X) (h2 : K T T ≤ K T X) :
    S (a ++ (X ++ c)) + S T + K T T ≤ S (a ++ ((T ++ X) ++ c)) := by
  have mg := lk_monge O hT hX a T h2 h1
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hX, lk_app_r _ hT]
  omega

/-- (c): the node `U ++ V` is closed on itself. -/
theorem move_c {U V : List α} (hU : U ≠ []) (hV : V ≠ []) (a c : List α)
    (h1 : K V c ≤ K V U) (h2 : K a U ≤ K V U) :
    S (a ++ ((U ++ V) ++ c)) ≤ S (a ++ (c ++ (V ++ U))) + K U V := by
  have nn := lk_nonneg O.nonneg
  have mg := lk_monge O hV hU a c h1 h2
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hU, lk_app_r _ hV]
  by_cases hc : c = []
  · subst hc; simp [sumAdj, lk_app_r _ hV] at *; have := nn a V; omega
  · rw [lk_app_r _ hc]; have := nn c V; omega

/-- (d), `X` before `U ++ V`; the new edge is from the end of `X` to the start of `V`. -/
theorem move_d1 {X U V : List α} (hX : X ≠ []) (hU : U ≠ []) (hV : V ≠ []) (a b c : List α)
    (h1 : K X (b ++ U) ≤ K X V) :
    S (a ++ (X ++ (b ++ ((U ++ V) ++ c)))) ≤ S (a ++ ((X ++ V) ++ (c ++ (b ++ U)))) + K U V := by
  have nn := lk_nonneg O.nonneg
  have e : K X (b ++ (U ++ (V ++ c))) = K X (b ++ U) := by
    rw [← List.append_assoc]; exact lk_app_r _ (by simp [hU])
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hX, lk_app_r _ hU, lk_app_r _ hV, e]
  have n := nn c (b ++ U)
  by_cases hc : c = []
  · subst hc; simp [sumAdj] at *; have := nn V (b ++ U); omega
  · rw [lk_app_r _ hc]; omega

/-- (d), `X` after `U ++ V`. -/
theorem move_d2 {X U V : List α} (hX : X ≠ []) (hU : U ≠ []) (hV : V ≠ []) (a b c : List α)
    (h1 : K X c ≤ K X V) (h2 : K U V ≤ K X V) (h3 : K V (b ++ X) ≤ K X V) :
    S (a ++ ((U ++ V) ++ (b ++ (X ++ c)))) ≤
      S (a ++ (U ++ (c ++ (b ++ (X ++ V))))) + K X V := by
  have nn := lk_nonneg O.nonneg
  have mg := lk_monge O hX hV U c h1 h2
  have e : K V (b ++ (X ++ c)) = K V (b ++ X) := by
    rw [← List.append_assoc]; exact lk_app_r _ (by simp [hX])
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hX, lk_app_r _ hU, lk_app_r _ hV, e]
  have n := nn c (b ++ (X ++ V))
  by_cases hc : c = []
  · subst hc; simp [sumAdj] at *; have := nn U (b ++ (X ++ V)); omega
  · rw [lk_app_r _ hc]; omega

/-- (d'), `X` after `U ++ V`; the new edge is from the end of `U` to the start of `X`. -/
theorem move_d1' {X U V : List α} (hX : X ≠ []) (hU : U ≠ []) (hV : V ≠ []) (a b c : List α)
    (h1 : K (V ++ b) X ≤ K U X) :
    S (a ++ ((U ++ V) ++ (b ++ (X ++ c)))) ≤
      S (V ++ (b ++ (a ++ ((U ++ X) ++ c)))) + K U V := by
  have nn := lk_nonneg O.nonneg
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hX, lk_app_r _ hU, lk_app_r _ hV] at *
  by_cases hb : b = []
  · subst hb
    simp [sumAdj, lk_app_r _ hX] at *
    have n := nn V (a ++ (U ++ (X ++ c)))
    omega
  · rw [lk_app_l _ hb] at h1
    rw [lk_app_r _ hb, lk_app_r _ hb]
    have n := nn b (a ++ (U ++ (X ++ c)))
    omega

/-- (d'), `X` before `U ++ V`. -/
theorem move_d2' {X U V : List α} (hX : X ≠ []) (hU : U ≠ []) (hV : V ≠ []) (a b c : List α)
    (h1 : K a X ≤ K U X) (h2 : K U V ≤ K U X) (h3 : K (X ++ b) U ≤ K U X) :
    S (a ++ (X ++ (b ++ ((U ++ V) ++ c)))) ≤
      S ((U ++ X) ++ (b ++ (a ++ (V ++ c)))) + K U X := by
  have nn := lk_nonneg O.nonneg
  have mg := lk_monge O hU hX a V h2 h1
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hX, lk_app_r _ hU, lk_app_r _ hV] at *
  by_cases hb : b = []
  · subst hb
    simp [sumAdj, lk_app_r _ hU] at *
    have n := nn X (a ++ (V ++ c))
    omega
  · rw [lk_app_l _ hb] at h3
    rw [lk_app_r _ hb, lk_app_r _ hb]
    have n := nn b (a ++ (V ++ c))
    omega

/-- (e): the end of the node `U ++ V1 ++ V2` is joined to the start of `V1`. -/
theorem move_e {U V W : List α} (hU : U ≠ []) (hV : V ≠ []) (hW : W ≠ []) (a c : List α)
    (h1 : K W c ≤ K W V) (h2 : K U V ≤ K W V) :
    S (a ++ ((U ++ (V ++ W)) ++ c)) ≤ S (a ++ (U ++ (c ++ (W ++ V)))) + K V W := by
  have nn := lk_nonneg O.nonneg
  have mg := lk_monge O hW hV U c h1 h2
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hU, lk_app_r _ hV, lk_app_r _ hW]
  by_cases hc : c = []
  · subst hc; simp [sumAdj, lk_app_r _ hW] at *; have := nn U W; omega
  · rw [lk_app_r _ hc]; have := nn c W; omega

/-- (e'): the end of `U2` is joined to the start of the node `U1 ++ U2 ++ V`. -/
theorem move_e' {U W V : List α} (hU : U ≠ []) (hW : W ≠ []) (hV : V ≠ []) (a c : List α)
    (h1 : K W V ≤ K W U) (h2 : K a U ≤ K W U) :
    S (a ++ (((U ++ W) ++ V) ++ c)) ≤ S ((W ++ U) ++ (a ++ (V ++ c))) + K U W := by
  have nn := lk_nonneg O.nonneg
  have mg := lk_monge O hW hU a V h1 h2
  simp only [List.append_assoc, sumAdj_append, lk_app_r _ hU, lk_app_r _ hV, lk_app_r _ hW]
  have n := nn U (a ++ (V ++ c))
  omega

end Moves
end SCS.FH
