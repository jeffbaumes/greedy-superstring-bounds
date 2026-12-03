import Superstring.Runs

/-!
# Theorems A and B: `ρ₄ ≥ 23/12` and `ρ₅ ≥ 47/24`

Common letters `a, b, c` are `0, 1, 2`. The private letter of block `i` is `i + 3`.
-/

namespace SCS

/-- Assembly for block instances: `W i` are the closed walk strings of block `i`, `W2 i` the strings
left after the overlap-1 merges inside block `i`. -/
theorem instance_of_blocks {d r nb gb : Nat} {hub : List Nat} {W W2 : Nat → List (List Nat)}
    {B : Nat → List Nat}
    (hr : 0 < r) (hnb : 0 < nb)
    (hhub : hub.length = d)
    (hwalk : ∀ i, ∀ w ∈ W i, d + 1 ≤ w.length)
    (hcard : ∀ i, ((W i).flatMap (windows (d + 1))).length = nb)
    (hnd1 : ∀ i, ((W i).flatMap (windows (d + 1))).Nodup)
    (hpriv : ∀ i, ∀ s ∈ (W i).flatMap (windows (d + 1)), s.find? (3 ≤ ·) = some (i + 3))
    (hBlen : ∀ i, (B i).length = nb)
    (hBhub : ∀ i, hub <:+ hub ++ B i)
    (hBmem : ∀ i, ∀ s ∈ (W i).flatMap (windows (d + 1)), s <:+: hub ++ B i)
    (hin1 : ∀ i, (W i).Pairwise fun s t => NoMatch 1 d s t ∧ NoMatch 1 d t s)
    (hout1 : ∀ i j, i ≠ j → ∀ s ∈ W i, ∀ t ∈ W j, NoMatch 1 d s t)
    (hmerge : ∀ i, Local 1 (W i) (W2 i))
    (hne2 : ∀ i, W2 i ≠ [])
    (hin0 : ∀ i, (W2 i).Pairwise fun s t => NoMatch 0 1 s t ∧ NoMatch 0 1 t s)
    (hout0 : ∀ i j, i ≠ j → ∀ s ∈ W2 i, ∀ t ∈ W2 j, NoMatch 0 1 s t)
    (hg : ∀ i, (W2 i).flatten.length = gb) :
    ∃ S g, S.length = nb * r ∧ Instance (d + 1) S (nb * r + d) g ∧ g.length = gb * r := by
  let E : Nat → List (List Nat) := fun i => (W i).flatMap (windows (d + 1))
  let S := (List.range r).flatMap E
  have hSlen : S.length = nb * r := length_blocks E nb hcard r
  have hk : ∀ s ∈ S, s.length = d + 1 := by
    intro s hs
    simp only [S, E, List.mem_flatMap] at hs
    obtain ⟨i, -, w, -, hs⟩ := hs
    exact mem_windows_length hs
  have hnd : S.Nodup := by
    refine List.pairwise_flatMap.2 ⟨fun i _ => hnd1 i, ?_⟩
    refine List.nodup_range.imp fun {i j} hij s hs t ht hst => hij ?_
    subst hst
    have h1 := hpriv i s hs
    rw [hpriv j s ht] at h1
    simpa using h1.symm
  have hne : S ≠ [] := by
    intro h0
    rw [h0] at hSlen
    have := Nat.mul_pos hnb hr
    simp at hSlen; omega
  -- optimum
  have hopt : OptLen S (nb * r + d) := by
    rw [← hSlen]
    refine optLen_of (H := hub ++ (List.range r).flatMap B) hne hnd hk ?_ ?_
    · intro s hs
      simp only [S, List.mem_flatMap, List.mem_range] at hs
      obtain ⟨i, hi, hs⟩ := hs
      exact (hBmem i s hs).trans ((hub_chain hBhub r).2 i hi)
    · rw [List.length_append, length_blocks B nb hBlen r, hhub, hSlen]; omega
  -- greedy
  have hinv0 : Inv d S := Inv.init (k := d + 1) hnd hk
  have hrun1 : Run d S ((List.range r).flatMap W) :=
    (Local.flatMap _ fun i _ => local_walks (hwalk i)).run
  obtain ⟨hinv1, hg1⟩ := hrun1 hinv0
  have hinv1' : Inv 1 ((List.range r).flatMap W) := by
    refine hinv1.lower_of (List.pairwise_flatMap.2 ⟨fun i _ => hin1 i, ?_⟩)
    exact List.nodup_range.imp fun {i j} hij s hs t ht =>
      ⟨hout1 i j hij s hs t ht, hout1 j i (Ne.symm hij) t ht s hs⟩
  have hrun2 : Run 1 ((List.range r).flatMap W) ((List.range r).flatMap W2) :=
    (Local.flatMap _ fun i _ => hmerge i).run
  obtain ⟨hinv2, hg2⟩ := hrun2 hinv1'
  have hinv2' : Inv 0 ((List.range r).flatMap W2) := by
    refine hinv2.lower_of (List.pairwise_flatMap.2 ⟨fun i _ => hin0 i, ?_⟩)
    exact List.nodup_range.imp fun {i j} hij s hs t ht =>
      ⟨hout0 i j hij s hs t ht, hout0 j i (Ne.symm hij) t ht s hs⟩
  have hne3 : (List.range r).flatMap W2 ≠ [] := by
    intro h0
    rw [List.flatMap_eq_nil_iff] at h0
    exact hne2 0 (h0 0 (by simpa using hr))
  refine ⟨S, _, hSlen, ⟨hnd, hk, hopt, hg1 _ (hg2 _ (greedyOutput_flatten hne3 hinv2'))⟩, ?_⟩
  clear hne3 hinv2' hg2 hinv2 hrun2
  clear hinv1' hg1 hinv1 hrun1 hinv0 hopt hne hnd hk hSlen hr
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatten_append, List.length_append, ih,
      Nat.mul_succ]
    simp [hg]

/-! ### Theorem A -/

/-- Closed walk strings of the cycles `xaba, xaa, xba, xa`, with bases `xab, xaa, xba, xax`. -/
def A4 (x : Nat) : List (List Nat) :=
  [[x,0,1,0,x,0,1], [x,0,0,x,0,0], [x,1,0,x,1,0], [x,0,x,0,x]]

def A4' (x : Nat) : List (List Nat) :=
  [[x,0,x,0,x,0,1,0,x,0,1], [x,0,0,x,0,0], [x,1,0,x,1,0]]

/-- The block of the short superstring. -/
def B4 (x : Nat) : List Nat := [x,1,0,x,0,0,x,0,x,0,1,0]

theorem windows4 (x : Nat) : (A4 x).flatMap (windows (3 + 1)) =
    [[x,0,1,0],[0,1,0,x],[1,0,x,0],[0,x,0,1], [x,0,0,x],[0,0,x,0],[0,x,0,0],
     [x,1,0,x],[1,0,x,1],[0,x,1,0], [x,0,x,0],[0,x,0,x]] := rfl

theorem noMatch_one {s t : List Nat} {d : Nat}
    (h : ∀ l, l < d → 1 ≤ l → s.drop (s.length - (l + 1)) ≠ t.take (l + 1)) : NoMatch 1 d s t := by
  intro l h1 h2 _ _
  have := h (l - 1) (by omega) (by omega)
  rwa [show l - 1 + 1 = l by omega] at this

theorem noMatch_zero {s t : List Nat}
    (h : s.drop (s.length - 1) ≠ t.take 1) : NoMatch 0 1 s t := by
  intro l h1 h2 _ _
  rwa [show l = 1 by omega]

/-- **Theorem A, exact form.** For every `r ≥ 1` there are `12 r` distinct strings of length 4 with
`OPT = 12 r + 3` on which greedy may output a string of length `23 r`. -/
theorem theoremA (r : Nat) (hr : 0 < r) :
    ∃ S g, S.length = 12 * r ∧ Instance 4 S (12 * r + 3) g ∧ g.length = 23 * r := by
  refine instance_of_blocks (d := 3) (hub := [0,1,0]) (W := fun i => A4 (i + 3))
    (W2 := fun i => A4' (i + 3)) (B := fun i => B4 (i + 3)) hr (by omega) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; simp [A4]
  · intro i; rfl
  · intro i; rw [windows4]; simp
  · intro i; rw [windows4]; simp
  · intro i; rfl
  · intro i; exact ⟨[0,1,0] ++ (B4 (i+3)).take 9, rfl⟩
  · intro i s hs
    refine mem_windows_infix (k := 4) ?_
    have e : windows 4 ([0,1,0] ++ B4 (i+3)) =
      [[0,1,0,i+3],[1,0,i+3,1],[0,i+3,1,0],[i+3,1,0,i+3],[1,0,i+3,0],[0,i+3,0,0],[i+3,0,0,i+3],
       [0,0,i+3,0],[0,i+3,0,i+3],[i+3,0,i+3,0],[0,i+3,0,1],[i+3,0,1,0]] := rfl
    rw [windows4] at hs
    rw [e]
    revert s
    simp
  · intro i
    simp only [A4, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> try simp
    all_goals (constructor <;> apply noMatch_one <;> simp [Nat.forall_lt_succ_right])
  · intro i j hij s hs t ht
    simp only [A4, List.mem_cons, List.not_mem_nil, or_false] at hs ht
    apply noMatch_one
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;>
      simp [Nat.forall_lt_succ_right, hij]
  · intro i
    have hp : Local 1 (A4 (i+3)) ([[i+3,0,i+3,0,i+3], [i+3,0,1,0,i+3,0,1]] ++
        [[i+3,0,0,i+3,0,0], [i+3,1,0,i+3,1,0]]) := by
      refine Local.perm ?_
      exact (List.perm_append_comm (l₁ := [[i+3,0,1,0,i+3,0,1], [i+3,0,0,i+3,0,0],
        [i+3,1,0,i+3,1,0]]) (l₂ := [[i+3,0,i+3,0,i+3]]))
    refine hp.trans ?_
    exact (Local.step (Shared.le_ov ⟨by simp, by simp, rfl⟩)).append (Local.refl _ _)
  · intro i; simp [A4']
  · intro i
    simp only [A4', List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> try simp
    all_goals (constructor <;> apply noMatch_zero <;> simp)
  · intro i j hij s hs t ht
    simp only [A4', List.mem_cons, List.not_mem_nil, or_false] at hs ht
    apply noMatch_zero
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> simp
  · intro i; rfl

/-- **ρ₄ ≥ 23/12.** -/
theorem rho4_ge : RhoGe 4 23 12 :=
  rhoGe_of_family (c := 3) fun r hr => by
    obtain ⟨S, g, -, h, hl⟩ := theoremA r hr
    exact ⟨S, g, h, by omega⟩

/-! ### Theorem B -/

/-- Closed walk strings of the cycles `xabac, acx, xabc, xbac, xacc, xaac`, with bases
`xaba, xacx, xabc, xbac, xacc, xaac`. -/
def A5 (x : Nat) : List (List Nat) :=
  [[x,0,1,0,2,x,0,1,0], [x,0,2,x,0,2,x], [x,0,1,2,x,0,1,2], [x,1,0,2,x,1,0,2],
   [x,0,2,2,x,0,2,2], [x,0,0,2,x,0,0,2]]

def A5' (x : Nat) : List (List Nat) :=
  [[x,0,2,x,0,2,x,0,1,0,2,x,0,1,0], [x,0,1,2,x,0,1,2], [x,1,0,2,x,1,0,2],
   [x,0,2,2,x,0,2,2], [x,0,0,2,x,0,0,2]]

/-- The block of the short superstring. -/
def B5 (x : Nat) : List Nat := [x,1,0,2,x,0,2,2,x,0,2,x,0,0,2,x,0,1,2,x,0,1,0,2]

theorem windows5 (x : Nat) : (A5 x).flatMap (windows (4 + 1)) =
    [[x,0,1,0,2],[0,1,0,2,x],[1,0,2,x,0],[0,2,x,0,1],[2,x,0,1,0],
     [x,0,2,x,0],[0,2,x,0,2],[2,x,0,2,x],
     [x,0,1,2,x],[0,1,2,x,0],[1,2,x,0,1],[2,x,0,1,2],
     [x,1,0,2,x],[1,0,2,x,1],[0,2,x,1,0],[2,x,1,0,2],
     [x,0,2,2,x],[0,2,2,x,0],[2,2,x,0,2],[2,x,0,2,2],
     [x,0,0,2,x],[0,0,2,x,0],[0,2,x,0,0],[2,x,0,0,2]] := rfl

/-- **Theorem B, exact form.** For every `r ≥ 1` there are `24 r` distinct strings of length 5 with
`OPT = 24 r + 4` on which greedy may output a string of length `47 r`. -/
theorem theoremB (r : Nat) (hr : 0 < r) :
    ∃ S g, S.length = 24 * r ∧ Instance 5 S (24 * r + 4) g ∧ g.length = 47 * r := by
  refine instance_of_blocks (d := 4) (hub := [0,1,0,2]) (W := fun i => A5 (i + 3))
    (W2 := fun i => A5' (i + 3)) (B := fun i => B5 (i + 3)) hr (by omega) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; simp [A5]
  · intro i; rfl
  · intro i; rw [windows5]; simp
  · intro i; rw [windows5]; simp
  · intro i; rfl
  · intro i; exact ⟨[0,1,0,2] ++ (B5 (i+3)).take 20, rfl⟩
  · intro i s hs
    refine mem_windows_infix (k := 5) ?_
    have e : windows 5 ([0,1,0,2] ++ B5 (i+3)) =
      [[0,1,0,2,i+3],[1,0,2,i+3,1],[0,2,i+3,1,0],[2,i+3,1,0,2],[i+3,1,0,2,i+3],
       [1,0,2,i+3,0],[0,2,i+3,0,2],[2,i+3,0,2,2],[i+3,0,2,2,i+3],[0,2,2,i+3,0],
       [2,2,i+3,0,2],[2,i+3,0,2,i+3],[i+3,0,2,i+3,0],[0,2,i+3,0,0],[2,i+3,0,0,2],
       [i+3,0,0,2,i+3],[0,0,2,i+3,0],[0,2,i+3,0,1],[2,i+3,0,1,2],[i+3,0,1,2,i+3],
       [0,1,2,i+3,0],[1,2,i+3,0,1],[2,i+3,0,1,0],[i+3,0,1,0,2]] := rfl
    rw [windows5] at hs
    rw [e]
    revert s
    simp
  · intro i
    simp only [A5, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> try simp
    all_goals (constructor <;> apply noMatch_one <;> simp [Nat.forall_lt_succ_right])
  · intro i j hij s hs t ht
    simp only [A5, List.mem_cons, List.not_mem_nil, or_false] at hs ht
    apply noMatch_one
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Nat.forall_lt_succ_right, hij]
  · intro i
    have hp : Local 1 (A5 (i+3)) ([[i+3,0,2,i+3,0,2,i+3], [i+3,0,1,0,2,i+3,0,1,0]] ++
        [[i+3,0,1,2,i+3,0,1,2], [i+3,1,0,2,i+3,1,0,2], [i+3,0,2,2,i+3,0,2,2],
         [i+3,0,0,2,i+3,0,0,2]]) := Local.perm (.swap _ _ _)
    refine hp.trans ?_
    exact (Local.step (Shared.le_ov ⟨by simp, by simp, rfl⟩)).append (Local.refl _ _)
  · intro i; simp [A5']
  · intro i
    simp only [A5', List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> try simp
    all_goals (constructor <;> apply noMatch_zero <;> simp)
  · intro i j hij s hs t ht
    simp only [A5', List.mem_cons, List.not_mem_nil, or_false] at hs ht
    apply noMatch_zero
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro i; rfl

/-- **ρ₅ ≥ 47/24.** -/
theorem rho5_ge : RhoGe 5 47 24 :=
  rhoGe_of_family (c := 4) fun r hr => by
    obtain ⟨S, g, -, h, hl⟩ := theoremB r hr
    exact ⟨S, g, h, by omega⟩

end SCS
