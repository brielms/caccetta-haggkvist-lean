import LeanCH.BR.BRq3Base
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Weighted pair law, ball-quadratic criterion, and ring induction
(`checkpoints/subdiagonal/BallQuadratic.lean`)

Generic statements in free `q`, `r`, `n`; no regularity is used anywhere.

1. **Weighted pair law (`weighted_pair`).**  In a `(a + b)`-free digraph on `V`, for every nonnegative
   weight `ψ` and every `u ∈ V`:
   `ψ u + ψ(reach u b) + ψ(coreach u a) ≤ ψ(V)`.
   With `ψ = 1` this is the pair count used inside `ballWalk_asymm_order_lower`.
2. **Quadratic form (`quad_pair`, `quad_kernel`).**  With `quad ψ k = ∑ u, ∑ w ∈ reach u k, ψ u * ψ w`:
   `quad ψ a + quad ψ b + ∑ ψ² ≤ (∑ ψ)²`, and the same for any nonnegative kernel `α` on `0..q`.
3. **Order criterion (`order_gt_of_quad`).**  If `c * (∑ ψ)² < n * (quad ψ a + quad ψ b)` then `c + 1 < n`.
   With `c = q * r - 1` this is "`Q_sym(ψ) > -1/2` gives `q * r < n`".
4. **Uniform weight (`reach_count`, `order_gt_of_reach_count`)** in `ℕ`, and an end-to-end instance:
   out-degree one (`reach_card_ge`, `ch_degree_one`).
5. **Ring induction (`layer_floor`, `ring_count`, `ring_perm`, `layered_ring`).**  Layers `B i` whose
   out-arcs stay in `B i ∪ T i`: given CH at cutoff `q` for every degree below `r`,
   `m * (q * r + 1) ≤ (q + 1) * ∑ |B i|` whenever `∑ |T i| ≤ ∑ |B i|`.  For `T i = B (σ i)` with `σ` a
   permutation and `m ≥ q + 1` disjoint layers this gives `q * r < n`.
6. **Equality case (`pair_tight_of_count`, `tight_degree_two`).**  If the uniform count reaches `n²` every
   pair is tight; at out-degree two and `n = 2 q + 1` this holds for every digraph (from `ball_growth`).
-/

set_option autoImplicit false

namespace LeanCH.BallQuadratic

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

variable {D : CH.Digraph} {V : Finset ℕ}

/-! ### 1. Reach sets and the weighted pair law -/

/-- Vertices of `V` reached from `u` by a walk of `1..k` arcs inside `V`. -/
noncomputable def reach (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) : Finset ℕ := by
  classical exact V.filter (fun w => ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk D V u w j)

/-- Vertices of `V` from which `u` is reached by a walk of `1..k` arcs inside `V`. -/
noncomputable def coreach (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) : Finset ℕ := by
  classical exact V.filter (fun w => ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk D V w u j)

theorem mem_reach {u k w : ℕ} :
    w ∈ reach D V u k ↔ w ∈ V ∧ ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk D V u w j := by
  classical simp [reach]

theorem mem_coreach {u k w : ℕ} :
    w ∈ coreach D V u k ↔ w ∈ V ∧ ∃ j, 1 ≤ j ∧ j ≤ k ∧ Walk D V w u j := by
  classical simp [coreach]

theorem reach_subset {u k : ℕ} : reach D V u k ⊆ V := fun _ hw => (mem_reach.mp hw).1

theorem coreach_subset {u k : ℕ} : coreach D V u k ⊆ V := fun _ hw => (mem_coreach.mp hw).1

/-- In an `(a + b)`-free digraph, `u`, the vertices within `b` steps after `u`, and the vertices within
`a` steps before `u` are pairwise disjoint. -/
theorem pair_disjoint {a b : ℕ} (u : ℕ) (free : QFree D V (a + b)) :
    u ∉ reach D V u b ∧ u ∉ coreach D V u a ∧ Disjoint (reach D V u b) (coreach D V u a) := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · obtain ⟨_, j, h1, h2, w⟩ := mem_reach.mp h
    exact free u j h1 (by omega) w
  · obtain ⟨_, j, h1, h2, w⟩ := mem_coreach.mp h
    exact free u j h1 (by omega) w
  · refine disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨_, j, h1, h2, w1⟩ := mem_reach.mp hw
    obtain ⟨_, j', h1', h2', w2⟩ := mem_coreach.mp hw'
    exact free u (j + j') (by omega) (by omega) (w1.append w2)

section Semiring

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Weighted pair law.** -/
theorem weighted_pair {a b u : ℕ} {ψ : ℕ → R} (free : QFree D V (a + b)) (hu : u ∈ V)
    (hψ : ∀ v ∈ V, 0 ≤ ψ v) :
    ψ u + ∑ w ∈ reach D V u b, ψ w + ∑ w ∈ coreach D V u a, ψ w ≤ ∑ w ∈ V, ψ w := by
  classical
  obtain ⟨h1, h2, h3⟩ := pair_disjoint u free
  have hsub : insert u (reach D V u b ∪ coreach D V u a) ⊆ V :=
    insert_subset hu (union_subset reach_subset coreach_subset)
  calc ψ u + ∑ w ∈ reach D V u b, ψ w + ∑ w ∈ coreach D V u a, ψ w
      = ∑ w ∈ insert u (reach D V u b ∪ coreach D V u a), ψ w := by
        rw [sum_insert (by simp [h1, h2]), sum_union h3, add_assoc]
    _ ≤ ∑ w ∈ V, ψ w := sum_le_sum_of_subset_of_nonneg hsub (fun w hw _ => hψ w hw)

/-! ### 2. The quadratic form -/

/-- `ψᵀ A_{≤k} ψ`: total weight of ordered pairs `(u, w)` with `w` within `1..k` steps after `u`. -/
noncomputable def quad (D : CH.Digraph) (V : Finset ℕ) (ψ : ℕ → R) (k : ℕ) : R :=
  ∑ u ∈ V, ∑ w ∈ reach D V u k, ψ u * ψ w

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Double count: summing over the vertices before `u` gives the same quadratic form. -/
theorem quad_coreach (ψ : ℕ → R) (k : ℕ) :
    ∑ u ∈ V, ∑ w ∈ coreach D V u k, ψ u * ψ w = quad D V ψ k := by
  have h : ∀ u w, u ∈ V ∧ w ∈ coreach D V u k ↔ u ∈ reach D V w k ∧ w ∈ V := by
    intro u w
    simp only [mem_reach, mem_coreach]
    tauto
  rw [sum_comm' h]
  exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => mul_comm _ _

/-- **Ball-quadratic inequality** for the pair of radii `a`, `b` in an `(a + b)`-free digraph. -/
theorem quad_pair {a b : ℕ} {ψ : ℕ → R} (free : QFree D V (a + b)) (hψ : ∀ v ∈ V, 0 ≤ ψ v) :
    quad D V ψ a + quad D V ψ b + ∑ v ∈ V, ψ v ^ 2 ≤ (∑ v ∈ V, ψ v) ^ 2 := by
  have key : ∀ u ∈ V,
      ψ u ^ 2 + ∑ w ∈ reach D V u b, ψ u * ψ w + ∑ w ∈ coreach D V u a, ψ u * ψ w
        ≤ ψ u * ∑ w ∈ V, ψ w := by
    intro u hu
    calc ψ u ^ 2 + ∑ w ∈ reach D V u b, ψ u * ψ w + ∑ w ∈ coreach D V u a, ψ u * ψ w
        = ψ u * (ψ u + ∑ w ∈ reach D V u b, ψ w + ∑ w ∈ coreach D V u a, ψ w) := by
          rw [mul_add, mul_add, mul_sum, mul_sum, sq]
      _ ≤ ψ u * ∑ w ∈ V, ψ w := mul_le_mul_of_nonneg_left (weighted_pair free hu hψ) (hψ u hu)
  have hL : ∑ u ∈ V,
      (ψ u ^ 2 + ∑ w ∈ reach D V u b, ψ u * ψ w + ∑ w ∈ coreach D V u a, ψ u * ψ w)
        = quad D V ψ a + quad D V ψ b + ∑ v ∈ V, ψ v ^ 2 := by
    rw [sum_add_distrib, sum_add_distrib, quad_coreach]
    simp only [quad]
    ring
  have hR : ∑ u ∈ V, ψ u * ∑ w ∈ V, ψ w = (∑ v ∈ V, ψ v) ^ 2 := by rw [← sum_mul, sq]
  calc quad D V ψ a + quad D V ψ b + ∑ v ∈ V, ψ v ^ 2 = _ := hL.symm
    _ ≤ ∑ u ∈ V, ψ u * ∑ w ∈ V, ψ w := sum_le_sum key
    _ = _ := hR

/-- **Kernel form.**  For any nonnegative `α` on `0..q` in a `q`-free digraph:
`∑ j, α j * (quad j + quad (q - j)) + (∑ α) * ∑ ψ² ≤ (∑ α) * (∑ ψ)²`.
For `α` symmetric under `j ↦ q - j` the first sum is `2 ψᵀ A_α ψ`. -/
theorem quad_kernel {q : ℕ} {ψ : ℕ → R} (α : ℕ → R) (hα : ∀ j, 0 ≤ α j) (free : QFree D V q)
    (hψ : ∀ v ∈ V, 0 ≤ ψ v) :
    ∑ j ∈ range (q + 1), α j * (quad D V ψ j + quad D V ψ (q - j))
        + (∑ j ∈ range (q + 1), α j) * ∑ v ∈ V, ψ v ^ 2
      ≤ (∑ j ∈ range (q + 1), α j) * (∑ v ∈ V, ψ v) ^ 2 := by
  have h : ∀ j ∈ range (q + 1),
      α j * (quad D V ψ j + quad D V ψ (q - j)) + α j * ∑ v ∈ V, ψ v ^ 2
        ≤ α j * (∑ v ∈ V, ψ v) ^ 2 := by
    intro j hj
    have hj' : j + (q - j) = q := by have := mem_range.mp hj; omega
    have free' : QFree D V (j + (q - j)) := by rw [hj']; exact free
    have := mul_le_mul_of_nonneg_left (quad_pair (ψ := ψ) free' hψ) (hα j)
    rwa [mul_add] at this
  have := sum_le_sum h
  rwa [sum_add_distrib, ← sum_mul, ← sum_mul] at this

end Semiring

/-! ### 3. The order criterion -/

/-- **Order criterion.**  In an `(a + b)`-free digraph, a nonnegative weight with
`c * (∑ ψ)² < n * (ψᵀ A_{≤a} ψ + ψᵀ A_{≤b} ψ)` forces `c + 1 < n`. -/
theorem order_gt_of_quad {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : ℕ} {ψ : ℕ → K} {c : K} (free : QFree D V (a + b)) (hψ : ∀ v ∈ V, 0 ≤ ψ v)
    (h : c * (∑ v ∈ V, ψ v) ^ 2 < (V.card : K) * (quad D V ψ a + quad D V ψ b)) :
    c + 1 < (V.card : K) := by
  have h1 := quad_pair free hψ
  have h2 : (∑ v ∈ V, ψ v) ^ 2 ≤ (V.card : K) * ∑ v ∈ V, ψ v ^ 2 := sq_sum_le_card_mul_sum_sq
  have hn : (0 : K) ≤ (V.card : K) := Nat.cast_nonneg _
  have h3 : (V.card : K) * (quad D V ψ a + quad D V ψ b) + (V.card : K) * ∑ v ∈ V, ψ v ^ 2
      ≤ (V.card : K) * (∑ v ∈ V, ψ v) ^ 2 := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 hn
  have h4 : (c + 1) * (∑ v ∈ V, ψ v) ^ 2 < (V.card : K) * (∑ v ∈ V, ψ v) ^ 2 := by
    rw [add_mul, one_mul]
    linarith
  exact lt_of_mul_lt_mul_right h4 (sq_nonneg _)

/-- The criterion in the form of the note: `Q_sym(ψ) > -1/2` gives `q * r < n`, where
`q = a + b` and `Q_sym(ψ) = n * (quad a + quad b) / (2 (∑ ψ)²) - q r / 2`. -/
theorem ch_of_quad {a b r : ℕ} {ψ : ℕ → ℝ} (free : QFree D V (a + b)) (hψ : ∀ v ∈ V, 0 ≤ ψ v)
    (h : (((a + b) * r : ℕ) - 1 : ℝ) * (∑ v ∈ V, ψ v) ^ 2
      < (V.card : ℝ) * (quad D V ψ a + quad D V ψ b)) :
    (a + b) * r < V.card := by
  have := order_gt_of_quad free hψ h
  rw [sub_add_cancel] at this
  exact_mod_cast this

/-! ### 4. Uniform weight, and the out-degree-one instance -/

/-- Uniform weight: the half-ball count. -/
theorem reach_count {a b : ℕ} (free : QFree D V (a + b)) :
    ∑ u ∈ V, ((reach D V u a).card + (reach D V u b).card) + V.card ≤ V.card ^ 2 := by
  have h := quad_pair (R := ℕ) (ψ := fun _ => 1) free (fun _ _ => Nat.zero_le _)
  simp only [quad, mul_one, one_pow, sum_const, smul_eq_mul] at h
  rw [sum_add_distrib]
  exact h

/-- Uniform criterion in `ℕ`: average half-ball size above `((a + b) * r - 1) / 2` gives the order. -/
theorem order_gt_of_reach_count {a b r : ℕ} (free : QFree D V (a + b))
    (h : (a + b) * r * V.card
      < ∑ u ∈ V, ((reach D V u a).card + (reach D V u b).card) + V.card) :
    (a + b) * r < V.card := by
  have h2 : (a + b) * r * V.card < V.card * V.card := by
    rw [← sq]
    exact lt_of_lt_of_le h (reach_count free)
  exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)

/-- With out-degree at least one and no closed walk of length `1..q`, `k ≤ q` steps reach at least
`k` vertices. -/
theorem reach_card_ge {q : ℕ} (free : QFree D V q) (hout : ∀ v ∈ V, 1 ≤ (outN D V v).card) :
    ∀ k, k ≤ q → ∀ u ∈ V, k ≤ (reach D V u k).card := by
  intro k
  induction k with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro hk u hu
    classical
    obtain ⟨v, hv⟩ := card_pos.mp (hout u hu)
    obtain ⟨hvV, huv⟩ := mem_outN.mp hv
    have hnot : v ∉ reach D V v k := fun h => by
      obtain ⟨_, j, h1, h2, w⟩ := mem_reach.mp h
      exact free v j h1 (by omega) w
    have hsub : insert v (reach D V v k) ⊆ reach D V u (k + 1) := by
      refine insert_subset
        (mem_reach.mpr ⟨hvV, 1, le_refl _, by omega, .step hvV huv (.refl v)⟩) ?_
      intro w hw
      obtain ⟨hwV, j, h1, h2, w'⟩ := mem_reach.mp hw
      exact mem_reach.mpr ⟨hwV, j + 1, by omega, by omega, .step hvV huv w'⟩
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hnot] at h1
    have h2 := ih (by omega) v hvV
    omega

/-- End-to-end instance of the criterion: out-degree one. -/
theorem ch_degree_one {q : ℕ} (hne : V.Nonempty) (free : QFree D V q)
    (hout : ∀ v ∈ V, 1 ≤ (outN D V v).card) : q * 1 < V.card := by
  have hab : q / 2 + (q - q / 2) = q := by omega
  have free' : QFree D V (q / 2 + (q - q / 2)) := by rw [hab]; exact free
  have hge : ∑ _u ∈ V, (q / 2 + (q - q / 2))
      ≤ ∑ u ∈ V, ((reach D V u (q / 2)).card + (reach D V u (q - q / 2)).card) :=
    sum_le_sum fun u hu => add_le_add (reach_card_ge free hout _ (by omega) u hu)
      (reach_card_ge free hout _ (by omega) u hu)
  rw [sum_const, smul_eq_mul] at hge
  have hpos := card_pos.mpr hne
  have := order_gt_of_reach_count (r := 1) free' (by rw [mul_one, mul_comm]; omega)
  rwa [hab] at this

/-! ### 5. Ring induction -/

/-- Caccetta–Häggkvist at cutoff `q` and minimum out-degree `d`, vertex-set form
(the body of `LeanCH.AboveDiagonal.CHdegAt`). -/
def CHAt (q d : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty →
    (∀ v ∈ W, d ≤ (outN D W v).card) → QFree D W q → q * d < W.card

/-- **Layer floor.**  If every vertex of `B` has at least `r` out-neighbours in `B ∪ T` and CH holds
at cutoff `q` for every degree below `r`, then `q * (r - |T|) + 1 ≤ |B|`. -/
theorem layer_floor {q r : ℕ} {B T : Finset ℕ} (IH : ∀ d, 1 ≤ d → d < r → CHAt q d)
    (free : QFree D B q) (hB : B.Nonempty) (hT : T.Nonempty)
    (hdeg : ∀ v ∈ B, r ≤ (outN D (B ∪ T) v).card) :
    q * (r - T.card) + 1 ≤ B.card := by
  have hBpos := card_pos.mpr hB
  by_cases hr : r ≤ T.card
  · rw [Nat.sub_eq_zero_of_le hr]
    omega
  · have hTpos := card_pos.mpr hT
    have hd : ∀ v ∈ B, r - T.card ≤ (outN D B v).card := by
      intro v hv
      have hsub : outN D (B ∪ T) v ⊆ outN D B v ∪ T := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_outN.mp hz
        rcases mem_union.mp hz1 with h | h
        · exact mem_union_left _ (mem_outN.mpr ⟨h, hz2⟩)
        · exact mem_union_right _ h
      have h1 := card_le_card hsub
      have h2 := card_union_le (outN D B v) T
      have h3 := hdeg v hv
      omega
    have := IH (r - T.card) (by omega) (by omega) D B hB hd free
    omega

/-- **Ring count.**  Layers `B i` with targets `T i`, `∑ |T i| ≤ ∑ |B i|`:
`m * (q * r + 1) ≤ (q + 1) * ∑ |B i|`. -/
theorem ring_count {ι : Type*} [Fintype ι] {q r : ℕ} (B T : ι → Finset ℕ)
    (IH : ∀ d, 1 ≤ d → d < r → CHAt q d)
    (free : ∀ i, QFree D (B i) q) (hB : ∀ i, (B i).Nonempty) (hT : ∀ i, (T i).Nonempty)
    (hdeg : ∀ i, ∀ v ∈ B i, r ≤ (outN D (B i ∪ T i) v).card)
    (hTB : ∑ i, (T i).card ≤ ∑ i, (B i).card) :
    Fintype.card ι * (q * r + 1) ≤ (q + 1) * ∑ i, (B i).card := by
  have h1 : ∀ i ∈ (univ : Finset ι), q * r + 1 ≤ (B i).card + q * (T i).card := by
    intro i _
    have h := layer_floor IH (free i) (hB i) (hT i) (hdeg i)
    have h2 : q * r ≤ q * (r - (T i).card) + q * (T i).card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h3 := sum_le_sum h1
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum] at h3
  have h4 := Nat.mul_le_mul_left q hTB
  calc Fintype.card ι * (q * r + 1) ≤ ∑ i, (B i).card + q * ∑ i, (T i).card := h3
    _ ≤ ∑ i, (B i).card + q * ∑ i, (B i).card := by omega
    _ = (q + 1) * ∑ i, (B i).card := by ring

/-- **Ring induction, permutation form.**  Out-arcs of `B i` stay in `B i ∪ B (σ i)`, `σ` any
permutation of at least `q + 1` layers. -/
theorem ring_perm {ι : Type*} [Fintype ι] {q r : ℕ} (σ : Equiv.Perm ι) (B : ι → Finset ℕ)
    (IH : ∀ d, 1 ≤ d → d < r → CHAt q d)
    (free : ∀ i, QFree D (B i) q) (hB : ∀ i, (B i).Nonempty)
    (hdeg : ∀ i, ∀ v ∈ B i, r ≤ (outN D (B i ∪ B (σ i)) v).card)
    (hm : q + 1 ≤ Fintype.card ι) :
    q * r < ∑ i, (B i).card := by
  have h := ring_count B (fun i => B (σ i)) IH free hB (fun i => hB (σ i)) hdeg
    (le_of_eq (Equiv.sum_comp σ (fun i => (B i).card)))
  have h2 : (q + 1) * (q * r + 1) ≤ (q + 1) * ∑ i, (B i).card :=
    (Nat.mul_le_mul_right _ hm).trans h
  have := Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos q)
  omega

/-- **Layered ring theorem** (Theorem 2.5 of the note, for any permutation of the layers and without
partition or regularity): disjoint nonempty layers inside a `q`-free `W`, each vertex of `B i` with
at least `r` out-neighbours in `B i ∪ B (σ i)`, at least `q + 1` layers. -/
theorem layered_ring {ι : Type*} [Fintype ι] {q r : ℕ} {W : Finset ℕ} (σ : Equiv.Perm ι)
    (B : ι → Finset ℕ) (IH : ∀ d, 1 ≤ d → d < r → CHAt q d)
    (free : QFree D W q) (hsub : ∀ i, B i ⊆ W) (hB : ∀ i, (B i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hdeg : ∀ i, ∀ v ∈ B i, r ≤ (outN D (B i ∪ B (σ i)) v).card)
    (hm : q + 1 ≤ Fintype.card ι) :
    q * r < W.card := by
  have h := ring_perm σ B IH (fun i => free.mono_set (hsub i)) hB hdeg hm
  have h2 : ∑ i, (B i).card ≤ W.card := by
    rw [← card_biUnion (fun i _ j _ hij => hdisj i j hij)]
    exact card_le_card (biUnion_subset.mpr fun i _ => hsub i)
  omega

/-! ### 6. Equality case: all pairs tight -/

/-- Pair law with the uniform weight, in cardinalities. -/
theorem pair_card {a b u : ℕ} (free : QFree D V (a + b)) (hu : u ∈ V) :
    1 + (reach D V u b).card + (coreach D V u a).card ≤ V.card := by
  have h := weighted_pair (R := ℕ) (ψ := fun _ => 1) free hu (fun _ _ => Nat.zero_le _)
  simpa using h

/-- Double count in cardinalities. -/
theorem sum_coreach_card (k : ℕ) :
    ∑ u ∈ V, (coreach D V u k).card = ∑ u ∈ V, (reach D V u k).card := by
  have h := quad_coreach (D := D) (V := V) (fun _ => (1 : ℕ)) k
  simpa [quad] using h

/-- **Equality case.**  If the uniform half-ball count reaches `n²`, the pair law is an equality at
every vertex: `u`, the vertices within `b` steps after `u` and the vertices within `a` steps before
`u` partition `V`. -/
theorem pair_tight_of_count {a b : ℕ} (free : QFree D V (a + b))
    (h : V.card ^ 2 ≤ ∑ u ∈ V, ((reach D V u a).card + (reach D V u b).card) + V.card) :
    ∀ u ∈ V, insert u (reach D V u b ∪ coreach D V u a) = V := by
  classical
  intro u hu
  obtain ⟨h1, h2, h3⟩ := pair_disjoint u free
  have hsub : insert u (reach D V u b ∪ coreach D V u a) ⊆ V :=
    insert_subset hu (union_subset reach_subset coreach_subset)
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_insert_of_notMem (by simp [h1, h2]), card_union_of_disjoint h3]
  by_contra hlt
  have hlt' : 1 + (reach D V u b).card + (coreach D V u a).card < V.card := by omega
  have hsum : ∑ v ∈ V, (1 + (reach D V v b).card + (coreach D V v a).card) < ∑ _v ∈ V, V.card :=
    sum_lt_sum (fun v hv => pair_card free hv) ⟨u, hu, hlt'⟩
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_coreach_card, sum_const,
    smul_eq_mul, mul_one] at hsum
  rw [sum_add_distrib, sq] at h
  omega

/-- The ball of radius `k` is `u` together with the vertices reached in `1..k` steps. -/
theorem ball_subset_insert_reach {u k : ℕ} : ball D V u k ⊆ insert u (reach D V u k) := by
  intro w hw
  obtain ⟨hwV, j, hj, wk⟩ := mem_ball.mp hw
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    cases wk
    exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_reach.mpr ⟨hwV, j, hpos, hj, wk⟩)

/-- Out-degree two: `k ≤ q` steps reach at least `2k` vertices (from `ball_growth`). -/
theorem reach_card_ge_two {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    (hout : ∀ v ∈ V, 2 ≤ (outN D V v).card) :
    ∀ k, k ≤ q → ∀ u ∈ V, 2 * k ≤ (reach D V u k).card := by
  intro k hk u hu
  have h1 := ball_growth q hq D V free hout u hu k hk
  have h2 := card_le_card (ball_subset_insert_reach (D := D) (V := V) (u := u) (k := k))
  have h3 := card_insert_le u (reach D V u k)
  omega

/-- Out-degree two through the uniform criterion. -/
theorem ch_degree_two {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    (hout : ∀ v ∈ V, 2 ≤ (outN D V v).card) (hne : V.Nonempty) : q * 2 < V.card := by
  have hab : q / 2 + (q - q / 2) = q := by omega
  have free' : QFree D V (q / 2 + (q - q / 2)) := by rw [hab]; exact free
  have hge : ∑ _u ∈ V, (2 * (q / 2) + 2 * (q - q / 2))
      ≤ ∑ u ∈ V, ((reach D V u (q / 2)).card + (reach D V u (q - q / 2)).card) :=
    sum_le_sum fun u hu => add_le_add (reach_card_ge_two hq free hout _ (by omega) u hu)
      (reach_card_ge_two hq free hout _ (by omega) u hu)
  rw [sum_const, smul_eq_mul] at hge
  have hpos := card_pos.mpr hne
  have h2 : (q / 2 + (q - q / 2)) * 2 * V.card = V.card * (2 * (q / 2) + 2 * (q - q / 2)) := by ring
  have := order_gt_of_reach_count (r := 2) free' (by rw [h2]; omega)
  rwa [hab] at this

/-- **Rigidity at out-degree two.**  A digraph with all out-degrees at least two, no closed walk of
length `1..a + b`, and exactly `2 (a + b) + 1` vertices has every pair tight: each vertex sees every
other vertex within `b` steps after it or within `a` steps before it. -/
theorem tight_degree_two {a b : ℕ} (hq : 1 ≤ a + b) (free : QFree D V (a + b))
    (hout : ∀ v ∈ V, 2 ≤ (outN D V v).card) (hn : V.card = 2 * (a + b) + 1) :
    ∀ u ∈ V, insert u (reach D V u b ∪ coreach D V u a) = V := by
  apply pair_tight_of_count free
  have hge : ∑ _u ∈ V, (2 * a + 2 * b)
      ≤ ∑ u ∈ V, ((reach D V u a).card + (reach D V u b).card) :=
    sum_le_sum fun u hu => add_le_add (reach_card_ge_two hq free hout a (by omega) u hu)
      (reach_card_ge_two hq free hout b (by omega) u hu)
  rw [sum_const, smul_eq_mul] at hge
  have h2 : V.card ^ 2 = V.card * (2 * a + 2 * b) + V.card := by rw [hn]; ring
  omega

end LeanCH.BallQuadratic

/-- info: 'LeanCH.BallQuadratic.order_gt_of_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BallQuadratic.order_gt_of_quad

/-- info: 'LeanCH.BallQuadratic.quad_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BallQuadratic.quad_kernel

/-- info: 'LeanCH.BallQuadratic.ch_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BallQuadratic.ch_degree_one

/-- info: 'LeanCH.BallQuadratic.layered_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BallQuadratic.layered_ring

/-- info: 'LeanCH.BallQuadratic.tight_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BallQuadratic.tight_degree_two
