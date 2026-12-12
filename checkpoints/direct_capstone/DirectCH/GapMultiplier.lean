import checkpoints.direct_capstone.DirectCH.GapLiteral

/-! # Supporting the price of nonedges on the tight rows

At a positive minimum with outgoing floor one, every perturbation
preserving the tight rows has nonnegative first variation. Signed
minimax represents this linear functional by a nonnegative combination
of the tight rows.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h z p : V → ℝ}

private lemma signed_mix {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (M : I → J → ℝ) (test : ∀ x : J → ℝ, ∃ i, 0 ≤ ∑ j, M i j * x j) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ j, (∑ i, p i * M i j) = 0 := by
  let N := fun (i : I) (a : J × Bool) => if a.2 then M i a.1 else - M i a.1
  have mixed (x : J × Bool → ℝ) (_ : ∀ a, 0 ≤ x a) :
      ∃ i, 0 ≤ ∑ a, N i a * x a := by
    obtain ⟨i, good⟩ := test (fun j => x (j, true) - x (j, false))
    refine ⟨i, good.trans_eq ?_⟩
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    simp [N, sub_eq_add_neg]
    ring
  obtain ⟨p, nn, tot, q⟩ := (Endpoint.minimax N).mp mixed
  refine ⟨p, nn, tot, fun j => le_antisymm ?_ ?_⟩
  · simpa [N, sum_neg_distrib] using q (j, false)
  · simpa [N] using q (j, true)

lemma gap_symm (D : V → V → Prop) [DecidableRel D] (i j : V) (h : (i, j) ∈ gaps D) :
    (j, i) ∈ gaps D := by
  obtain ⟨d, x, y⟩ := mem_gaps.mp h
  exact mem_gaps.mpr ⟨d.symm, y, x⟩

def chargeAt (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ rowSet (gaps D) i, w j

theorem sum_rows_cross (p w : V → ℝ) (X : Finset (V × V)) :
    (∑ i, p i * ∑ j ∈ rowSet X i, w j) = crossMass p w X := by
  rw [crossMass, ← univ_inter X, ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
  simp only [rowSet, sum_filter, mul_sum, mul_ite, mul_zero, mem_filter, mem_univ, true_and]

theorem sum_chargeAt (D : V → V → Prop) [DecidableRel D] (p w : V → ℝ) :
    (∑ i, p i * chargeAt D w i) = crossMass p w (gaps D) := sum_rows_cross _ _ _

theorem self_chargeAt (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    (∑ i, w i * chargeAt D w i) = pairMass w (gaps D) := sum_chargeAt D w w

theorem flip_chargeAt (D : V → V → Prop) [DecidableRel D] (p w : V → ℝ) :
    (∑ i, p i * chargeAt D w i) = ∑ i, w i * chargeAt D p i := by
  rw [sum_chargeAt, sum_chargeAt]
  refine sum_bij (fun e _ => e.swap) (fun e he => gap_symm D _ _ he)
    (fun _ _ _ _ eq => Prod.swap_injective eq) ?_ (fun e _ => mul_comm _ _)
  exact fun e he => ⟨e.swap, gap_symm D _ _ he, Prod.swap_swap e⟩

/-- The multiplier vanishes on all rows with slack. -/
structure Dual (D : V → V → Prop) [DecidableRel D] (w h : V → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  floor : ∀ i, 1 ≤ ∑ j ∈ outN D i, w j
  nn : ∀ i, 0 ≤ h i
  total : (∑ i, h i) = pairMass w (gaps D)
  active : ∀ i, 0 < h i → (∑ j ∈ outN D i, w j) = 1
  bill : ∀ i, (∑ j ∈ inN D i, h j) = chargeAt D w i

variable {X : Finset (V × V)}

private lemma support_test (sym : ∀ i j, (i, j) ∈ X → (j, i) ∈ X) (f : Feasible D 1 w) (pos : ∀ i, 0 < w i)
    (best : ∀ u, Feasible D 1 u → pairMass w X ≤ pairMass u X)
    (x : V → ℝ) (t : ℝ)
    (lo : ∀ i, (∑ j ∈ outN D i, w j) = 1 → t ≤ ∑ j ∈ outN D i, x j) :
    t * pairMass w X ≤ ∑ i, (∑ j ∈ rowSet X i, w j) * x i := by
  let z := fun i => x i - t * w i
  have allow (i) (_ : 0 < w i) (tight : (∑ j ∈ outN D i, w j) = 1) :
      0 ≤ ∑ j ∈ outN D i, z j := by
    simpa only [z, sum_sub_distrib, ← mul_sum, tight, mul_one, sub_nonneg] using lo i tight
  have d := optimal_direction sym f best
    (fun i hi => ((pos i).ne hi.symm).elim) allow
  rw [← sum_rows_cross] at d
  rw [pair_rows, mul_sum]
  simp only [z, sub_mul, mul_assoc, sum_sub_distrib, sub_nonneg] at d
  exact d.trans_eq (sum_congr rfl fun i _ => mul_comm _ _)

theorem multipliers [Nonempty V] (sym : ∀ i j, (i, j) ∈ X → (j, i) ∈ X)
    (paid : 0 < pairMass w X) (f : Feasible D 1 w)
    (pos : ∀ i, 0 < w i)
    (best : ∀ u, Feasible D 1 u → pairMass w X ≤ pairMass u X) :
    ∃ h : V → ℝ, (∀ i, 0 ≤ h i) ∧ (∑ i, h i) = pairMass w X ∧
      (∀ i, 0 < h i → (∑ j ∈ outN D i, w j) = 1) ∧
      ∀ j, (∑ i ∈ inN D j, h i) = ∑ i ∈ rowSet X j, w i := by
  let g := pairMass w X
  have gp : 0 < g := paid
  let T := univ.filter fun i => (∑ j ∈ outN D i, w j) = 1
  have ne : T.Nonempty := by
    by_contra no
    have h := support_test sym f pos best (fun _ => 0) 1
      (fun i hi => (no ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim)
    exact gp.not_ge (by simpa [g] using h)
  let _ : Nonempty T := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  let M := fun (i : T) j => (∑ k ∈ rowSet X j, w k) - if D i.1 j then g else 0
  have test (x : V → ℝ) : ∃ i, 0 ≤ ∑ j, M i j * x j := by
    obtain ⟨k, hk, least⟩ := exists_min_image T (fun i => ∑ j ∈ outN D i, x j) ne
    have le := support_test sym f pos best x (∑ j ∈ outN D k, x j)
      (fun i hi => least i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    refine ⟨⟨k, hk⟩, ?_⟩
    simp only [M, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sub_nonneg]
    rw [mul_comm] at le
    simpa only [g, outN, sum_filter, mul_sum, mul_ite, mul_zero] using le
  obtain ⟨p, pn, pt, eq⟩ := signed_mix M test
  let z (i : V) : ℝ := if hi : i ∈ T then p ⟨i, hi⟩ * g else 0
  have zero (i) (hi : i ∉ T) : z i = 0 := dite_eq_right hi
  have val (i : T) : z i.1 = p i * g := dite_eq_left i.2
  refine ⟨z, fun i => ?_, ?_, fun i hi => ?_, fun j => ?_⟩
  · unfold z
    split
    · exact mul_nonneg (pn _) gp.le
    · exact le_rfl
  · rw [← sum_subset (subset_univ T) (f := z) (fun i _ hi => zero i hi), ← sum_coe_sort]
    simp only [val, ← sum_mul, pt, one_mul, g]
  · have ti : i ∈ T := Classical.byContradiction fun n => hi.ne (zero i n).symm
    exact (mem_filter.mp ti).2
  · rw [inN, sum_filter, ← sum_subset (subset_univ T)
      (f := fun i => if D i j then z i else 0) (fun i _ hi => by simp [zero i hi]),
      ← sum_coe_sort]
    have ej := eq j
    simp only [M, mul_sub, mul_ite, mul_zero, sum_sub_distrib, ← sum_mul,
      pt, one_mul, sub_eq_zero] at ej
    simpa only [val] using ej.symm

theorem dual_at_minimum [Nonempty V] (hf : IsQFree D 3) (f : Feasible D 1 w)
    (pos : ∀ i, 0 < w i)
    (best : ∀ u, Feasible D 1 u → pairMass w (gaps D) ≤ pairMass u (gaps D)) :
    ∃ h, Dual D w h := by
  let g := pairMass w (gaps D)
  have gp : 0 < g := by
    have c := gap_bound (a := 171351 / 500000) hf zero_lt_one f
      (by norm_num) (by norm_num) (by norm_num [cubic])
    unfold g
    linarith only [c]
  obtain ⟨h, nn, total, active, bill⟩ := multipliers (gap_symm D) gp f pos best
  exact ⟨h, pos, fun i => f.2.2 i (pos i), nn, total, active, bill⟩

end
end LeanCH.DirectCapstone.PathPrune.Cost
