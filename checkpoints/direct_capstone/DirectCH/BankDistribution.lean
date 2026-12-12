import checkpoints.direct_capstone.DirectCH.OppositeBanks
import checkpoints.direct_capstone.DirectCH.ShiftInverse
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # A common distribution on nonedges for a shifted failure

The weighted count of opposite two-step paths has a positive margin even
for weak shifted loads. The margin is uniform on the cone, so finite
minimax can use a single distribution for all the columns of the inverse.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
open scoped Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

namespace BankCount

omit [DecidableEq V] in
/-- If a vertex has an exit, the row at that exit cannot use its price.
In units of total mass three, no one price exceeds two. -/
lemma shifted_cap (hf : IsQFree D 3) (ex : ∀ i, ∃ j, D i j)
    (a : V → ℝ) (nn : ∀ i, 0 ≤ a i) (total : ∑ i, a i = 3)
    (row : ∀ i, 3 ≤ a i + 3 * ∑ j ∈ outN D i, a j) (i : V) :
    a i ≤ 2 := by
  classical
  obtain ⟨j, ij⟩ := ex i
  have ji : j ≠ i := fun h => isQFree_irrefl (by decide) hf i (h ▸ ij)
  have ne : i ∉ insert j (outN D j) := by
    simp [ji.symm, mem_outN, isQFree_asym (by decide) hf ij]
  have le := sum_le_univ_sum_of_nonneg (f := a) (s := insert i (insert j (outN D j))) nn
  rw [total, sum_insert ne, sum_insert (by simp [mem_outN, isQFree_irrefl (by decide) hf j])] at le
  linarith only [le, row j, nn j]

/-- The loss of up to one third of the price at each row is paid for by
the diagonal terms in the two internal arc counts. -/
theorem shifted_excess (hf : IsQFree D 3) (ex : ∀ i, ∃ j, D i j)
    (a : V → ℝ) (nn : ∀ i, 0 ≤ a i) (total : ∑ i, a i = 3)
    (row : ∀ i, 3 ≤ a i + 3 * ∑ j ∈ outN D i, a j) :
    (∑ i, a i ^ 2) ≤ 9 * bankExcess D a := by
  rw [excess_identity hf, total, mul_sum]
  refine sum_le_sum fun x _ => ?_
  let r := ∑ j ∈ outN D x, a j
  have high : r ≤ 3 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => nn j)).trans_eq total
  have reach : 3 * r - (∑ z ∈ outN D x, a z ^ 2) ≤
      3 * (∑ z ∈ outN D x, a z * ∑ y ∈ outN D z, a y) := by
    unfold r
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun z _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (row z) (nn z)]
  have cap := PairSelection.internal_bound_nonneg hf nn (outN D x)
  change 2 * innerArcs D a x + _ ≤ r ^ 2 at cap
  have root : 3 ≤ a x + 3 * r := row x
  have poly := mul_nonneg (sub_nonneg.mpr root)
    (show 0 ≤ 9 + a x - 3 * r by linarith only [high, nn x])
  have self := mul_nonneg (nn x) (sub_nonneg.mpr (shifted_cap hf ex a nn total row x))
  have step : a x ≤ 9 * (2 * ((∑ z ∈ outN D x, a z * ∑ y ∈ outN D z, a y) -
      innerArcs D a x) + 2 * r + a x - 3) := by
    linarith only [reach, cap, poly, self,
      sum_nonneg (s := outN D x) (fun z _ => sq_nonneg (a z))]
  rw [sq, mul_left_comm (9 : ℝ)]
  exact mul_le_mul_of_nonneg_left step (nn x)

/-- A strict quantitative gap, uniform over the full cone of weak
shifted loads, including weights with a zero coordinate. -/
theorem shifted_pair (hf : IsQFree D 3) (ex : ∀ i, ∃ j, D i j)
    (a : V → ℝ) (nn : ∀ i, 0 ≤ a i) (total : ∑ i, a i = 3)
    (row : ∀ i, 3 ≤ a i + 3 * ∑ j ∈ outN D i, a j) :
    ∃ x y, y ∈ nonAdj D x ∧
      3 * (Fintype.card V : ℝ) + 1 <
        3 * (Fintype.card V : ℝ) * ∑ v ∈ bankPair D x y, a v := by
  let m := (Fintype.card V : ℝ)
  have mp : 0 ≤ m := by unfold m; positivity
  have cs : 9 ≤ m * ∑ i, a i ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℝ)) a
    norm_num [total] at h
    exact h
  have sqpos : 0 < ∑ i, a i ^ 2 := by
    by_contra! h
    linarith only [cs, mul_nonpos_of_nonneg_of_nonpos mp h]
  have ne : (∑ i, a i * ∑ j ∈ nonAdj D i, a j) < 3 := by
    have bound := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (row i) (nn i)
    simp only [mul_add, sum_add_distrib, ← sum_mul, mul_left_comm (a _) (3 : ℝ), ← mul_sum,
      ← sq, total] at bound
    rw [nonedge_sum hf, total]
    linarith only [bound, sqpos]
  by_contra! small
  have le : 3 * m * bankExcess D a ≤ ∑ i, a i * ∑ j ∈ nonAdj D i, a j := by
    unfold bankExcess
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm, mul_sum]
    apply mul_le_mul_of_nonneg_left _ (nn x)
    refine sum_le_sum fun y hy => ?_
    rw [mul_left_comm]
    apply mul_le_of_le_one_right (nn y)
    unfold m
    linarith only [small x y hy]
  linarith only [le.trans_lt ne, cs, mul_le_mul_of_nonneg_left
    (shifted_excess hf ex a nn total row) mp]

/-- Homogeneous version at any total mass. -/
theorem scaled_pair (hf : IsQFree D 3) (ex : ∀ i, ∃ j, D i j)
    (z : V → ℝ) (nn : ∀ i, 0 ≤ z i) (pos : 0 < ∑ i, z i)
    (row : ∀ i, 0 ≤ (shiftMat D 3 *ᵥ z) i) :
    ∃ x y, y ∈ nonAdj D x ∧
      (3 * (Fintype.card V : ℝ) + 1) * (∑ j, z j) <
        9 * (Fintype.card V : ℝ) * ∑ v ∈ bankPair D x y, z v := by
  let t := 3 / ∑ j, z j
  have tp : 0 < t := div_pos (by norm_num) pos
  have eq : t * ∑ j, z j = 3 := div_mul_cancel₀ _ pos.ne'
  have total : ∑ j, t * z j = 3 := by rwa [← mul_sum]
  have rows (i : V) : 3 ≤ t * z i + 3 * ∑ j ∈ outN D i, t * z j := by
    rw [← mul_sum]
    have h := row i
    norm_num [shiftMat_load] at h
    linarith only [eq, mul_le_mul_of_nonneg_left h tp.le]
  obtain ⟨x, y, ne, h⟩ := shifted_pair hf ex _ (fun i => mul_nonneg tp.le (nn i)) total rows
  refine ⟨x, y, ne, ?_⟩
  rw [← mul_sum] at h
  apply lt_of_mul_lt_mul_left _ tp.le
  rw [mul_left_comm t, eq]
  linarith only [h]

end BankCount

/-- Ordered nonedges. The two directions use the same union of banks. -/
abbrev Missing (D : V → V → Prop) [DecidableRel D] :=
  {p : V × V // p.2 ∈ nonAdj D p.1}

/-- Intermediate vertices in either direction at an ordered nonedge. -/
def via (e : Missing D) : Finset V := bankPair D e.val.1 e.val.2

namespace ShiftFirst

variable [Nonempty V] (F : ShiftFirst D 3)
include F

omit [DecidableEq V] [Nonempty V] in
private lemma exit (i : V) : ∃ j, D i j := by
  obtain ⟨w, pos, bad⟩ := F.strict
  by_contra! none
  have empty : outN D i = ∅ := by ext j; simp [mem_outN, none j]
  have b := bad i
  rw [empty, sum_empty, mul_zero, add_zero] at b
  exact b.not_ge (single_le_sum (s := univ) (f := w) (fun j _ => (pos j).le) (mem_univ i))

private lemma test_load (x : V → ℝ) (nn : ∀ j, 0 ≤ x j) (nz : x ≠ 0) :
    ∃ e : Missing D,
      (3 * (Fintype.card V : ℝ) + 1) * (∑ j, (shiftInverse D 3 *ᵥ x) j) <
        9 * (Fintype.card V : ℝ) * ∑ v ∈ via e, (shiftInverse D 3 *ᵥ x) v := by
  let z := shiftInverse D 3 *ᵥ x
  have hz : shiftMat D 3 *ᵥ z = x := by
    rw [show z = shiftInverse D 3 *ᵥ x from rfl, Matrix.mulVec_mulVec, F.mul_inverse,
      Matrix.one_mulVec]
  have weak : ∀ j, 0 ≤ (shiftMat D 3 *ᵥ z) j := by rwa [hz]
  have nonneg := F.signed_nonneg _ weak
  have pos : 0 < ∑ i, z i := by
    by_contra! le
    have eq := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => nonneg j)).mp
      (le.antisymm (sum_nonneg (fun j _ => nonneg j)))
    have zero : z = 0 := funext fun j => eq j (mem_univ j)
    exact nz (by rw [← hz, zero, Matrix.mulVec_zero])
  obtain ⟨i, j, ne, h⟩ := BankCount.scaled_pair F.free F.exit _ nonneg pos weak
  exact ⟨⟨(i, j), ne⟩, h⟩

/-- A common distribution covers more than a third of every inverse
column. Both the choice of distribution and the margin are independent
of the column. -/
theorem bank_distribution :
    ∃ p : Missing D → ℝ, (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1 ∧
      ∀ j, (3 * (Fintype.card V : ℝ) + 1) * (∑ i, shiftInverse D 3 i j) ≤
        9 * (Fintype.card V : ℝ) * ∑ e, p e * ∑ v ∈ via e, shiftInverse D 3 v j := by
  let P := shiftInverse D 3
  let m := (Fintype.card V : ℝ)
  let M := fun (e : Missing D) (j : V) =>
    9 * m * (∑ v ∈ via e, P v j) - (3 * m + 1) * (∑ v, P v j)
  obtain ⟨e₀, _⟩ := F.test_load (fun _ => 1) (fun _ => zero_le_one)
    (fun h => one_ne_zero (congrFun h (Classical.arbitrary V)))
  let : Nonempty (Missing D) := ⟨e₀⟩
  have test (x : V → ℝ) (nn : ∀ i, 0 ≤ x i) : ∃ e, 0 ≤ ∑ j, M e j * x j := by
    by_cases zero : x = 0
    · exact ⟨e₀, by simp [zero]⟩
    obtain ⟨e, good⟩ := F.test_load _ nn zero
    refine ⟨e, ?_⟩
    have swap (S : Finset V) : ∑ j, (∑ i ∈ S, P i j) * x j =
        ∑ i ∈ S, (P *ᵥ x) i := by
      simp only [sum_mul, Matrix.mulVec, dotProduct]
      rw [sum_comm]
    simp only [M, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, swap]
    rw [← mul_assoc]
    exact sub_nonneg.mpr good.le
  obtain ⟨p, hp, h1, col⟩ := (Endpoint.minimax M).mp test
  refine ⟨p, hp, h1, fun j => ?_⟩
  have h := col j
  simp only [M, mul_sub, sum_sub_distrib, mul_left_comm (p _) (9 * m), ← mul_sum,
    ← sum_mul, h1, one_mul] at h
  exact sub_nonneg.mp h

end ShiftFirst

end
end LeanCH.DirectCapstone.UnitLoads
