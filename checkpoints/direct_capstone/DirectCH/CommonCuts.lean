import checkpoints.direct_capstone.DirectCH.SeymourClones
import checkpoints.direct_capstone.DirectCH.ShiftMinimal

/-! # One distribution on vertices for both orientations

The expansion inequality at singletons and the inverse lower bound on
essential arcs control the reverse slack with the forward Seymour dual.
The same law then sees more than a third of the weight of every nonzero
sum of weak loads in the two orientations on closed nonneighborhoods.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
open scoped Matrix
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {p : V → ℝ}

namespace Pressure

/-- The weight of a vertex together with its nonneighbors. -/
def closedMissing (D : V → V → Prop) [DecidableRel D] (z : V → ℝ) (i : V) : ℝ :=
  z i + ∑ j ∈ nonAdj D i, z j

omit [DecidableEq V] in
private lemma pair_swap (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) :
    (∑ i, x i * incoming D y i) = ∑ i, y i * outgoing D x i := by
  simp only [incoming, outgoing, inN, outN, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> ring

private lemma partition (hf : IsQFree D 3) (z : V → ℝ) (i : V) :
    closedMissing D z i + outgoing D z i + incoming D z i = ∑ j, z j := by
  unfold closedMissing
  rw [show z i = ∑ j, if j = i then z j else 0 by simp]
  simp only [outgoing, incoming, outN, inN, nonAdj, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : j = i
  · subst j
    simp [isQFree_irrefl (by decide) hf i]
  by_cases e : D i j
  · simp [e, eq, isQFree_asym (by decide) hf e]
  by_cases d : D j i <;> simp [d, e, eq]

lemma closedMissing_add (D : V → V → Prop) [DecidableRel D] (x y : V → ℝ) (i : V) :
    closedMissing D (x + y) i = closedMissing D x i + closedMissing D y i := by
  simp only [closedMissing, Pi.add_apply, sum_add_distrib]
  ring

namespace Dual
variable (P : Dual D p)
include P

omit [DecidableEq V] in
private lemma average (z : V → ℝ) (nn : ∀ i, 0 ≤ z i) :
    (∑ i, p i * z i) + 2 * (∑ i, p i * outgoing D z i) +
      (∑ i, p i * incoming D z i) ≤ ∑ i, z i := by
  have cap (i : V) (_ : i ∈ univ) : p i * z i + 2 * (z i * incoming D p i) +
      z i * outgoing D p i ≤ z i := by
    have h := P.slack i
    unfold loss at h
    linarith only [mul_nonneg (nn i) h]
  have h := sum_le_sum cap
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, pair_swap D z p, ← pair_swap D p z] at h
  exact h

private lemma closed (hf : IsQFree D 3) (z : V → ℝ) :
    (∑ i, p i * closedMissing D z i) + (∑ i, p i * outgoing D z i) +
      (∑ i, p i * incoming D z i) = ∑ i, z i := by
  have h := sum_congr (s₁ := univ) rfl fun i _ => congrArg (p i * ·) (partition hf z i)
  simpa only [mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul] using h

/-- Forward weak loads receive an extra two thirds of the direct price. -/
theorem forward_cut (F : ShiftFirst D 3) [Nonempty V] (z : V → ℝ)
    (weak : ∀ i, 0 ≤ (shiftMat D 3 *ᵥ z) i) :
    (∑ i, z i) + 2 * (∑ i, p i * z i) ≤ 3 * ∑ i, p i * closedMissing D z i := by
  have le (i : V) (_ : i ∈ univ) : p i * (∑ j, z j) ≤
      p i * z i + 3 * (p i * outgoing D z i) := by
    have h := weak i
    rw [shiftMat_load, Nat.cast_ofNat] at h
    unfold outgoing
    linarith only [mul_nonneg (P.nn i) h]
  have b := sum_le_sum le
  rw [← sum_mul, P.total, one_mul, sum_add_distrib, ← mul_sum] at b
  linarith only [b, P.average z (F.signed_nonneg z weak), P.closed F.free z]

/-- Every reverse slack is paid for by outgoing neighbors. The singleton
case of expansion lets the same distribution pay for its own slack. -/
theorem reverse_budget [Nonempty V] (F : ShiftMinimal D 3)
    (cover : ∀ i, p i ≤ incoming D p i) (v : V → ℝ) (nn : ∀ i, 0 ≤ v i) :
    (∑ i, p i * v i) ≤ 3 * ∑ i, p i * ((shiftInverse D 3)ᵀ *ᵥ v) i := by
  calc
    _ ≤ ∑ i, v i * incoming D p i := sum_le_sum fun i _ => by
      rw [mul_comm (p i)]
      exact mul_le_mul_of_nonneg_left (cover i) (nn i)
    _ = ∑ i, p i * outgoing D v i := pair_swap D v p
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h := F.outgoing_le v nn i
      rw [Nat.cast_ofNat] at h
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (P.nn i)

/-- The reverse cone receives a smaller but still positive bonus. -/
theorem reverse_cut [Nonempty V] (F : ShiftMinimal D 3)
    (cover : ∀ i, p i ≤ incoming D p i) (z : V → ℝ)
    (weak : ∀ i, 0 ≤ (shiftMat (revAdj D) 3 *ᵥ z) i) :
    2 * (∑ i, z i) + (∑ i, p i * z i) ≤ 6 * ∑ i, p i * closedMissing D z i := by
  let v := shiftMat (revAdj D) 3 *ᵥ z
  have paid := P.reverse_budget F cover v weak
  have back : (shiftInverse D 3)ᵀ *ᵥ v = z := by
    unfold v
    rw [← shiftInverse_reverse, Matrix.mulVec_mulVec, F.reverse.toShiftFirst.inverse_mul,
      Matrix.one_mulVec]
  have eq (i : V) : p i * v i =
      p i * z i + 3 * (p i * incoming D z i) - p i * (∑ j, z j) := by
    have h : v i = z i + 3 * incoming D z i - ∑ j, z j := by
      unfold v
      rw [shiftMat_load, Nat.cast_ofNat]
      rfl
    rw [h]
    ring
  rw [back, sum_congr rfl (fun i _ => eq i), sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_mul, P.total, one_mul] at paid
  have nn := F.reverse.toShiftFirst.signed_nonneg z weak
  linarith only [paid, P.average z nn, P.closed F.free z]

end Dual

end Pressure

namespace ShiftFirst
variable [Nonempty V] {q : ℕ} (F : ShiftFirst D q)
include F

/-- Testing on any two distinct positive coordinates suffices for
strictness, including when the inverse has a diagonal zero. -/
theorem positive_test (nn : ∀ i, 0 ≤ p i) (support : ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j)
    (z : V → ℝ) (weak : ∀ i, 0 ≤ (shiftMat D q *ᵥ z) i) (nz : z ≠ 0) :
    0 < ∑ i, p i * z i := by
  obtain ⟨i, j, ne, pi, pj⟩ := support
  have h := F.signed_nonneg z weak
  apply sum_pos' (fun k _ => mul_nonneg (nn k) (h k))
  rcases (h i).eq_or_lt with zero | pos
  · obtain ⟨_, _, t, tp, eq, _⟩ := F.weak_boundary z nz weak zero.symm
    exact ⟨j, mem_univ _, mul_pos pj ((eq j).symm ▸ mul_pos tp (F.offdiag_pos ne.symm))⟩
  exact ⟨i, mem_univ _, mul_pos pi pos⟩

end ShiftFirst

namespace ShiftMinimal
open Pressure

variable [Nonempty V] (F : ShiftMinimal D 3)
include F

/-- The same probability works for all weak loads on the graph and its
reverse, with arbitrary relative scaling and possible boundary zeros. -/
theorem common_cuts :
    ∃ p : V → ℝ, Dual D p ∧ Expanding D p ∧
      ∀ x y : V → ℝ, (∀ i, 0 ≤ (shiftMat D 3 *ᵥ x) i) →
        (∀ i, 0 ≤ (shiftMat (revAdj D) 3 *ᵥ y) i) → (x ≠ 0 ∨ y ≠ 0) →
        (∑ i, (x + y) i) < 3 * ∑ i, p i * closedMissing D (x + y) i := by
  obtain ⟨p, P, E⟩ := exists_expanding_dual F.free
  have cov := E.incoming_le P.nn F.toShiftFirst.has_exit
  have two : ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j := by
    obtain ⟨i, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, p i) ≠ 0 by rw [P.total]; norm_num)
    have pi := lt_of_le_of_ne' (P.nn i) nz
    obtain ⟨j, hj, nz'⟩ := exists_ne_zero_of_sum_ne_zero (pi.trans_le (cov i)).ne'
    have ne : i ≠ j := by
      rintro rfl
      exact isQFree_irrefl (by decide) F.free i (mem_inN.mp hj)
    exact ⟨i, j, ne, pi, lt_of_le_of_ne' (P.nn j) nz'⟩
  refine ⟨p, P, E, fun x y h g nz => ?_⟩
  have fwd := P.forward_cut F.toShiftFirst x h
  have rev := P.reverse_cut F cov y g
  simp only [closedMissing_add, Pi.add_apply, mul_add, sum_add_distrib]
  rcases nz with n | n
  · have px := F.toShiftFirst.positive_test P.nn two x h n
    have py := sum_nonneg (s := univ) (fun i _ =>
      mul_nonneg (P.nn i) (F.reverse.toShiftFirst.signed_nonneg y g i))
    linarith only [px, py, fwd, rev]
  · have py := F.reverse.toShiftFirst.positive_test P.nn two y g n
    have px := sum_nonneg (s := univ) (fun i _ =>
      mul_nonneg (P.nn i) (F.toShiftFirst.signed_nonneg x h i))
    linarith only [px, py, fwd, rev]

end ShiftMinimal

end
end LeanCH.DirectCapstone.UnitLoads
