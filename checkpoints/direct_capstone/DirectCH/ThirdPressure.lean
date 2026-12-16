import checkpoints.direct_capstone.DirectCH.ThirdCenter
import checkpoints.direct_capstone.DirectCH.DonorExit

/-! # Two bounds on the mass every deletion certificate assigns to the parents -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

open UnitLoads SquareRate
variable {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {X L : Finset V}
    {z q d : V → ℝ} {T r s a b : ℝ}

/-- The cap bound at a first failure is the exact optimum, even against
signed prices. A positive distribution attains it. -/
theorem cap_optimum (F : ShiftFirst D 3) (k : V) :
    let E := induced D k
    let X := heads D k
    let L := heads (revAdj D) k
    let T := deletedMass D k
    (∀ q a b, Caps E X L q a b → 3 + 3 / T ≤ a + 2 * b) ∧
    ∃ q a b, (∀ i, 0 < q i) ∧ Caps E X L q a b ∧ a + 2 * b = 3 + 3 / T := by
  refine ⟨fun _ _ _ => (deletion_center F k).gap,?_⟩
  let _ : Nonempty V := ⟨k⟩
  have reverse := deletion_center F.reverse k
  rw [deletedMass_reverse] at reverse
  exact Center.attains (D := induced D k) reverse

structure Price (D : V → V → Prop) [DecidableRel D] (q : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ q i
  unit : (∑ i, q i) = 1
  col : ∀ i, load (revAdj D) q i ≤ 1

def slack (D : V → V → Prop) [DecidableRel D] (q : V → ℝ) (i : V) :=
  1 - load (revAdj D) q i

/-- The pressure from the large graph includes every unused column
of the small graph, weighted at the centered price of that column. -/
theorem Center.pressure (c : Center D X L z T r) (p : Price D q) :
    3 * r * (∑ i ∈ L, q i) = 1 + r + ∑ i, z i * slack D q i := by
  have e := swap_load D q z
  simp only [c.row,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_mem,univ_inter,
    ← sum_mul,p.unit,one_mul] at e
  simp only [slack,mul_sub,mul_one,sum_sub_distrib,c.total]
  linarith only [e]

/-- This bound has no hypotheses about the parent or the inverse.
A cover has load at least one on L and nonnegative load everywhere. -/
theorem Price.cover (p : Price D q)
    (cover : ∀ i, (if i ∈ L then 1 else 0) ≤ load D d i) :
    (∑ i ∈ L, q i) + (∑ i, d i * slack D q i) ≤ ∑ i, d i := by
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (cover i) (p.nn i)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter] at h
  rw [swap_load] at h
  simp only [slack,mul_sub,mul_one,sum_sub_distrib]
  linarith only [h]

/-- The cover itself may have negative entries. Only the combined
coefficient of each nonnegative slack needs to be nonnegative. -/
theorem Center.cover_floor (c : Center D X L z T r) (p : Price D q)
    (cover : ∀ i, (if i ∈ L then 1 else 0) ≤ load D d i)
    (budget : ∀ i, 0 ≤ z i + 3 * r * d i) :
    1 + r ≤ 3 * r * ∑ i, d i := by
  have h := mul_le_mul_of_nonneg_left (p.cover cover)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) c.drop.le)
  have paid := sum_nonneg (s := univ) fun i _ => mul_nonneg (budget i)
    (show 0 ≤ slack D q i from sub_nonneg.mpr (p.col i))
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at paid
  linarith only [h,paid,c.pressure p]

theorem deletion_price (F : ShiftFirst D 3) (k : V) : ∃ q, Price (induced D k) q := by
  let _ : Nonempty V := ⟨k⟩
  obtain ⟨q,P⟩ := SquareLift.Donor.first_children F k
  have sub (f : V → ℝ) (zero : f k = 0) : (∑ i : Child k, f i) = ∑ i, f i := by
    rw [sum_coe_sort, ← sum_erase_add _ _ (mem_univ k),zero,add_zero]
  refine ⟨fun i => q i,fun i => P.nn _,(sub q P.zero).trans P.mass,fun i => ?_⟩
  have h := P.pays i (mem_erase.mp i.property).1
  unfold SquareLift.Donor.slack at h
  have eq : (∑ j ∈ outN (revAdj (induced D k)) i, q j) = ∑ j ∈ inN D i, q j := by
    rw [outN,sum_filter,inN,sum_filter]
    exact sub (fun j => if D j i then q j else 0) (by simp [P.zero])
  rw [load,eq]
  linarith only [h]

/-- A small enough cover of just the old parents contradicts a first
failure, without requiring a candidate price on the original graph. -/
theorem cover_clash (F : ShiftFirst D 3) (k : V) (d : Child k → ℝ)
    (cover : ∀ i, (if i ∈ heads (revAdj D) k then 1 else 0) ≤ load (induced D k) d i)
    (budget : ∀ i : Child k, 0 ≤ reduced D k i + 3 * reduced D k k * d i)
    (cheap : 3 * reduced D k k * (∑ i, d i) < 1 + reduced D k k) : False := by
  obtain ⟨q,p⟩ := deletion_price F k
  exact cheap.not_ge ((deletion_center F k).cover_floor p cover budget)

end
end LeanCH.DirectCapstone.VertexExchange
