import checkpoints.direct_capstone.DirectCH.GapDiscount
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # A single price vector tests all graph-specific discounts -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.GapPotential
open Finset
open scoped Classical
noncomputable section

open UnitLoads.Pressure SeymourCuts TiedNeighborhoods ResidualFlow Q3ClosureCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {α h d : V → ℝ} {c : ℝ}

def margin (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (j : V) :=
  (∑ i ∈ holes D j, p i) - ∑ i ∈ inN D j, p i


variable {U : Type} [Fintype U]

def mixture (f : U → V → ℝ) (q : U → ℝ) (i : V) := ∑ a, q a * f a i

/-- The distribution on profiles is fixed before any row is tested.
In the equivalent condition one can pick a pure profile after seeing p. -/
theorem response_iff_mixture [Nonempty V] [Nonempty U]
    (D : V → V → Prop) [DecidableRel D] (f : U → V → ℝ) :
    (∀ p : V → ℝ, (∀ i, 0 ≤ p i) → ∃ a, (∑ j, f a j * margin D p j) ≤ 0) ↔
      ∃ q : U → ℝ, (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1 ∧ Base D (mixture f q) := by
  let M : V → V → ℝ := fun j i =>
    (if D i j then 1 else 0) - (if i ∈ holes D j then 1 else 0)
  have left (p : V → ℝ) (j) : ∑ i, M j i * p i = -margin D p j := by
    unfold margin
    rw [neg_sub,holes,inN,sum_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [M,holes,mem_filter,mem_univ,true_and]
    split_ifs <;> ring
  have right (w : V → ℝ) (i) :
      ∑ j, w j * M j i = (∑ j ∈ outN D i, w j) - ∑ j ∈ holes D i, w j := by
    rw [outN,holes,sum_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have swap : i ∈ holes D j ↔ j ≠ i ∧ ¬D i j ∧ ¬D j i := by
      simp [holes,ne_comm,and_comm]
    simp only [M,swap]
    split_ifs <;> ring

  let N (a : U) (i : V) := ∑ j, f a j * M j i
  have row (p : V → ℝ) (a : U) :
      ∑ i, N a i * p i = -(∑ j, f a j * margin D p j) := by
    simp only [N,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,left,mul_neg,sum_neg_distrib]
  have col (q : U → ℝ) (i : V) :
      ∑ a, q a * N a i = (∑ j ∈ outN D i, mixture f q j) - ∑ j ∈ holes D i, mixture f q j := by
    rw [← right]
    simp only [N,mixture,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  simpa only [row,col,neg_nonneg,sub_nonneg,Base] using Endpoint.minimax N

theorem response_iff_base [Nonempty V] (D : V → V → Prop) [DecidableRel D] :
    (∀ p : V → ℝ, (∀ i, 0 ≤ p i) → ∃ j, margin D p j ≤ 0) ↔
      ∃ w : V → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ Base D w := by
  let f := fun a j : V => if a = j then (1:ℝ) else 0
  have score (p : V → ℝ) (a) : (∑ j, f a j * margin D p j) = margin D p a := by
    simp [f,ite_mul]
  have mix (q : V → ℝ) : mixture f q = q := by
    funext i
    simp [mixture,f,mul_ite]
  simpa only [score,mix] using response_iff_mixture D f

/-- The comparison is strict in every column. Normalization keeps
the amount comparable across orders. -/
theorem strict [Nonempty V] (hf : IsQFree D 3) (reg : IsOutRegular D r)
    (size : Fintype.card V ≤ 3 * r) (child : LocalInduction D) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ j, 0 < margin D p j := by
  have no : ¬∀ p : V → ℝ, (∀ i, 0 ≤ p i) → ∃ j, margin D p j ≤ 0 := by
    intro test
    obtain ⟨w,nn,one,base⟩ := (response_iff_base D).mp test
    apply no_base hf reg size child nn _ base
    by_contra! zero
    exact (show (∑ i, w i) ≤ 0 from sum_nonpos fun i _ => zero i).not_gt
      (by rw [one]; norm_num)
  push Not at no
  obtain ⟨p,nn,pos⟩ := no
  have mass : 0 < ∑ i, p i := by
    by_contra! no
    have zero := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => nn i)).mp
      (le_antisymm no (sum_nonneg fun i _ => nn i))
    have z (i) := zero i (mem_univ _)
    have bad := pos (Classical.arbitrary V)
    simp only [margin,z,sum_const_zero,sub_zero,lt_self_iff_false] at bad
  refine ⟨fun i => (∑ j, p j)⁻¹ * p i,fun i => mul_nonneg (inv_nonneg.mpr mass.le) (nn i),?_,?_⟩
  · rw [← mul_sum,inv_mul_cancel₀ mass.ne']
  intro j
  simpa only [margin,← mul_sum,← mul_sub] using mul_pos (inv_pos.mpr mass) (pos j)

end
end LeanCH.DirectCapstone.GapPotential
