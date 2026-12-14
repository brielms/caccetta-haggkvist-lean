import checkpoints.direct_capstone.DirectCH.OpenLinks

/-! # Conditional extension through a shared finite marginal -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Fiber

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq X]
  {π : I → X} {q : I → ℝ} {f : X → Y → ℝ}

def mass (π : I → X) (q : I → ℝ) (x : X) : ℝ := ∑ i ∈ univ.filter (fun i => π i = x), q i

/-- Resample from the second table conditional on the label in the first.
This asymmetric form also allows repeated labels and zero fibers. -/
def join (π : I → X) (q : I → ℝ) (f : X → Y → ℝ) (i : I) (y : Y) :=
  q i * f (π i) y / mass π q (π i)

omit [Fintype X] [Fintype Y] in
lemma member (nn : ∀ i, 0 ≤ q i) (π : I → X) (i : I) :
    q i ≤ mass π q (π i) :=
  single_le_sum (f := q) (fun j _ => nn j) (by simp)

omit [Fintype X] [Fintype Y] in
lemma nonneg (nn : ∀ i, 0 ≤ q i) (nf : ∀ x y, 0 ≤ f x y) (π : I → X) (i : I) (y : Y) :
    0 ≤ join π q f i y :=
  div_nonneg (mul_nonneg (nn i) (nf _ _)) ((nn i).trans (member nn π i))

omit [Fintype X] in
lemma left (nn : ∀ i, 0 ≤ q i) (same : ∀ x, ∑ y, f x y = mass π q x) (i : I) :
    ∑ y, join π q f i y = q i := by
  simp only [join, ← sum_div, ← mul_sum, same]
  by_cases hz : mass π q (π i) = 0
  · have z := le_antisymm ((member nn π i).trans hz.le) (nn i)
    simp [z]
  exact mul_div_cancel_right₀ _ hz

omit [Fintype X] in
lemma right (nf : ∀ x y, 0 ≤ f x y) (same : ∀ x, ∑ y, f x y = mass π q x)
    (x : X) (y : Y) :
    (∑ i ∈ univ.filter (fun i => π i = x), join π q f i y) = f x y := by
  have e : (∑ i ∈ univ.filter (fun i => π i = x), join π q f i y) =
      mass π q x * f x y / mass π q x := by
    rw [mass, sum_mul, sum_div]
    refine sum_congr rfl fun i h => ?_
    rw [join,(mem_filter.mp h).2]
    rfl
  rw [e]
  by_cases hz : mass π q x = 0
  · have z := le_antisymm ((single_le_sum (f := f x) (fun j _ => nf x j)
      (mem_univ y)).trans ((same x).trans hz).le) (nf x y)
    simp [z]
  rw [mul_comm]
  exact mul_div_cancel_right₀ _ hz

omit [Fintype X] in
theorem first_test (nn : ∀ i, 0 ≤ q i) (same : ∀ x, ∑ y, f x y = mass π q x)
    (g : I → ℝ) :
    (∑ z : I × Y, join π q f z.1 z.2 * g z.1) = ∑ i, q i * g i := by
  rw [Fintype.sum_prod_type]
  simp only [← sum_mul,left nn same]

theorem next_test (nf : ∀ x y, 0 ≤ f x y) (same : ∀ x, ∑ y, f x y = mass π q x)
    (g : X → Y → ℝ) :
    (∑ z : I × Y, join π q f z.1 z.2 * g (π z.1) z.2) =
      ∑ x, ∑ y, f x y * g x y := by
  rw [Fintype.sum_prod_type]
  simp_rw [← right nf same]
  conv_rhs =>
    simp only [sum_mul, sum_filter]
    rw [sum_comm]
    arg 2
    ext y
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => ?_
  simp

end Fiber

end
end LeanCH.DirectCapstone.SquareLift
