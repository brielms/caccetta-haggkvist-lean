import checkpoints.direct_capstone.DirectCH.RadiusColumns
import checkpoints.direct_capstone.DirectCH.Reciprocal

/-! # Two degree levels in the reciprocal sum -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortCycle
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q k : ℕ} {w : V → ℝ}
    {H L S T R : Finset V} {i j v : V} {δ : ℝ}

/-- The prices of the exits of high and low vertices are bounded below by
one and δ respectively. Exits are counted within the two sets. -/
structure Floors (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (H L : Finset V) (δ : ℝ) : Prop where
  pos : ∀ i, 0 < w i
  dp : 0 < δ
  le : δ ≤ 1
  dis : Disjoint H L
  ne : (H ∪ L).Nonempty
  high : ∀ i ∈ H, 1 ≤ ∑ j ∈ outN D i ∩ (H ∪ L), w j
  low : ∀ i ∈ L, δ ≤ ∑ j ∈ outN D i ∩ (H ∪ L), w j

namespace Floors

variable (F : Floors D w H L δ) (hf : IsQFree D q)
include F

lemma positive (i : V) (hi : i ∈ H ∪ L) : 0 < ∑ j ∈ outN D i ∩ (H ∪ L), w j := by
  rcases mem_union.mp hi with h | l
  · exact zero_lt_one.trans_le (F.high i h)
  exact F.dp.trans_le (F.low i l)

include hf in
theorem basic : (q : ℝ) + 1 ≤ 2 * (∑ i ∈ H, w i) + 2 * (∑ i ∈ L, w i) / δ := by
  have a := Reciprocal.weightedSet hf w F.pos _ F.ne F.positive
  rw [sum_union F.dis] at a
  have h := sum_le_sum (s := H) fun i hi =>
    div_le_self (F.pos i).le (F.high i hi)
  have l := sum_le_sum (s := L) fun i hi =>
    div_le_div_of_nonneg_left (F.pos i).le F.dp (F.low i hi)
  rw [← sum_div] at l
  rw [mul_div_assoc]
  linarith only [a, h, l]

omit F in
private lemma discount {x f d : ℝ} (px : 0 < x) (z : 0 ≤ f) (l : f ≤ 1)
    (ge : 1 + f / 2 ≤ d) : x / d ≤ x - x * f / 3 := by
  have dp : 0 < 1 + f / 2 := by positivity
  apply (div_le_div_of_nonneg_left px.le dp ge).trans
  rw [div_le_iff₀ dp]
  linarith only [mul_nonneg (mul_nonneg px.le z) (sub_nonneg.mpr l)]

include hf in
/-- Raise the price of the low vertices by a factor of 3/2. -/
theorem reprice :
    (q : ℝ) + 1 ≤ 2 * (∑ i ∈ H, w i) + 3 * (∑ i ∈ L, w i) / δ -
      2 / 3 * ∑ i ∈ H, w i * loss D w H i := by
  let p (i : V) := if i ∈ H then w i else 3 / 2 * w i
  have upper (i) : w i ≤ p i := by
    unfold p
    split <;> linarith only [F.pos i]
  have pp (i) := (F.pos i).trans_le (upper i)
  have raised (i) : (∑ j ∈ outN D i ∩ (H ∪ L), w j) ≤
      ∑ j ∈ outN D i ∩ (H ∪ L), p j := sum_le_sum fun j _ => upper j
  have onL (i) (il : i ∈ L) : p i = 3 / 2 * w i :=
    ite_eq_right (disjoint_left.mp F.dis.symm il)
  have onH (i) (ih : i ∈ H) : p i = w i := ite_eq_left ih
  have row (i) (ih : i ∈ H) :
      1 + loss D w H i / 2 ≤ ∑ j ∈ outN D i ∩ (H ∪ L), p j := by
    have h := F.high i ih
    have dis : Disjoint (outN D i ∩ H) (outN D i ∩ L) :=
      F.dis.mono inter_subset_right inter_subset_right
    rw [inter_union_distrib_left, sum_union dis] at h ⊢
    rw [sum_congr rfl (s₁ := outN D i ∩ H) (f := p) (g := w)
      (fun j m => onH j (mem_inter.mp m).2),
      sum_congr rfl (s₁ := outN D i ∩ L) (f := p) (g := fun j => 3 / 2 * w j)
      (fun j m => onL j (mem_inter.mp m).2), ← mul_sum]
    have nn := sum_nonneg (s := outN D i ∩ L) (f := w) fun j _ => (F.pos j).le
    unfold loss
    rcases le_total 0 (1 - ∑ j ∈ outN D i ∩ H, w j) with r | r
    · rw [max_eq_right r]
      linarith only [h]
    rw [max_eq_left r]
    linarith only [h, nn]
  have a := Reciprocal.weightedSet hf p pp _ F.ne
    (fun i hi => (F.positive i hi).trans_le (raised i))
  rw [sum_union F.dis] at a
  have h := sum_le_sum (s := H) fun i hi => show
      p i / (∑ j ∈ outN D i ∩ (H ∪ L), p j) ≤ w i - w i * loss D w H i / 3 from by
    rw [onH i hi]
    exact discount (F.pos i) (loss_nn D w H i) (loss_le F.pos D H i) (row i hi)
  have l := sum_le_sum (s := L) fun i hi => show
      p i / (∑ j ∈ outN D i ∩ (H ∪ L), p j) ≤ 3 / 2 * w i / δ from by
    rw [← onL i hi]
    exact div_le_div_of_nonneg_left (pp i).le F.dp ((F.low i hi).trans (raised i))
  rw [sum_sub_distrib, ← sum_div] at h
  rw [← sum_div, ← mul_sum, mul_div_assoc] at l
  rw [mul_div_assoc]
  linarith only [a, h, l]

end Floors

end
end LeanCH.DirectCapstone.ShortCycle
