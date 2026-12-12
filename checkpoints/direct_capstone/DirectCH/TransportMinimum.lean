import checkpoints.direct_capstone.DirectCH.TransportSum

/-! # Minimum expansion ratios on successive residual graphs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {α : Type*} [DecidableEq α] {X Y U W : Finset α}
    {a b : α → ℝ} {R : α → α → Prop} {r s d : ℝ}

/-- W contains all the partners in Y of U. -/
def ClosedCut (R : α → α → Prop) (Y U W : Finset α) : Prop :=
  ∀ i ∈ U, ∀ j ∈ Y, R i j → j ∈ W

/-- A block attaining the minimum expansion ratio, with s its square root. -/
structure Bottleneck (R : α → α → Prop) (X Y : Finset α)
    (a b : α → ℝ) (U W : Finset α) (s : ℝ) : Prop where
  left : U ⊆ X
  right : W ⊆ Y
  active : U.Nonempty
  closed : ClosedCut R Y U W
  nn : 0 ≤ s
  tight : (∑ j ∈ W, b j) = s ^ 2 * (∑ i ∈ U, a i)
  cover : Covers R X Y a b (s ^ 2)

omit [DecidableEq α] in
theorem bottleneck_exists (R : α → α → Prop) (X Y : Finset α) (ne : X.Nonempty)
    (pa : ∀ i, 0 < a i) (pb : ∀ j, 0 < b j) :
    ∃ U W s, Bottleneck R X Y a b U W s := by
  classical
  let C := (X.powerset ×ˢ Y.powerset).filter fun p =>
    p.1.Nonempty ∧ ClosedCut R Y p.1 p.2
  let f (p : Finset α × Finset α) := (∑ j ∈ p.2, b j) / (∑ i ∈ p.1, a i)
  have good {S T : Finset α} : (S,T) ∈ C ↔
      (S ⊆ X ∧ T ⊆ Y) ∧ S.Nonempty ∧ ClosedCut R Y S T := by
    simp only [C, mem_filter, mem_product, mem_powerset]
  have nc : C.Nonempty :=
    ⟨(X,Y), good.mpr ⟨⟨Subset.rfl, Subset.rfl⟩, ne, fun _ _ _ jy _ => jy⟩⟩
  obtain ⟨⟨U, W⟩, m, least⟩ := exists_min_image C f nc
  obtain ⟨⟨ux, wy⟩, un, close⟩ := good.mp m
  have p := sum_pos (f := a) (fun i _ => pa i) un
  have bn (T : Finset α) := sum_nonneg (s := T) (f := b) fun j _ => (pb j).le
  have sq : Real.sqrt (f (U, W)) ^ 2 = f (U, W) :=
    Real.sq_sqrt (div_nonneg (bn W) p.le)
  refine ⟨U, W, Real.sqrt (f (U, W)), ux, wy, un, close, Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [sq]
    exact (div_mul_cancel₀ _ p.ne').symm
  rw [sq]
  intro S sx T ty st
  rcases S.eq_empty_or_nonempty with e | ns
  · rw [e, sum_empty, mul_zero]
    exact bn T
  exact (le_div_iff₀ (sum_pos (f := a) (fun i _ => pa i) ns)).mp
    (least (S,T) (good.mpr ⟨⟨sx,ty⟩,ns,st⟩))

namespace Bottleneck
variable (B : Bottleneck R X Y a b U W s)
include B

omit [DecidableEq α] in
theorem floor (pa : ∀ i, 0 < a i) (init : Covers R X Y a b (r ^ 2)) : r ≤ s := by
  have le := init U B.left W B.right B.closed
  rw [B.tight] at le
  have h := le_of_mul_le_mul_right le (sum_pos (f := a) (fun i _ => pa i) B.active)
  nlinarith only [h, B.nn]

omit [DecidableEq α] in
theorem local_cover : Covers R U W a b (s ^ 2) := by
  intro S su T tw st
  exact B.cover S (su.trans B.left) T (tw.trans B.right)
    (fun i is' j jy e => st i is' j (B.closed i (su is') j jy e) e)

theorem residual : Covers R (X \ U) (Y \ W) a b (s ^ 2) := by
  intro S sx T ty st
  have le := B.cover (U ∪ S) (union_subset B.left (sx.trans sdiff_subset))
    (W ∪ T) (union_subset B.right (ty.trans sdiff_subset)) (by
      intro i ih j jy ij
      rcases mem_union.mp ih with iu | is'
      · exact mem_union_left _ (B.closed i iu j jy ij)
      by_cases jw : j ∈ W
      · exact mem_union_left _ jw
      exact mem_union_right _ (st i is' j (mem_sdiff.mpr ⟨jy, jw⟩) ij))
  rw [sum_union (disjoint_left.mpr fun _ hu hs => (mem_sdiff.mp (sx hs)).2 hu),
    sum_union (disjoint_left.mpr fun _ hw ht => (mem_sdiff.mp (ty ht)).2 hw)] at le
  linarith only [le, B.tight]

end Bottleneck

end
end LeanCH.DirectCapstone.SquareRate
