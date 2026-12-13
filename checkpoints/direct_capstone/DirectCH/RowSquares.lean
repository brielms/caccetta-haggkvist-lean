import checkpoints.direct_capstone.DirectCH.RowDiscount

/-! # A joint quadratic certificate and reverse norm comparison -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowTop
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {x : V → ℝ}

/-- Keep the two slacks, including the shifted one, in the nonnegative cone. -/
def stack (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (t : ℝ) :
    (Option V ⊕ Bool × V) → ℝ
  | .inl none => t
  | .inl (some i) => x i
  | .inr k => t - (menu D *ᵥ x) k

/-- One semidefinite feasibility problem. The final inequality is a
quadratic form on unrestricted real inputs. The vector z separates out
the nonnegative terms coupling t to the vertex variables. -/
def Squares (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (d z : V → ℝ) (W : Matrix (Option V ⊕ Bool × V) (Option V ⊕ Bool × V) ℝ),
    (∀ i, 0 ≤ z i) ∧ (∀ i j, 0 ≤ W i j) ∧ ∀ (x : V → ℝ) (t : ℝ),
      t^2 + t * (z ⬝ᵥ x) + stack D x t ⬝ᵥ (W *ᵥ stack D x t) ≤
        ∑ i, d i * (t - (game D 0 *ᵥ x) i) * (t - (game D 1 *ᵥ x) i)

theorem Squares.no_top (c : Squares D) : NoTop D := by
  intro x px sat
  obtain ⟨d, z, W, pz, pw, psd⟩ := c
  have nonneg (i) : 0 ≤ stack D x 1 i := by
    rcases i with (_ | j) | ⟨_ | _, j⟩
    · exact zero_le_one
    · exact px j
    · exact sub_nonneg.mpr (sat.1 j).1
    exact sub_nonneg.mpr (sat.1 j).2
  have w : 0 ≤ stack D x 1 ⬝ᵥ (W *ᵥ stack D x 1) :=
    sum_nonneg fun i _ => mul_nonneg (nonneg i)
      (sum_nonneg fun j _ => mul_nonneg (pw i j) (nonneg j))
  have zx : 0 ≤ z ⬝ᵥ x := sum_nonneg fun j _ => mul_nonneg (pz j) (px j)
  have h := psd x 1
  have e : (∑ i, d i * (1 - (game D 0 *ᵥ x) i) * (1 - (game D 1 *ᵥ x) i)) = 0 := by
    apply sum_eq_zero
    intro i _
    rcases sat.2 i with l | l <;> simp [l]
  linarith only [w, zx, h, e]

/-- The reverse deficit can be twice as large in Euclidean norm. -/
def Comparison (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ (x : V → ℝ) (t : ℝ),
    (∑ i, (t - ((game D 0)ᵀ *ᵥ x) i)^2) ≤
      4 * ∑ i, (t - (game D 0 *ᵥ x) i)^2

theorem difference (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) (t : ℝ) (i : V) :
    12 * (t - (game D 0 *ᵥ x) i) * (t - (game D 1 *ᵥ x) i) =
      9 * (t - (game D 1 *ᵥ x) i)^2 + 4 * (t - (game D 0 *ᵥ x) i)^2 -
        (t - ((game D 0)ᵀ *ᵥ x) i)^2 := by
  rw [← Skew.reverse, Skew.load, Skew.load, Skew.load]
  change _ = _ - (t - (x i + (3 - 0) * (∑ j ∈ inN D i, x j) +
    0 * (∑ j ∈ outN D i, x j) - ∑ j, x j))^2
  ring

theorem Comparison.squares [Nonempty V] (c : Comparison D) (free : IsQFree D 3) :
    Squares D := by
  obtain ⟨p, nn, tot, h⟩ := seymourFisher_forward free
  have low (i) : (p ᵥ* game D 1) i ≤ 0 := by
    rw [← Matrix.mulVec_transpose, ← Skew.reverse, Skew.load]
    have g := h i
    have gap : nonEdgeLoad D p i = ∑ j ∈ SeymourCuts.holes D i, p j := by
      simp only [nonEdgeLoad, SeymourCuts.holes, sum_filter]
      exact sum_congr rfl fun j _ => by simp [ne_comm]
    rw [gap, inLoad] at g
    change p i + (3 - 1) * (∑ j ∈ inN D i, p j) +
      1 * (∑ j ∈ outN D i, p j) - ∑ j, p j ≤ 0
    linarith only [g, SeymourCuts.mass free p i]
  refine ⟨fun _ => 12, (-2 : ℝ) • (p ᵥ* game D 1), 0, fun i => ?_, fun _ _ => le_rfl, ?_⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0) (low i)
  intro x t
  have l : t^2 + t * (((-2 : ℝ) • (p ᵥ* game D 1)) ⬝ᵥ x) ≤
      ∑ i, 9 * (t - (game D 1 *ᵥ x) i)^2 := by
    rw [smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul]
    calc
      _ = ∑ i, (t^2 * p i + t * (-2 * (p i * (game D 1 *ᵥ x) i))) := by
        rw [sum_add_distrib, ← mul_sum, tot, mul_one, ← mul_sum, ← mul_sum]
        rfl
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have one : p i ≤ 1 := (single_le_sum (f := p) (fun j _ => nn j) (mem_univ i)).trans tot.le
        nlinarith only [mul_nonneg (nn i) (sq_nonneg ((game D 1 *ᵥ x) i)),
          mul_nonneg (show 0 ≤ 9 - p i by linarith only [one]) (sq_nonneg (t - (game D 1 *ᵥ x) i))]
  simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero, difference, sum_sub_distrib,
    sum_add_distrib, ← mul_sum]
  rw [← mul_sum] at l
  linarith only [c x t, l]

theorem comparison_of_normal (norm : (game D 0)ᵀ * game D 0 = game D 0 * (game D 0)ᵀ)
    (bal : (game D 0)ᵀ *ᵥ 1 = game D 0 *ᵥ 1) : Comparison D := by
  intro x t
  let H := game D 0
  have second : (Hᵀ *ᵥ x) ⬝ᵥ (Hᵀ *ᵥ x) = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
    calc
      _ = x ⬝ᵥ (H *ᵥ (Hᵀ *ᵥ x)) := (Matrix.dotProduct_transpose_mulVec _ _ _).symm
      _ = x ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ x)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        unfold H
        rw [norm]
      _ = _ := Matrix.dotProduct_transpose_mulVec _ _ _
  have first : (∑ i, (Hᵀ *ᵥ x) i) = ∑ i, (H *ᵥ x) i := by
    calc
      _ = x ⬝ᵥ (H *ᵥ 1) := by rw [← one_dotProduct, Matrix.dotProduct_transpose_mulVec]
      _ = x ⬝ᵥ (Hᵀ *ᵥ 1) := congrArg (x ⬝ᵥ ·) bal.symm
      _ = _ := by rw [Matrix.dotProduct_transpose_mulVec, one_dotProduct]
  have eq : (∑ i, (t - (Hᵀ *ᵥ x) i)^2) = ∑ i, (t - (H *ᵥ x) i)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, first]
    simp only [dotProduct, ← sq] at second
    rw [second]
  change (∑ i, (t - (Hᵀ *ᵥ x) i)^2) ≤ 4 * ∑ i, (t - (H *ᵥ x) i)^2
  rw [eq]
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

/-- In a translation-invariant graph, reflection about i+j exchanges
the two common-neighbor sums, including their diagonal terms. -/
theorem comparison_of_translations [AddCommGroup V]
    (trans : ∀ a i j, D (i + a) (j + a) ↔ D i j) : Comparison D := by
  let H := game D 0
  have mv (i j a) : H (i + a) (j + a) = H i j := by
    simp [H, game, shiftMat_apply, adjMat, trans]
  have flip (i j k : V) : H i (i+j-k) = H k j := by
    convert mv k j (i-k) using 2 <;> abel
  apply comparison_of_normal
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (Equiv.subLeft (i+j)) _ _ fun k => ?_
    change H k i * H k j = H i (i+j-k) * H j (i+j-k)
    rw [flip, add_comm i j, flip, mul_comm]
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.transpose_apply]
  exact Fintype.sum_equiv (Equiv.subLeft (i+i)) _ _ fun k => (flip i i k).symm

end
end LeanCH.DirectCapstone.RowTop

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_row_squares {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowProduct.OnPrimes (fun D _ => RowTop.Squares D ∨ RowTop.Discount D) n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_row_switch hn hr hloop hmin hnr
  apply RowTop.top_switch
  intro V _ _ _ size D _ free sat strong prime x px eq
  rcases test V size D free sat strong prime with sq | disc
  · exact sq.no_top x px eq
  exact disc.no_top px eq

end LeanCH.DirectCapstone
