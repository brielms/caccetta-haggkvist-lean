import checkpoints.direct_capstone.DirectCH.TangentPrime

/-! # The inverse mass and its second-order test -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

/-- The matrix before subtracting the all-ones matrix. -/
def loads (D : V → V → Prop) [DecidableRel D] (s : ℝ) : Matrix V V ℝ :=
  game D s + Matrix.of fun _ _ => 1

lemma loads_apply (D : V → V → Prop) [DecidableRel D] (s : ℝ) (z : V → ℝ) :
    loads D s *ᵥ z = game D s *ᵥ z + (∑ i, z i) • (1 : V → ℝ) := by
  ext i
  rw [loads, Matrix.add_mulVec]
  simp [Matrix.mulVec, dotProduct]

lemma Pair.load_sum (P : Pair D s x y) (u : V → ℝ) :
    y ⬝ᵥ (loads D s *ᵥ u) = ∑ i, u i := by
  rw [loads_apply, dotProduct_add, Matrix.dotProduct_mulVec, P.left,
    zero_dotProduct, dotProduct_smul, dotProduct_one, P.ym, zero_add, smul_eq_mul, mul_one]

theorem Pair.invertible (P : Pair D s x y) : IsUnit (loads D s) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b e
  have h : loads D s *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, e, sub_self]
  have z := P.load_sum (a - b)
  rw [h, dotProduct_zero] at z
  rw [loads_apply, ← z, zero_smul, add_zero] at h
  apply sub_eq_zero.mp
  rw [P.unique _ h, ← z, zero_smul]

lemma Pair.solve (P : Pair D s x y) (u : V → ℝ) :
    loads D s *ᵥ ((loads D s)⁻¹ *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((loads D s).isUnit_iff_isUnit_det.mp P.invertible), Matrix.one_mulVec]

theorem Pair.inverse_prices (P : Pair D s x y) :
    (loads D s)⁻¹ *ᵥ (1 : V → ℝ) = x ∧ (1 : V → ℝ) ᵥ* (loads D s)⁻¹ = y := by
  constructor
  · apply Matrix.mulVec_injective_iff_isUnit.mpr P.invertible
    rw [P.solve, loads_apply, P.right, P.xm, one_smul, zero_add]
  apply Matrix.vecMul_injective_iff_isUnit.mpr P.invertible
  dsimp only
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _
    ((loads D s).isUnit_iff_isUnit_det.mp P.invertible), Matrix.vecMul_one, loads,
    Matrix.vecMul_add, P.left, zero_add]
  ext i
  simp [Matrix.vecMul, dotProduct, P.ym]

open Filter Topology

/-- If the first derivative vanishes, a negative second coefficient
of the inverse mass would make all rows strictly positive nearby. -/
theorem Pair.curvature (P : Pair D s x y) (cold : ∀ r, ¬Live D r)
    (zero : y ⬝ᵥ (turn D *ᵥ x) = 0) :
    0 ≤ y ⬝ᵥ (turn D *ᵥ ((loads D s)⁻¹ *ᵥ (turn D *ᵥ x))) := by
  let d := (loads D s)⁻¹ *ᵥ (turn D *ᵥ x)
  let f := (loads D s)⁻¹ *ᵥ (turn D *ᵥ d)
  have a : loads D s *ᵥ d = turn D *ᵥ x := P.solve _
  have b : loads D s *ᵥ f = turn D *ᵥ d := P.solve _
  have dm := P.load_sum d
  rw [a, zero] at dm
  have fm := P.load_sum f
  rw [b] at fm
  rw [loads_apply, ← dm, zero_smul, add_zero] at a
  rw [loads_apply, ← eq_sub_iff_add_eq] at b
  rw [fm]
  by_contra! neg
  have price : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, 0 < x i + h * d i + h^2 * f i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun h : ℝ => x i + h * d i + h^2 * f i) := by fun_prop
    exact c.continuousWithinAt.eventually (Ioi_mem_nhds
      (by simpa using P.xp i : 0 < x i + 0 * d i + (0 : ℝ)^2 * f i))
  have gain : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, (∑ j, f j) + h * (turn D *ᵥ f) i < 0 := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun h : ℝ => (∑ j, f j) + h * (turn D *ᵥ f) i) := by fun_prop
    exact c.continuousWithinAt.eventually (Iio_mem_nhds
      (by simpa using neg : (∑ j, f j) + 0 * (turn D *ᵥ f) i < 0))
  have room : ∀ᶠ h : ℝ in 𝓝[>] 0, s + h < 1 := by
    have c : Continuous (fun h : ℝ => s + h) := by fun_prop
    exact c.continuousWithinAt.eventually (Iio_mem_nhds (by simpa using P.upper : s + 0 < 1))
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hp, hi, pu, good⟩ := (pos.and (room.and (price.and gain))).exists
  apply cold (s + h)
  refine ⟨⟨add_nonneg P.lower hp.le, hi.le⟩, x + h • d + h^2 • f, pu, fun i => ?_⟩
  rw [show game D (s + h) = game D s - h • turn D by
    rw [game, game, add_smul, sub_add_eq_sub_sub]]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, P.right, a, b, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.one_apply, Pi.zero_apply, smul_eq_mul]
  linarith only [mul_neg_of_pos_of_neg (pow_pos hp 2) (good i)]

end
end LeanCH.DirectCapstone.Tangent
