import checkpoints.direct_capstone.DirectCH.RowThree

/-! # First variation at an interior zero of the interpolated game -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

open Filter Topology

/-- If none of the nearby parameters is live, then a two-sided
perturbation of the parameter and of the prices cannot improve every row. -/
theorem no_rise (lo : 0 < s) (hi : s < 1) (pos : ∀ i, 0 < x i)
    (weak : ∀ i, 0 ≤ (game D s *ᵥ x) i) (cold : ∀ r, ¬Live D r)
    (d : V → ℝ) (h : ℝ) :
    ∃ i, (game D s *ᵥ d) i + h * (turn D *ᵥ x) i ≤ 0 := by
  by_contra! high
  have par : ∀ᶠ ε : ℝ in 𝓝[>] 0, s - ε * h ∈ Set.Icc (0 : ℝ) 1 := by
    have c : Continuous (fun ε : ℝ => s - ε * h) := by fun_prop
    exact c.continuousWithinAt.eventually (Icc_mem_nhds
      (by simpa using lo : 0 < s - 0 * h) (by simpa using hi : s - 0 * h < 1))
  have prices : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 0 < x i + ε * d i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun ε : ℝ => x i + ε * d i) := by fun_prop
    exact c.continuousWithinAt.eventually (Ioi_mem_nhds
      (by simpa using pos i : 0 < x i + 0 * d i))
  have gains : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, 0 < (game D s *ᵥ d) i +
      h * (turn D *ᵥ x) i + ε * h * (turn D *ᵥ d) i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun ε : ℝ => (game D s *ᵥ d) i +
        h * (turn D *ᵥ x) i + ε * h * (turn D *ᵥ d) i) := by fun_prop
    exact c.continuousWithinAt.eventually (Ioi_mem_nhds
      (by simpa using high i : 0 < (game D s *ᵥ d) i +
        h * (turn D *ᵥ x) i + 0 * h * (turn D *ᵥ d) i))
  have ep : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hp, inside, pz, gp⟩ := (ep.and (par.and (prices.and gains))).exists
  apply cold (s - ε * h)
  refine ⟨inside, x + ε • d, pz, fun i => ?_⟩
  rw [show game D (s - ε * h) = game D s + (ε * h) • turn D by
    simp only [game, sub_smul]; abel]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [weak i, mul_pos hp (gp i)]

variable [Nonempty V]

/-- The same row probability annihilates every weight direction and
the parameter direction. Both signs of every direction are allowed. -/
theorem stationary (lo : 0 < s) (hi : s < 1) (pos : ∀ i, 0 < x i)
    (weak : ∀ i, 0 ≤ (game D s *ᵥ x) i) (cold : ∀ r, ¬Live D r) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = 1 ∧
      y ᵥ* game D s = 0 ∧ y ⬝ᵥ (turn D *ᵥ x) = 0 := by
  let col (i : V) : Option V → ℝ
    | none => (turn D *ᵥ x) i
    | some j => game D s i j
  let A (i : V) (j : Option V × Bool) := if j.2 then col i j.1 else -col i j.1
  have test (w : Option V × Bool → ℝ) (_ : ∀ j, 0 ≤ w j) :
      ∃ i, 0 ≤ ∑ j, A i j * w j := by
    let z (j : Option V) := w (j,false) - w (j,true)
    obtain ⟨i, low⟩ := no_rise lo hi pos weak cold (fun j => z (some j)) (z none)
    refine ⟨i, ?_⟩
    have eq : ∑ j, A i j * w j = -∑ j, col i j * z j := by
      rw [Fintype.sum_prod_type, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp [A, z]
      ring
    rw [eq, neg_nonneg, Fintype.sum_option]
    change (turn D *ᵥ x) i * z none + (game D s *ᵥ fun j => z (some j)) i ≤ 0
    linarith only [low]
  obtain ⟨y, nn, one, cap⟩ := (Endpoint.minimax A).mp test
  have eq (j) : ∑ i, y i * col i j = 0 := by
    have l := cap (j,false)
    have u := cap (j,true)
    simp [A] at l u
    exact le_antisymm l u
  exact ⟨y, nn, one, funext fun j => eq (some j), eq none⟩

end
end LeanCH.DirectCapstone.Tangent
