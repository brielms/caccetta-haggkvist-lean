import checkpoints.direct_capstone.DirectCH.SkewBarrier

/-! # A positive step forces arbitrarily large skew pairing -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Skew
open Finset UnitLoads
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {x : V → ℝ}

open Filter Topology
variable [Nonempty V]

omit [Nonempty V] in
private lemma step (t h : ℝ) (x u : V → ℝ)
    (flat : game D t *ᵥ x = 1) (inc : game D t *ᵥ u = turn D *ᵥ x + 1) (i : V) :
    (game D (t + h) *ᵥ (x + h • u)) i =
      1 + h * (1 - h * (turn D *ᵥ u) i) := by
  rw [show game D (t + h) = game D t - h • turn D by
    rw [game, game, add_smul, sub_add_eq_sub_sub]]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    flat, inc, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  ring

omit [DecidableEq V] [Nonempty V] in
private lemma window (x u z : V → ℝ) (px : ∀ i, 0 < x i) (ht : t < 1) :
    ∃ h : ℝ, 0 < h ∧ t + h < 1 ∧ (∀ i, 0 < x i + h * u i) ∧
      ∀ i, 0 < 1 - h * z i := by
  have a : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have b : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h < 1 := by
    have c : Continuous (fun h : ℝ => t + h) := by fun_prop
    exact c.continuousWithinAt.eventually (Iio_mem_nhds (by simpa using ht : t + 0 < 1))
  have d : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, 0 < x i + h * u i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun h : ℝ => x i + h * u i) := by fun_prop
    exact c.continuousWithinAt.eventually (Ioi_mem_nhds (by simpa using px i : 0 < x i + 0 * u i))
  have e : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, 0 < 1 - h * z i := by
    refine eventually_all.mpr fun i => ?_
    have c : Continuous (fun h : ℝ => 1 - h * z i) := by fun_prop
    exact c.continuousWithinAt.eventually (Ioi_mem_nhds (by simp : 0 < 1 - 0 * z i))
  exact (a.and (b.and (d.and e))).exists

/-- One may prescribe any finite multiple of the total mass. An
upper bound by this multiple would allow a further positive step. -/
theorem First.large_turn (F : First D) (seed : Live D t) (k : ℝ) (hk : 0 ≤ k) :
    ∃ (s : ℝ) (x y : V → ℝ), Live D s ∧ t ≤ s ∧ s < 1 ∧
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      game D s *ᵥ x = 1 ∧ y ᵥ* game D s = 1 ∧
      k * (∑ i, x i) < y ⬝ᵥ (turn D *ᵥ x) := by
  let b := k + 1
  have hb : 0 ≤ b := add_nonneg hk zero_le_one
  obtain ⟨a, s, x, y, _, ts, L, px, py, eq, rev, mass, best⟩ := F.at_last seed b hb
  have st := stop F.free L
  refine ⟨s, x, y, L, ts, st, px, py, eq, rev, ?_⟩
  by_contra! small
  let u := (game D s)⁻¹ *ᵥ (turn D *ᵥ x + 1)
  have inc : game D s *ᵥ u = turn D *ᵥ x + 1 := F.solve L _
  have same : (∑ i, y i) = ∑ i, x i := by
    have h := Matrix.dotProduct_mulVec y (game D s) x
    rw [eq, rev] at h
    simpa [dotProduct] using h
  have slope : (∑ i, u i) ≤ b * ∑ i, x i := by
    have h := Matrix.dotProduct_mulVec y (game D s) u
    rw [inc, rev, dotProduct_add] at h
    simp only [show y ⬝ᵥ (1 : V → ℝ) = ∑ i, y i by simp [dotProduct],
      show (1 : V → ℝ) ⬝ᵥ u = ∑ i, u i by simp [dotProduct], same] at h
    unfold b
    linarith only [small, h]
  obtain ⟨h, hp, h1, pos, pay⟩ := window x u (turn D *ᵥ u) px st
  apply (lt_add_of_pos_right s hp).not_ge
  apply best _ (x + h • u)
  refine ⟨⟨add_nonneg L.1.1 hp.le, h1.le⟩, fun i => (pos i).le, fun i => ?_, ?_⟩
  · rw [step s h x u eq inc i]
    exact le_add_of_nonneg_right (mul_nonneg hp.le (pay i).le)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
  calc
    _ ≤ (∑ i, x i) * (b * h + 1) := by linarith only [mul_le_mul_of_nonneg_left slope hp.le]
    _ ≤ (∑ i, x i) * Real.exp (b * h) := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (sum_nonneg fun i _ => (px i).le)
    _ ≤ a * Real.exp (b * s) * Real.exp (b * h) :=
      mul_le_mul_of_nonneg_right mass (Real.exp_pos _).le
    _ = _ := by rw [mul_add, Real.exp_add, mul_assoc]

end
end LeanCH.DirectCapstone.Skew
