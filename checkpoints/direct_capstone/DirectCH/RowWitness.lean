import checkpoints.direct_capstone.DirectCH.RowLower

/-! # Excluding an isolated Seymour endpoint and testing both supports -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

open SeymourCuts UnitLoads.Pressure
variable [Nonempty V] {t : ℝ}

/-- At zero the minimum-order premise is strong enough for the
nonnegative version of the contact theorem. -/
theorem shifted (F : Skew.First D) (L : Live D 0) : ShiftFirst D 3 := by
  have toSkew (k) (h : ShiftFailure 3 k) : Skew.Failure k := by
    obtain ⟨hk, G, _, hf, w, pw, high⟩ := h
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    refine ⟨Fin k, inferInstance, inferInstance, inferInstance, Fintype.card_fin k, G,
      inferInstance, hf, 0, ⟨le_rfl, zero_le_one⟩, w, pw, fun i => ?_⟩
    simpa [game, shiftMat_load] using sub_pos.mpr (high i)
  have least (k) (lt : k < Fintype.card V) : ¬ShiftFailure 3 k := fun h => F.least k lt (toSkew k h)
  obtain ⟨_, z, pz, strict⟩ := L
  have rows (i) : (∑ j, z j) < z i + (3 : ℕ) * ∑ j ∈ outN D i, z j := by
    apply sub_pos.mp
    simpa [game, shiftMat_load] using strict i
  obtain ⟨m, hm, le, _, _, G, _⟩ :=
    PathPrune.first_three (shiftFailure F.free z pz rows)
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have eq : m = Fintype.card V := le.eq_or_lt.resolve_right fun lt =>
    least m lt (by simpa using shiftFailure G.free _ G.strict.choose_spec.1 G.strict.choose_spec.2)
  refine ⟨le_rfl, F.free, ?_, least, z, pz, rows⟩
  simpa [eq] using G.prior

theorem no_endpoint (F : Skew.First D) (L : Live D 0)
    (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1) (ker : game D 1 *ᵥ x = 0) : False := by
  obtain ⟨i, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  apply (shifted F L).no_nonzero_base_three nn ⟨i, (nn i).lt_of_ne nz.symm⟩
  intro j
  have h : (game D 1 *ᵥ x) j = 0 := congrFun ker j
  rw [Skew.load] at h
  linarith only [h, SeymourCuts.mass F.free x j]

omit [Nonempty V] in
theorem full_zero (nn : ∀ i, 0 ≤ x i) (one : ∑ i, x i = 1)
    (ker : game D 0 *ᵥ x = 0) : ∀ i, 0 < x i := by
  apply shift_pos (D := D) nn one
  intro i
  have h : (game D 0 *ᵥ x) i = 0 := congrFun ker i
  simpa [Skew.load, one, outgoing, sub_eq_zero] using h

/-- At the lower boundary both normalized kernels are nonnegative.
At zero the integer shift excludes every missing coordinate. -/
structure Witness (D : V → V → Prop) [DecidableRel D] (s : ℝ) (u v : V → ℝ) : Prop where
  low : 0 ≤ s
  high : s < 1
  un : ∀ i, 0 ≤ u i
  vn : ∀ i, 0 ≤ v i
  um : ∑ i, u i = 1
  vm : ∑ i, v i = 1
  right : game D s *ᵥ u = 0
  left : v ᵥ* game D s = 0
  apart : u ≠ v
  full : s = 0 → (∀ i, 0 < u i) ∧ ∀ i, 0 < v i
  cut : 0 < s → (¬Joint (revAdj (onSupport D u))) ∧
    ¬Joint (revAdj (onSupport (revAdj D) v))

omit [Nonempty V] in
theorem witness (F : Skew.First D) (seed : Live D t) {s : ℝ} {u v : V → ℝ}
    (lo : 0 ≤ s) (hi : s < 1) (un : ∀ i, 0 ≤ u i) (vn : ∀ i, 0 ≤ v i)
    (um : ∑ i, u i = 1) (vm : ∑ i, v i = 1)
    (a : game D s *ᵥ u = 0) (b : v ᵥ* game D s = 0) : Witness D s u v := by
  have br : game (revAdj D) s *ᵥ v = 0 := by rwa [Skew.reverse, Matrix.mulVec_transpose]
  refine ⟨lo, hi, un, vn, um, vm, a, b, ?_, ?_, fun pos =>
    ⟨no_child_price F.free seed pos hi un um a,
      no_child_price (isQFree_revAdj F.free) (F.back seed) pos hi vn vm br⟩⟩
  · intro eq
    subst v
    have skew : (3 - 2 * s) • (turn D *ᵥ u) = 0 := by
      rw [← Matrix.smul_mulVec, ← skew_part, Matrix.sub_mulVec, Matrix.mulVec_transpose, a, b, sub_zero]
    have nz : turn D *ᵥ u = 0 :=
      (smul_eq_zero.mp skew).resolve_left (by linarith only [hi])
    rw [game, Matrix.sub_mulVec, Matrix.smul_mulVec, nz, smul_zero, sub_zero] at a
    have z : game D t *ᵥ u = 0 := by
      rw [game, Matrix.sub_mulVec, Matrix.smul_mulVec, nz, smul_zero, sub_zero, a]
    have e := Matrix.mulVec_injective_iff_isUnit.mpr (F.unit seed)
      (z.trans (Matrix.mulVec_zero _).symm)
    simp [e] at um
  rintro rfl
  exact ⟨full_zero un um a, full_zero vn vm br⟩

end
end LeanCH.DirectCapstone.RowChoice
