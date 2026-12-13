import checkpoints.direct_capstone.DirectCH.SkewLimit
import checkpoints.direct_capstone.DirectCH.ContactCertificate

/-! # Contact certificates exclude full support at the Seymour endpoint -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Skew
open Finset UnitLoads
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {x : V → ℝ}

open SeymourCuts UnitLoads.Pressure

omit [Fintype V] in
lemma reverse (D : V → V → Prop) [DecidableRel D] (s : ℝ) :
    game (revAdj D) s = (game D s)ᵀ := by
  rw [game, shiftMat_reverse, game, Matrix.transpose_sub, Matrix.transpose_smul]
  rfl

variable [Nonempty V]

/-- The coupled contact law is a certificate throughout the interval.
Its bound at zero is the shifted cap, and it is exact at one. -/
theorem no_base (hf : IsQFree D 3) (seed : Live D t)
    (pos : ∀ i, 0 < x i) (base : Base D x) : False := by
  obtain ⟨p, q, C⟩ := Contact.coupled_reverse hf pos base
  have low (i) : (q ᵥ* game D t) i ≤ 0 := by
    rw [← Matrix.mulVec_transpose, ← reverse, load]
    have cap := (Contact.coupled_cap C i).1
    unfold outgoing at cap
    have tie := C.right i
    have sum := SeymourCuts.mass C.free q i
    linarith only [sum, tie, C.unit,
      mul_nonneg (sub_nonneg.mpr seed.1.2) (sub_nonneg.mpr cap),
      congrArg (fun r : ℝ => t * r) sum, congrArg (fun r : ℝ => t * r) tie,
      congrArg (fun r : ℝ => t * r) C.unit]
  obtain ⟨_, z, pz, rows⟩ := seed
  have high : 0 < q ⬝ᵥ (game D t *ᵥ z) := by
    obtain ⟨j, hj, nz⟩ := exists_ne_zero_of_sum_ne_zero (C.unit.trans_ne one_ne_zero)
    exact sum_pos' (fun i _ => mul_nonneg (C.nn i) (rows i).le)
      ⟨j, hj, mul_pos ((C.nn j).lt_of_ne nz.symm) (rows j)⟩
  rw [Matrix.dotProduct_mulVec] at high
  exact high.not_ge (sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (low i) (pz i).le)

theorem boundary (hf : IsQFree D 3) (seed : Live D t) (nn : ∀ i, 0 ≤ x i)
    (z : game D 1 *ᵥ x = 0) : ∃ i, x i = 0 := by
  by_contra! miss
  apply no_base hf seed (fun i => (nn i).lt_of_ne (miss i).symm)
  intro i
  have h : (game D 1 *ᵥ x) i = 0 := congrFun z i
  rw [load] at h
  linarith only [h, SeymourCuts.mass hf x i]

omit [Nonempty V] in
theorem First.back (F : First D) (seed : Live D t) : Live (revAdj D) t := by
  obtain ⟨_, y, _, py, _, b⟩ := F.pair seed
  exact ⟨seed.1, y, py, fun i => by rw [reverse, Matrix.mulVec_transpose, b]; exact one_pos⟩

/-- Even if one endpoint vector has zero coordinates the other side
cannot have full support. -/
theorem First.endpoint (F : First D) (seed : Live D t) {y : V → ℝ}
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (a : game D 1 *ᵥ x = 0) (b : y ᵥ* game D 1 = 0) :
    (∃ i, x i = 0) ∧ ∃ j, y j = 0 := by
  refine ⟨boundary F.free seed nn a, boundary (isQFree_revAdj F.free) (F.back seed) ny ?_⟩
  rwa [reverse, Matrix.mulVec_transpose]

end
end LeanCH.DirectCapstone.Skew
