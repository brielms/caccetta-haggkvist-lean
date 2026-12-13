import checkpoints.direct_capstone.DirectCH.PaymentThree

/-! # Three linear coefficient tests cover the entire interpolation interval -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open Skew

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

def mixVec (t : ℝ) (a b : V → ℝ) := (1 - t) • a + t • b

/-- Unnormalized middle Bernstein coefficient, so all three tests
use only additions and integer matrix entries. -/
def ThreeTests (D : V → V → Prop) [DecidableRel D] (a b f g : V → ℝ) (j : V) : Prop :=
  (game D 0 *ᵥ a) j ≤ f j ∧ (game D 1 *ᵥ b) j ≤ g j ∧
    (game D 0 *ᵥ b) j + (game D 1 *ᵥ a) j ≤ f j + g j

theorem ThreeTests.at_parameter {a b f g : V → ℝ} {j : V} {t : ℝ}
    (T : ThreeTests D a b f g j) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (game D t *ᵥ mixVec t a b) j ≤ mixVec t f g j := by
  have line : game D t = (1 - t) • game D 0 + t • game D 1 := by
    ext i k
    simp only [game, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨lo, hi, mid⟩ := T
  have l := mul_le_mul_of_nonneg_left lo (sq_nonneg (1 - t))
  have h := mul_le_mul_of_nonneg_left hi (sq_nonneg t)
  have m := mul_le_mul_of_nonneg_left mid (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  rw [line]
  simp only [mixVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [l, h, m]

def symPart (D : V → V → Prop) [DecidableRel D] := game D 0 + (game D 0)ᵀ

omit [Fintype V] in
theorem symPart_eq (D : V → V → Prop) [DecidableRel D] (t : ℝ) :
    symPart D = game D t + (game D t)ᵀ := by
  ext i j
  simp only [symPart, game, Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, turn, Matrix.of_apply]
  ring

/-- One finite linear feasibility problem per deletion. All four
vectors may depend on the deletion. -/
def Affine (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ i, ∃ a b c d : V → ℝ,
    (∀ j, 0 ≤ a j) ∧ (∀ j, 0 ≤ b j) ∧ (∀ j, 0 ≤ c j) ∧ (∀ j, 0 ≤ d j) ∧
    a i = 0 ∧ b i = 0 ∧ (∑ j, a j) = 1 ∧ (∑ j, b j) = 1 ∧
    (∀ j, j ≠ i → ThreeTests D a b 0 0 j) ∧
    ∀ j, ThreeTests D c d (symPart D *ᵥ a) (symPart D *ᵥ b) j

theorem Affine.interval (A : Affine D) : PaidInterval D := by
  intro t ht ρ hr
  have hh : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have mix {x y : V → ℝ} (nx : ∀ j, 0 ≤ x j) (ny : ∀ j, 0 ≤ y j) (j) :
      0 ≤ mixVec t x y j :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hh.2) (nx j)) (mul_nonneg hh.1 (ny j))
  left
  intro i
  obtain ⟨a, b, c, d, na, nb, nc, nd, za, zb, ma, mb, off, cap⟩ := A i
  refine ⟨mixVec t a b, mixVec t c d, mix na nb, ?_, ⟨?_, ?_⟩, mix nc nd, ?_⟩
  · simp [mixVec, za, zb]
  · simp only [mixVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, ma, mb]
    ring
  · intro j ne
    simpa [mixVec] using (off j ne).at_parameter hh
  intro j
  apply le_add_of_le_of_nonneg _ (mul_nonneg hr.le (sum_nonneg fun k _ => mix nc nd k))
  rw [← symPart_eq]
  simpa only [mixVec, Matrix.mulVec_add, Matrix.mulVec_smul] using (cap j).at_parameter hh

end
end LeanCH.DirectCapstone.DeletionFrame
namespace LeanCH.DirectCapstone
open DeletionFrame

theorem literal_CH3_of_affine_payments {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U],
      2 ≤ Fintype.card U → Fintype.card U ≤ n →
      ∀ (D : U → U → Prop) [DecidableRel D], Skew.First D → ShortReturnComplete D 3 →
        Skew.Crossing D → DeletionFrame.Affine D ∨ DeletionFrame.Affine (revAdj D)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_nonedge_payments hn hr hloop hmin hnr
  intro U _ _ _ many le D _ F sat cross t ht ρ hr
  rcases test U many le D F sat cross with A | A
  · exact A.interval t ht ρ hr
  have H := A.interval t ht ρ hr
  rw [Skew.reverse, Matrix.transpose_transpose] at H
  exact H.symm

end LeanCH.DirectCapstone
