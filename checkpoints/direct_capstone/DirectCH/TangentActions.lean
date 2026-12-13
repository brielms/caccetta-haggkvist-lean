import checkpoints.direct_capstone.DirectCH.TangentThree

/-! # Two weighted evaluations of a signed matrix inequality -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

/-- Left and right multiplication are independent and signed. -/
def action (C B M : Matrix V V ℝ) : Matrix V V ℝ := C * M + M * B

variable {U W : Matrix V V ℝ}

omit [DecidableEq V] in
lemma action_zero {M : Matrix V V ℝ} (r : M *ᵥ x = 0) (l : y ᵥ* M = 0)
    (C B : Matrix V V ℝ) : y ⬝ᵥ (action C B M *ᵥ x) = 0 := by
  rw [action, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, r, Matrix.mulVec_zero, zero_add,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, l, zero_dotProduct]

lemma action_affine (D : V → V → Prop) [DecidableRel D] (C B : Matrix V V ℝ) (s : ℝ) :
    action C B (game D s) =
      (1 - s) • action C B (game D 0) + s • action C B (game D 1) := by
  have h : game D s = (1 - s) • game D 0 + s • game D 1 := by
    simp only [game, zero_smul, sub_zero, one_smul, sub_smul, smul_sub]
    abel
  rw [h]
  simp only [action, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
  abel

omit [Fintype V] in
lemma reflect_game (D : V → V → Prop) [DecidableRel D] (s : ℝ) :
    game D (3 - s) = (game D s)ᵀ := by
  have h := skew_part D s
  rw [← sub_sub_cancel (game D s) (game D s)ᵀ, h]
  simp only [game, sub_smul, mul_smul, two_smul]
  abel

/-- Evaluate the SAME two matrix expressions on opposite ordered
pairs. The signs of the coefficients differ at the reflected root. -/
theorem Pair.two_actions (P : Pair D s x y) (C B : Matrix V V ℝ)
    (hu : action C B (game D 0) = U) (hw : action C B (game D 1) = W) :
    (1 - s) * (y ⬝ᵥ (U *ᵥ x)) + s * (y ⬝ᵥ (W *ᵥ x)) = 0 ∧
    (s - 2) * (x ⬝ᵥ (U *ᵥ y)) + (3 - s) * (x ⬝ᵥ (W *ᵥ y)) = 0 := by
  have h := action_zero P.right P.left C B
  have k := action_zero (M := (game D s)ᵀ) (x := y) (y := x)
    (by rw [Matrix.mulVec_transpose, P.left])
    (by rw [Matrix.vecMul_transpose, P.right]) C B
  rw [← reflect_game] at k
  simp only [action_affine, hu, hw, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul] at h k
  exact ⟨h, by linarith only [k]⟩

omit [DecidableEq V] in
lemma weight_le (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) (h : ∀ i j, U i j ≤ 0) :
    y ⬝ᵥ (U *ᵥ x) ≤ 0 :=
  sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (py i).le
    (sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h i j) (px j).le)

omit [DecidableEq V] in
lemma weight_lt (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) (h : ∀ i j, U i j ≤ 0)
    (ne : U ≠ 0) : y ⬝ᵥ (U *ᵥ x) < 0 := by
  obtain ⟨i, j, nz⟩ : ∃ i j, U i j ≠ 0 := by
    by_contra! no
    exact ne (Matrix.ext no)
  refine sum_neg' (fun a _ => mul_nonpos_of_nonneg_of_nonpos (py a).le
    (sum_nonpos fun b _ => mul_nonpos_of_nonpos_of_nonneg (h a b) (px b).le))
    ⟨i, mem_univ _, mul_neg_of_pos_of_neg (py i) ?_⟩
  exact sum_neg' (fun b _ => mul_nonpos_of_nonpos_of_nonneg (h i b) (px b).le)
    ⟨j, mem_univ _, mul_neg_of_neg_of_pos ((h i j).lt_of_ne nz) (px j)⟩

/-- A certificate consists of a signed pair of matrices. At zero
their action is nonpositive. At one they can have either sign when
the skew part is covered by the transpose of the first slack. -/
def Repair (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ C B : Matrix V V ℝ,
    let U := action C B (game D 0)
    let W := action C B (game D 1)
    (∀ i j, U i j ≤ 0) ∧
      ((U ≠ 0 ∧ ∀ i j, U j i + 2 * (W i j - W j i) ≤ 0) ∨
        ((∀ i j, W i j ≤ 0) ∧ (U ≠ 0 ∨ W ≠ 0)))

omit [DecidableEq V] in
lemma pay_skew (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (cap : ∀ i j, U j i + 2 * (W i j - W j i) ≤ 0) :
    x ⬝ᵥ (U *ᵥ y) + 2 * (y ⬝ᵥ (W *ᵥ x) - x ⬝ᵥ (W *ᵥ y)) ≤ 0 := by
  have h := weight_le (U := Uᵀ + (2 : ℝ) • (W - Wᵀ)) px py cap
  rwa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_sub, Matrix.dotProduct_transpose_mulVec,
    Matrix.dotProduct_transpose_mulVec, smul_eq_mul] at h

omit [Fintype V] [DecidableEq V] in
lemma collision {s a b c d : ℝ} (lo : 0 ≤ s) (hi : s < 1)
    (eq : (1 - s) * a + s * b = 0) (back : (s - 2) * c + (3 - s) * d = 0)
    (left : a < 0) (right : c ≤ 0) (cover : c + 2 * (b - d) ≤ 0) : False := by
  have room : 0 < 3 - s := by linarith only [hi]
  have half : 2 * d ≤ c := by
    apply le_of_mul_le_mul_left _ room
    linarith only [back, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hi).le right]
  have non : b ≤ 0 := by linarith only [cover, half]
  exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hi) left)
    (mul_nonpos_of_nonneg_of_nonpos lo non)).ne eq

theorem Pair.no_repair (P : Pair D s x y) : ¬Repair D := by
  rintro ⟨C, B, h, alt⟩
  obtain ⟨eq, back⟩ := P.two_actions C B rfl rfl
  have right := weight_le P.yp P.xp h
  rcases alt with ⟨ne, cap⟩ | ⟨le, ne | ne⟩
  · exact collision P.lower P.upper eq back (weight_lt P.xp P.yp h ne) right
      (pay_skew P.xp P.yp cap)
  · exact (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.mpr P.upper) (weight_lt P.xp P.yp h ne))
      (mul_nonpos_of_nonneg_of_nonpos P.lower (weight_le P.xp P.yp le))).ne eq
  · by_cases nz : action C B (game D 0) = 0
    · rw [nz, Matrix.zero_mulVec, dotProduct_zero, mul_zero, zero_add] at back
      exact (mul_neg_of_pos_of_neg (by linarith only [P.upper] : 0 < 3 - s)
        (weight_lt P.yp P.xp le ne)).ne back
    exact (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.mpr P.upper) (weight_lt P.xp P.yp h nz))
      (mul_nonpos_of_nonneg_of_nonpos P.lower (weight_le P.xp P.yp le))).ne eq

end
end LeanCH.DirectCapstone.Tangent
