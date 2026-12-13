import checkpoints.direct_capstone.DirectCH.TangentLinear

/-! # Balancing the slack of a family of deletions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Restore
open Finset UnitLoads Skew RowChoice Tangent
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {T : Finset V}

/-- Each index has one exceptional entry, its own. The unexceptional
entries define transfers between indices. Balance all transfers at
once, without a connectivity or a strictness assumption. -/
theorem balance {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (R : I → I → ℝ) (off : ∀ i j, j ≠ i → R i j ≤ 0) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      ∀ j, (∑ i, a i * R i j) = a j * ∑ k, R j k := by
  let B (i j : I) := (if j = i then ∑ k, R i k else 0) - R i j
  have pick (x : I → ℝ) (_ : ∀ j, 0 ≤ x j) : ∃ i, 0 ≤ ∑ j, B i j * x j := by
    obtain ⟨i, _, lo⟩ := exists_min_image univ x univ_nonempty
    refine ⟨i, ?_⟩
    simp only [B, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, sub_nonneg, sum_mul]
    apply sum_le_sum
    intro j _
    by_cases e : j = i
    · exact le_of_eq (by rw [e])
    exact mul_le_mul_of_nonpos_left (lo j (mem_univ j)) (off i j e)
  obtain ⟨a, nn, one, cap⟩ := (Endpoint.minimax B).mp pick
  have zero : (∑ j, ∑ i, a i * B i j) = 0 := by
    rw [sum_comm]
    simp [← mul_sum, B, sum_sub_distrib]
  refine ⟨a, nn, one, fun j => ?_⟩
  have eq := (sum_eq_zero_iff_of_nonneg (fun k _ => cap k)).mp zero j (mem_univ j)
  simp only [B, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    ite_true, sub_eq_zero] at eq
  exact eq.symm

omit [Fintype V] in
/-- Exact mixed row at each restored vertex. Vertices outside the
selected set remain nonpositive. -/
theorem settle (ne : T.Nonempty) (R : T → V → ℝ)
    (off : ∀ i j, j ≠ i.val → R i j ≤ 0) :
    ∃ a : T → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      (∀ j : T, (∑ i, a i * R i j.val) = a j * ∑ k : T, R j k.val) ∧
      ∀ j ∉ T, (∑ i, a i * R i j) ≤ 0 := by
  let _ : Nonempty T := ne.to_subtype
  obtain ⟨a, nn, one, eq⟩ := balance (fun i j : T => R i j)
    (fun i j h => off i j (fun e => h (Subtype.ext e)))
  refine ⟨a, nn, one, eq, fun j hj => sum_nonpos fun i _ => ?_⟩
  exact mul_nonpos_of_nonneg_of_nonpos (nn i) (off i j (fun e => hj (e.symm ▸ i.property)))

omit [DecidableEq V] in
lemma mixture (M : Matrix V V ℝ) (p : T → V → ℝ) (a : T → ℝ) (j : V) :
    (M *ᵥ (∑ i, a i • p i)) j = ∑ i, a i * (M *ᵥ p i) j := by
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [Fintype V] in
lemma mixed_le {R : T → V → ℝ} {a : T → ℝ} (nn : ∀ i, 0 ≤ a i)
    (eq : ∀ j : T, (∑ i, a i * R i j.val) = a j * ∑ k : T, R j k.val)
    (ext : ∀ j ∉ T, (∑ i, a i * R i j) ≤ 0)
    (total : ∀ i, (∑ k : T, R i k.val) ≤ 0) (j : V) :
    (∑ i, a i * R i j) ≤ 0 := by
  by_cases hj : j ∈ T
  · exact (eq ⟨j, hj⟩).trans_le (mul_nonpos_of_nonneg_of_nonpos (nn _) (total _))
  exact ext j hj

/-- An envelope for the row errors makes the same mixture work for
every matrix satisfying the envelope. -/
theorem cover (ne : T.Nonempty) (R : T → V → ℝ)
    (off : ∀ i j, j ≠ i.val → R i j ≤ 0) (total : ∀ i, (∑ k : T, R i k.val) ≤ 0)
    (p : T → V → ℝ) :
    ∃ a : T → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
      ∀ M : Matrix V V ℝ, (∀ i j, (M *ᵥ p i) j ≤ R i j) →
        ∀ j, (M *ᵥ (∑ i, a i • p i)) j ≤ 0 := by
  obtain ⟨a, nn, one, eq, ext⟩ := settle ne R off
  refine ⟨a, nn, one, fun M le j => ?_⟩
  rw [mixture]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i j) (nn i)).trans
    (mixed_le nn eq ext total j)

omit [DecidableEq V] in
lemma probability (p : T → V → ℝ) (a : T → ℝ)
    (pn : ∀ i j, 0 ≤ p i j) (pm : ∀ i, ∑ j, p i j = 1)
    (nn : ∀ i, 0 ≤ a i) (one : ∑ i, a i = 1) :
    (∀ j, 0 ≤ (∑ i, a i • p i) j) ∧ ∑ j, (∑ i, a i • p i) j = 1 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun j => sum_nonneg fun i _ => mul_nonneg (nn i) (pn i j), ?_⟩
  rw [sum_comm]
  simp only [← mul_sum, pm, mul_one, one]

end
end LeanCH.DirectCapstone.Restore
