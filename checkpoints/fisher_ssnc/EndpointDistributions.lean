import checkpoints.fisher_ssnc.EndpointCone

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two raw equalizers give the marginals of this corrected inverse. -/
def endpointKernel (M : Matrix V V ℝ) (x y : V → ℝ) : Matrix V V ℝ :=
  fun i j => (1 - ∑ k, x k) * M⁻¹ i j + x i * y j

private theorem kernel_row {M : Matrix V V ℝ} (unit : IsUnit M.det)
    {x y : V → ℝ} (hx : ∀ j, row M x j = 1) (hy : ∀ j, col M y j = 1)
    (sums : ∑ j, x j = ∑ j, y j) (i : V) :
    (∑ j, endpointKernel M x y i j) = x i ∧
    ∀ k, col M (endpointKernel M x y i) k = x i + (1-∑ j, x j)*bit (i=k) := by
  have eq : M.mulVec x = fun _ => 1 := funext hx
  have back := congrArg (fun v => M⁻¹.mulVec v) eq
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M unit, Matrix.one_mulVec] at back
  have mass : ∑ j, M⁻¹ i j = x i := by
    simpa [Matrix.mulVec, dotProduct] using (congrFun back i).symm
  constructor
  · simp only [endpointKernel, sum_add_distrib, ← mul_sum, mass, ← sums]
    ring
  · intro k
    have prod : col M (fun j => M⁻¹ i j) k = bit (i=k) := by
      calc
        _ = (1 : Matrix V V ℝ) i k := congrArg (fun T : Matrix V V ℝ => T i k)
          (Matrix.nonsing_inv_mul M unit)
        _ = _ := by by_cases h : i=k <;> simp [Matrix.one_apply,bit,h]
    simp only [col, endpointKernel, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    change (1-∑ j,x j)*col M (fun j => M⁻¹ i j) k + x i * col M y k = _
    rw [prod,hy]
    ring

omit [DecidableEq V] in
private theorem normalized_spike {M : Matrix V V ℝ} {e : V → ℝ} {d h : ℝ} (i : V)
    (positive : 0 < d) (nonneg : ∀ j, 0 ≤ e j) (mass : ∑ j, e j = d)
    (load : ∀ k, col M e k = d + h * bit (i = k)) :
    (fun j => e j / d) ∈ simplex ∧
    ∀ k, col M (fun j => e j / d) k = 1 + (h/d)*bit (i=k) := by
  refine ⟨⟨fun j => div_nonneg (nonneg j) positive.le, by
    rw [← sum_div, mass, div_self positive.ne']⟩, fun k => ?_⟩
  have scale : col M (fun j => e j/d) k = col M e k / d := by
    simp only [col, div_mul_eq_mul_div, sum_div]
  rw [scale, load, add_div, div_self positive.ne', div_mul_eq_mul_div]

/-- Both families of corrected-inverse distributions. Every row and column has
one exceptional load. The row-deletion witnesses suffice for both families. -/
theorem endpoint_kernel_distributions [Nonempty V] {M : Matrix V V ℝ} (unit : IsUnit M.det)
    {x y : V → ℝ} (hx : ∀ j, row M x j = 1) (hy : ∀ j, col M y j = 1)
    (xp : ∀ j, 0 < x j) (yp : ∀ j, 0 < y j) (sums : ∑ j, x j = ∑ j, y j)
    (low : ∑ j, x j < 1) (child : DeletionFeasible (fun i j => M i j - 1)) :
    let E := endpointKernel M x y
    (∀ i, (fun j => E i j / x i) ∈ simplex ∧
      ∀ k, col M (fun j => E i j / x i) k = 1 + ((1-∑ j,x j)/x i)*bit (i=k)) ∧
    (∀ j, (fun i => E i j / y j) ∈ simplex ∧
      ∀ k, row M (fun i => E i j / y j) k = 1 + ((1-∑ i,x i)/y j)*bit (j=k)) := by
  let E := endpointKernel M x y
  have nn i j : 0 ≤ E i j := endpoint_inverse_entry_bound unit hx hy yp sums low child i j
  have trRow j : row M.transpose y j = col M y j := by simp [row,col,mul_comm]
  have trCol j : col M.transpose x j = row M x j := by simp [row,col,mul_comm]
  have trKernel j i : endpointKernel M.transpose y x j i = E i j := by
    simp only [endpointKernel,E,← Matrix.transpose_nonsing_inv, Matrix.transpose_apply,← sums]
    ring
  constructor
  · intro i
    obtain ⟨mass,load⟩ := kernel_row unit hx hy sums i
    exact normalized_spike i (xp i) (nn i) mass load
  · intro j
    obtain ⟨mass,load⟩ := kernel_row (Matrix.isUnit_det_transpose M unit)
      (fun k => (trRow k).trans (hy k)) (fun k => (trCol k).trans (hx k)) sums.symm j
    have te : endpointKernel M.transpose y x j = fun i => E i j := funext (trKernel j)
    rw [te] at mass load
    rw [← sums] at load
    have h := normalized_spike j (yp j) (fun i => nn i j) mass load
    refine ⟨h.1, fun k => ?_⟩
    simpa only [row,col,Matrix.transpose_apply,mul_comm] using h.2 k

/-- In the outgoing supersolution simplex, the surplus determines the unique
mixture of the inverse rows. This identity reconstructs the original density. -/
theorem endpoint_surplus_coordinates {M : Matrix V V ℝ} (unit : IsUnit M.det)
    {x y w : V → ℝ} (hx : ∀ j, row M x j = 1) (hy : ∀ j, col M y j = 1)
    (xp : ∀ j, 0 < x j) (low : ∑ j, x j < 1) (hw : w ∈ simplex)
    (super : ∀ i, 1 ≤ col M w i) :
    let a i := x i * (col M w i - 1) / (1-∑ j,x j)
    a ∈ simplex ∧ ∀ j, ∑ i, a i * (endpointKernel M x y i j / x i) = w j := by
  let h := 1-∑ j,x j
  let r i := col M w i - 1
  have hp : 0 < h := sub_pos.mpr low
  have pay := payoff_transpose M x w
  change (∑ i,w i*row M x i) = ∑ i,x i*col M w i at pay
  simp only [hx,mul_one,hw.2] at pay
  have total : ∑ i, x i*r i = h := by
    simp only [r,mul_sub,mul_one,sum_sub_distrib,h,← pay]
  have inv : ∀ j, ∑ i, r i * M⁻¹ i j = w j - y j := by
    have R : Matrix.vecMul w M - Matrix.vecMul y M = r := by
      funext i
      change col M w i - col M y i = _
      rw [hy]
    have eq := congrArg (fun v => Matrix.vecMul v M⁻¹) R
    rw [Matrix.sub_vecMul,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ unit,
      Matrix.vecMul_one,Matrix.vecMul_one] at eq
    exact fun j => (congrFun eq j).symm
  refine ⟨⟨fun i => div_nonneg (mul_nonneg (xp i).le (sub_nonneg.mpr (super i))) hp.le,?_⟩,?_⟩
  · change (∑ i, x i*r i/h)=1
    rw [← sum_div,total,div_self hp.ne']
  · intro j
    have split i : (x i*r i/h)*(endpointKernel M x y i j/x i) =
        r i*M⁻¹ i j + (x i*r i/h)*y j := by
      change (x i*r i/h)*((h*M⁻¹ i j+x i*y j)/x i) = _
      field_simp [hp.ne',(xp i).ne']
    change (∑ i, (x i*r i/h)*(endpointKernel M x y i j/x i))=w j
    simp only [split,sum_add_distrib,← sum_mul,← sum_div,inv,total,div_self hp.ne',one_mul]
    ring

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.endpoint_kernel_distributions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.endpoint_kernel_distributions

/-- info: 'LeanCH.Fisher.endpoint_surplus_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.endpoint_surplus_coordinates
