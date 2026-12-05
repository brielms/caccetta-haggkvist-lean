import checkpoints.fisher_ssnc.EndpointInverse

/-! A simultaneous consequence of all one-vertex deletion witnesses.
For the CH endpoint the centered matrix is I + q Aᵀ - J. -/

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

/-- Feasibility on every vertex deletion, in the ambient coordinates of a
centered cost matrix. The omitted column has no imposed bound. -/
def DeletionFeasible (C : I → I → ℝ) : Prop :=
  ∀ j, ∃ p ∈ simplex, p j = 0 ∧ ∀ i, i ≠ j → row C p i ≤ 0

/-- On a hereditary-minimal strict game, the transposed centered matrix
reflects the nonnegative cone. The minimizing ratio selects the deletion. -/
theorem deletion_cone {C : I → I → ℝ} (child : DeletionFeasible C)
    {y : I → ℝ} (hy : ∀ i, 0 < y i) (strict : ∀ i, 0 < col C y i)
    {z : I → ℝ} (test : ∀ i, 0 ≤ col C z i) : ∀ i, 0 ≤ z i := by
  classical
  by_contra! neg
  obtain ⟨k,hk⟩ := neg
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => z i / y i) univ_nonempty
  let a := z j / y j
  have ha : a < 0 := (hj k (mem_univ _)).trans_lt (div_neg_of_neg_of_pos hk (hy k))
  let f i := z i-a*y i
  have pos i : 0 ≤ f i := sub_nonneg.mpr ((le_div_iff₀ (hy i)).mp (hj i (mem_univ _)))
  have zero : f j = 0 := by simp [f,a,(hy j).ne']
  have cost i : 0 < col C f i := by
    have eq : col C f i = col C z i - a*col C y i := by
      simp only [col,f,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    rw [eq]
    linarith only [test i,mul_neg_of_neg_of_pos ha (strict i)]
  obtain ⟨p,hp,_,bounds⟩ := child j
  have lo : payoff C p f ≤ 0 := by
    apply sum_nonpos
    intro i _
    by_cases h : i=j
    · simp [h,zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (pos i) (bounds i h)
  have existsPos : ∃ t, 0 < p t := by
    by_contra! no
    have eq : ∀ i, p i = 0 := fun i => le_antisymm (no i) (hp.1 i)
    have norm := hp.2
    simp [eq] at norm
  obtain ⟨t,ht⟩ := existsPos
  rw [payoff_transpose] at lo
  exact lo.not_gt (sum_pos' (fun i _ => mul_nonneg (hp.1 i) (cost i).le)
    ⟨t,mem_univ _,mul_pos ht (cost t)⟩)

variable [DecidableEq I]

/-- All entries of the inverse are nonnegative. Each row of the inverse
is tested by the same collection of feasible child distributions. -/
theorem centered_inverse_nonneg {C : Matrix I I ℝ} (unit : IsUnit C.det)
    (child : DeletionFeasible C) {y : I → ℝ} (hy : ∀ i, 0 < y i)
    (strict : ∀ i, 0 < col C y i) (i j : I) : 0 ≤ C⁻¹ i j := by
  apply deletion_cone child hy strict (z := fun k => C⁻¹ i k) _ j
  intro k
  change 0 ≤ (C⁻¹*C) i k
  rw [Matrix.nonsing_inv_mul _ unit]
  simp [Matrix.one_apply]
  positivity

omit [Nonempty I] in
private theorem corrected_row {M : Matrix I I ℝ} (unit : IsUnit M.det)
    {x y : I → ℝ} (hx : ∀ j, row M x j = 1) (hy : ∀ j, col M y j = 1)
    (sums : ∑ j, x j = ∑ j, y j) (i k : I) :
    let s := ∑ j,x j
    col (fun a b => M a b-1) (fun a => (1-s)*M⁻¹ i a + x i*y a) k =
      (1-s)*((1:Matrix I I ℝ) i k) := by
  let s := ∑ j,x j
  let C a b := M a b-1
  let z a := (1-s)*M⁻¹ i a + x i*y a
  change col C z k = _
  have center : col C z k = col M z k - ∑ a,z a := by simp [col,C,mul_sub,sum_sub_distrib]
  have invCol : col M (fun a => M⁻¹ i a) k = (1 : Matrix I I ℝ) i k := by
    exact congrArg (fun N : Matrix I I ℝ => N i k) (Matrix.nonsing_inv_mul M unit)
  have invSum : ∑ a, M⁻¹ i a = x i := by
    have eq : M.mulVec x = fun _ => 1 := funext hx
    have back := congrArg (fun v => M⁻¹.mulVec v) eq
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M unit,Matrix.one_mulVec] at back
    simpa [Matrix.mulVec,dotProduct] using (congrFun back i).symm
  rw [center]
  simp only [col,z,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  change (1-s)*col M (fun a => M⁻¹ i a) k + x i*col M y k -
    ((1-s)*(∑ a, M⁻¹ i a) + x i*(∑ a,y a)) = _
  rw [invCol,hy,invSum,← sums]
  change (1-s)*_ + x i*1 - ((1-s)*x i+x i*s) = _
  ring

omit [Nonempty I] in
/-- The centered inverse from both raw endpoint equalizers, at any mass
different from one. -/
theorem endpoint_centered_inverse {M : Matrix I I ℝ} (unit : IsUnit M.det)
    {x y : I → ℝ} (hx : ∀ j, row M x j = 1) (hy : ∀ j, col M y j = 1)
    (sums : ∑ j, x j = ∑ j, y j) (gap : ∑ j, x j ≠ 1) :
    let s := ∑ j,x j
    let C : Matrix I I ℝ := fun a b => M a b-1
    C⁻¹ = fun i j => ((1-s)*M⁻¹ i j+x i*y j)/(1-s) := by
  let s := ∑ j,x j
  have nz : 1-s ≠ 0 := sub_ne_zero.mpr gap.symm
  apply Matrix.inv_eq_left_inv
  ext i k
  change (∑ a, (((1-s)*M⁻¹ i a+x i*y a)/(1-s))*(M a k-1)) = _
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  rw [div_eq_iff nz]
  exact (corrected_row unit hx hy sums i k).trans (mul_comm ..)

/-- The entrywise rank-one bound in terms of the original cost inverse.
This form also applies at other endpoints with a common all-ones right side. -/
theorem endpoint_inverse_entry_bound {M : Matrix I I ℝ} (unit : IsUnit M.det)
    {x y : I → ℝ} (hx : ∀ j, row M x j = 1) (hy : ∀ j, col M y j = 1)
    (yp : ∀ j, 0 < y j) (sums : ∑ j, x j = ∑ j, y j) (low : ∑ j, x j < 1)
    (child : DeletionFeasible (fun i j => M i j - 1)) (i j : I) :
    0 ≤ (1-∑ k, x k)*M⁻¹ i j + x i*y j := by
  let s := ∑ j, x j
  have strict k : 0 < col (fun a b => M a b-1) y k := by
    simp only [col,mul_sub,mul_one,sum_sub_distrib]
    change 0 < col M y k - ∑ a,y a
    rw [hy,← sums]
    linarith
  apply deletion_cone child yp strict (z := fun k => (1-s)*M⁻¹ i k + x i*y k) _ j
  intro k
  rw [corrected_row unit hx hy sums]
  exact mul_nonneg (sub_nonneg.mpr low.le) (by by_cases e : i=k <;> simp [Matrix.one_apply,e])

omit [Nonempty I] [DecidableEq I] in
/-- Nonnegative fractional entries with exact Hadamard exclusions have
oriented triangle-free positive support. -/
theorem hadamard_support {W : Matrix I I ℝ} (nonneg : ∀ i j, 0 ≤ W i j)
    (pairs : ∀ i j, W i j * W j i = 0) (triples : ∀ i j, (W * W) i j * W j i = 0) :
    (∀ i j, 0 < W i j → ¬ 0 < W j i) ∧
      (∀ i j k, 0 < W i j → 0 < W j k → ¬ 0 < W k i) := by
  refine ⟨fun i j a b => (mul_pos a b).ne' (pairs i j),?_⟩
  intro i j k a b c
  have path : 0 < (W*W) i k := sum_pos' (fun t _ => mul_nonneg (nonneg i t) (nonneg t k))
    ⟨j,mem_univ _,mul_pos a b⟩
  exact (mul_pos path c).ne' (triples i k)

omit [Nonempty I] [DecidableEq I] in
/-- A CH certificate for the positive support works for every weighting
of its arcs in [0,1]. -/
theorem fractional_of_support {W : Matrix I I ℝ} {q : ℝ} (hq : 0 ≤ q)
    (bounded : ∀ i j, W i j ≤ 1) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (bound : ∀ j, p j + q * weight p (fun i => 0 < W i j) ≤ 1) (j : I) :
    p j + q*col W p j ≤ 1 := by
  have cmp : col W p j ≤ weight p (fun i => 0 < W i j) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp i)
    by_cases h : 0 < W i j
    · simpa [bit,h] using bounded i j
    · simpa [bit,h] using le_of_not_gt h
  linarith only [bound j,mul_le_mul_of_nonneg_left cmp hq]

omit [Nonempty I] [DecidableEq I] in
/-- The two directions of a hereditary mixed-cost certificate on a pair
already cap the individual arc weights by one. -/
theorem entry_le_one_of_hereditary_mixed {W : Matrix I I ℝ} (nn : ∀ i j, 0 ≤ W i j)
    (loops : ∀ i, W i i = 0)
    (mixed : ∀ S : Finset I, S.Nonempty → ∃ p ∈ simplex,
      (∀ i, i ∉ S → p i = 0) ∧ ∀ j ∈ S, p j + 2*row W p j + col W p j ≤ 1)
    (i j : I) : W i j ≤ 1 := by
  classical
  by_cases eq : i=j
  · subst j; simp [loops]
  obtain ⟨p,hp,sup,bound⟩ := mixed {i,j} (by simp)
  have norm : p i + p j = 1 := by
    have s := sum_subset (s₁ := ({i,j} : Finset I)) (s₂ := univ) (f := p) (subset_univ _)
      (fun k _ nk => sup _ nk)
    simpa [eq,hp.2] using s
  have term₁ : W i j*p j ≤ row W p i := single_le_sum (fun t _ => mul_nonneg (nn i t) (hp.1 t)) (mem_univ j)
  have term₂ : p i*W i j ≤ col W p j := single_le_sum (fun t _ => mul_nonneg (hp.1 t) (nn t j)) (mem_univ i)
  have ni : 0 ≤ col W p i := sum_nonneg (fun t _ => mul_nonneg (hp.1 t) (nn t i))
  have nj : 0 ≤ row W p j := sum_nonneg (fun t _ => mul_nonneg (nn j t) (hp.1 t))
  by_contra! big
  have a := bound i (by simp)
  have b := bound j (by simp)
  have pos : 0 < W i j * (p i+p j) - (p i+p j) := by rw [norm]; linarith
  nlinarith only [a,b,term₁,term₂,ni,nj,norm,pos,mul_nonneg (nn i j) (hp.1 j)]

omit [Nonempty I] [DecidableEq I] in
/-- Any fractional endpoint failure satisfying the exact local products
and hereditary mixed bounds transfers to its triangle-free Boolean support. -/
theorem fractional_counterexample_support {W : Matrix I I ℝ} {c : ℝ} (hc : 0 ≤ c)
    (nn : ∀ i j, 0 ≤ W i j) (two : ∀ i j, W i j * W j i = 0)
    (three : ∀ i j, (W * W) i j * W j i = 0)
    (mixed : ∀ S : Finset I, S.Nonempty → ∃ p ∈ simplex,
      (∀ i, i ∉ S → p i=0) ∧ ∀ j ∈ S, p j + 2*row W p j + col W p j ≤ 1)
    (bad : ¬ ∃ p ∈ simplex, ∀ j, p j+c*col W p j ≤ 1) :
    let A i j := 0 < W i j
    (∀ i j, A i j → ¬ A j i) ∧ (∀ i j k, A i j → A j k → ¬ A k i) ∧
      ¬ ∃ p ∈ simplex, ∀ j, p j+c*weight p (fun i => A i j) ≤ 1 := by
  have h := hadamard_support nn two three
  refine ⟨h.1,h.2,?_⟩
  rintro ⟨p,hp,bounds⟩
  have loop i : W i i = 0 := by rcases mul_eq_zero.mp (two i i) with e | e <;> exact e
  exact bad ⟨p,hp,fractional_of_support hc (entry_le_one_of_hereditary_mixed nn loop mixed) hp.1 bounds⟩

omit [Nonempty I] [DecidableEq I] in
/-- Pairing one Seymour density with both equalizers gives opposite mandatory
signs with an explicit margin in terms of the two masses. -/
theorem endpoint_skew_margins {W : Matrix I I ℝ} {x y p : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hp : p ∈ simplex)
    (incoming : ∀ i, x i + 3 * col W x i = 1) (outgoing : ∀ i, y i + 3 * row W y i = 1)
    (mixed : ∀ i, p i + 2 * col W p i + row W p i ≤ 1) :
    2*(∑ i, p i*(row W x i-col W x i)) ≤ (∑ i, x i)-1 ∧
      1-(∑ i,y i) ≤ ∑ i, p i*(row W y i-col W y i) := by
  have twice (a b : ℝ) : a*(2*b)=2*(a*b) := by ring
  have transfer (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
      (∑ i, p i*(v i + 2*row W v i + col W v i)) ≤ ∑ i, v i := by
    have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (mixed i) (hv i))
    simp only [mul_add,mul_one,sum_add_distrib,twice,← mul_sum] at h ⊢
    have a := payoff_transpose W v p
    have b := payoff_transpose W p v
    unfold payoff at a b
    have comm : (∑ i, p i*v i) = ∑ i, v i*p i := sum_congr rfl (fun _ _ => mul_comm ..)
    linarith only [a,b,comm,h]
  have ax i : x i + 2*row W x i + col W x i = 1+2*(row W x i-col W x i) := by
    linarith only [incoming i]
  have ay i : y i + 2*row W y i + col W y i = 1-(row W y i-col W y i) := by
    linarith only [outgoing i]
  have a := transfer x hx
  have b := transfer y hy
  simp only [ax,mul_add,mul_one,twice,sum_add_distrib,← mul_sum,hp.2] at a
  simp only [ay,mul_sub,mul_one,sum_sub_distrib,hp.2] at b
  simp only [mul_sub,sum_sub_distrib] at a ⊢
  exact ⟨by linarith only [a],by linarith only [b]⟩

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.deletion_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.deletion_cone

/-- info: 'LeanCH.Fisher.centered_inverse_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.centered_inverse_nonneg

/-- info: 'LeanCH.Fisher.endpoint_inverse_entry_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.endpoint_inverse_entry_bound

/-- info: 'LeanCH.Fisher.hadamard_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.hadamard_support

/-- info: 'LeanCH.Fisher.fractional_of_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.fractional_of_support

/-- info: 'LeanCH.Fisher.entry_le_one_of_hereditary_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.entry_le_one_of_hereditary_mixed

/-- info: 'LeanCH.Fisher.endpoint_skew_margins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.endpoint_skew_margins

/-- info: 'LeanCH.Fisher.endpoint_centered_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.endpoint_centered_inverse

/-- info: 'LeanCH.Fisher.fractional_counterexample_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.fractional_counterexample_support
