import checkpoints.fisher_ssnc.EndpointDistributions
import checkpoints.fisher_ssnc.EndpointLocalCuts

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual Finset Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem deletion_from_children {A : V → V → Prop} (other : ∀ i : V, ∃ j, j ≠ i)
    (child : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ p : S → ℝ, p ∈ simplex ∧
      ∀ z : S, p z + 3*weight p (fun i : S => A i z) ≤ 1) :
    DeletionFeasible (fun i j => qCostMatrix 3 A i j-1) := by
  intro j
  let S := univ.erase j
  obtain ⟨k,hk⟩ := other j
  have mem {i} : i ∈ S ↔ i ≠ j := by simp [S]
  have small : S ≠ univ := fun h => (mem.mp (h ▸ mem_univ j)) rfl
  obtain ⟨p,hp,cols⟩ := child S ⟨k,mem.mpr hk⟩ small
  let z i := if h : i ∈ S then p ⟨i,h⟩ else 0
  have sums (f : V → ℝ) : (∑ i,z i*f i) = ∑ i : S,p i*f i := by
    calc
      _ = ∑ i ∈ S,z i*f i := (sum_subset (subset_univ S) (fun i _ hi => by simp [z,hi])).symm
      _ = ∑ i : S,z i*f i := (Finset.sum_coe_sort S _).symm
      _ = _ := by simp [z]
  have total : ∑ i,z i=1 := by simpa only [mul_one,hp.2] using sums (fun _ => 1)
  refine ⟨z,⟨fun i => by by_cases h : i ∈ S <;> simp [z,h,hp.1],total⟩,by simp [z,S],?_⟩
  intro i hj
  have center : row (fun u v => qCostMatrix 3 A u v-1) z i =
      row (qCostMatrix 3 A) z i-1 := by simp [row,sub_mul,sum_sub_distrib,total]
  have load : row (qCostMatrix 3 A) z i = z i+3*weight z (fun v => A v i) := by
    change (qCostMatrix 3 A).mulVec z i = _
    simpa only [qLoad,Nat.cast_ofNat] using qCostMatrix_apply 3 A z i
  have wz : weight z (fun v => A v i) = weight p (fun k : S => A k i) := sums _
  rw [center,load,wz]
  have h := cols ⟨i,mem.mpr hj⟩
  simpa [z,mem.mpr hj] using h

omit [DecidableEq V] in
private theorem mix_spikes {M : Matrix V V ℝ} {W : V → V → ℝ} {h a : V → ℝ}
    (spikes : ∀ i, W i ∈ simplex ∧ ∀ k, col M (W i) k = 1 + h i * bit (i = k))
    (ha : a ∈ simplex) :
    let w j := ∑ i,a i*W i j
    w ∈ simplex ∧ ∀ k,col M w k = 1+a k*h k := by
  let w j := ∑ i,a i*W i j
  have wp : w ∈ simplex := by
    refine ⟨fun j => sum_nonneg (fun i _ => mul_nonneg (ha.1 i) ((spikes i).1.1 j)),?_⟩
    change (∑ j,∑ i,a i*W i j)=1
    rw [sum_comm]
    simp only [← mul_sum,(spikes _).1.2,mul_one,ha.2]
  refine ⟨wp,fun k => ?_⟩
  have eq : col M w k = ∑ i,a i*col M (W i) k := by
    simp only [col,w,sum_mul,mul_assoc,mul_sum]
    rw [sum_comm]
  rw [eq]
  simp only [(spikes _).2, mul_add, mul_one, sum_add_distrib,ha.2,← mul_assoc]
  simp [bit,mul_ite]

/-- A single set of proper-child certificates yields simultaneous cut and
quadratic inequalities for every convex mixture of the corrected inverse rows. -/
theorem endpoint_mixture_cuts [Nonempty V] {A : V → V → Prop}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {x y : V → ℝ} (hx : ∀ i, row (qCostMatrix 3 A) x i = 1)
    (hy : ∀ i, col (qCostMatrix 3 A) y i = 1) (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (sums : ∑ j, x j = ∑ j, y j) (low : ∑ j, x j < 1)
    (child : ∀ S : Finset V, S.Nonempty → S ≠ univ → ∃ p : S → ℝ, p ∈ simplex ∧
      ∀ z : S, p z + 3*weight p (fun i : S => A i z) ≤ 1) {a : V → ℝ} (ha : a ∈ simplex) :
    let E := endpointKernel (qCostMatrix 3 A) x y
    let w j := ∑ i,a i*(E i j/x i)
    let r i := a i*((1-∑ j,x j)/x i)
    w ∈ simplex ∧ (∀ i,2+w i-r i ≤ 9*weight w (fun j => Missing A j i)) ∧
      4*(∑ i,w i^2)+5*(∑ i,w i*r i) ≤ 1 := by
  have out i : ∃ j,A i j := by
    by_contra! no
    have eq := hy i
    rw [qCostMatrix_col] at eq
    simp [weight,bit,no] at eq
    have le := single_le_sum (f := y) (fun k _ => (yp k).le) (mem_univ i)
    linarith only [eq,le,sums,low]
  have other i : ∃ j,j ≠ i := (out i).elim (fun j h => ⟨j,fun e => ori i j h (e ▸ h)⟩)
  have unit := isUnit_iff_ne_zero.mpr (qCostMatrix_det_ne_zero 3 (by decide) A)
  have d := (endpoint_kernel_distributions unit hx hy xp yp sums low (deletion_from_children other child)).1
  let E := endpointKernel (qCostMatrix 3 A) x y
  let w j := ∑ i,a i*(E i j/x i)
  let r i := a i*((1-∑ j,x j)/x i)
  obtain ⟨wp,loads⟩ := mix_spikes d ha
  change w ∈ simplex at wp
  have eq i : w i+3*weight w (A i)=1+r i := by
    simpa only [qCostMatrix_col,Nat.cast_ofNat] using loads i
  have hr i : 0 ≤ r i := mul_nonneg (ha.1 i) (div_nonneg (sub_nonneg.mpr low.le) (xp i).le)
  have proper := proper_rows_of_columns wp.1 child
  have m := endpoint_surplus_moment ori tri wp.1 hr eq proper out
  rw [wp.2] at m
  exact ⟨wp,fun i => endpoint_surplus_missing ori tri wp.1 hr eq proper i (out i),by linarith only [m]⟩

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.endpoint_mixture_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_mixture_cuts
