import checkpoints.direct_capstone.DirectCH.RowThree

/-! # Isolating a single negative row product at every sufficiently small shift -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowProduct
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ} {r : ℝ}

def slack (D : V → V → Prop) [DecidableRel D] (r t : ℝ) (x : V → ℝ) (j : V) : ℝ :=
  r * (∑ k, x k) - (game D t *ᵥ x) j

def term (D : V → V → Prop) [DecidableRel D] (r : ℝ) (x : V → ℝ) (j : V) : ℝ :=
  slack D r 1 x j * slack D r 0 x j

structure Isolated (D : V → V → Prop) [DecidableRel D] (r : ℝ) (i : V) (x : V → ℝ) : Prop where
  pos : ∀ j, 0 < x j
  cone : ∀ j, 0 ≤ slack D r 1 x j
  gap : ∀ j, slack D r 1 x j = 0 ∨ r * (∑ k, x k) ≤ slack D r 1 x j
  neg : term D r x i < 0
  off : ∀ j, j ≠ i → term D r x j = 0

/-- Any compulsory row can be selected. The shift range depends
only on the graph and the chosen set of compulsory rows. -/
theorem isolate (C : Core D S) (i : V) (hi : i ∈ S) (hr : 0 < r)
    (small : r * (∑ j, ((pick D S)⁻¹ *ᵥ (1 : V → ℝ)) j) < 1) :
    ∃ z, Isolated D r i z := by
  let e (k : V) : ℝ := if k = i then 1 else 0
  let u := (pick D S)⁻¹ *ᵥ e
  let w := (pick D S)⁻¹ *ᵥ (1 : V → ℝ)
  have eu : pick D S *ᵥ u = e := C.solve _
  have ew : pick D S *ᵥ w = 1 := C.solve _
  have nn (k) : 0 ≤ e k := by unfold e; split <;> norm_num
  have nu := C.nonneg u (by rw [eu]; exact nn)
  have hu : 0 < ∑ j, u j := by
    apply sum_pos' (fun j _ => nu j)
    by_contra! bad
    have zero : u = 0 := funext fun k => (bad k (mem_univ k)).antisymm (nu k)
    have h := congrFun eu i
    simp [zero, e] at h
  let a := r * (∑ k, u k) / (1 - r * (∑ k, w k))
  have ha : 0 < a := div_pos (mul_pos hr hu) (sub_pos.mpr small)
  let z := u + a • w
  have row : pick D S *ᵥ z = e + a • (1 : V → ℝ) := by
    unfold z
    rw [ Matrix.mulVec_add, Matrix.mulVec_smul, eu, ew]
  have hot (k) : 0 < (pick D S *ᵥ z) k := by
    simpa [row] using add_pos_of_nonneg_of_pos (nn k) ha
  have nz := C.nonneg z (fun k => (hot k).le)
  have exists_pos : ∃ k, 0 < z k := by
    by_contra! bad
    have zero : z = 0 := funext fun k => (bad k).antisymm (nz k)
    have h := hot i
    simp [zero] at h
  have total : r * (∑ k, z k) = a := by
    have h : a * (1 - r * (∑ k, w k)) = r * (∑ k, u k) :=
      div_mul_cancel₀ _ (sub_pos.mpr small).ne'
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    linarith only [h]
  have shift (k) (hk : k ∈ S) : slack D r 0 z k = -e k := by
    have b := congrFun row k
    simp only [pick_load, ite_eq_left hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.one_apply, mul_one] at b
    rw [slack, total, b]
    ring
  have low (k) (hk : k ∈ S) : a ≤ slack D r 1 z k := by
    rw [slack, total]
    linarith only [C.lock hk (fun l => (hot l).le)]
  have tie (k) (hk : k ∉ S) : slack D r 1 z k = 0 := by
    have ne : k ≠ i := fun h => hk (h.symm ▸ hi)
    have b := congrFun row k
    simp [pick_load, hk, e, ne] at b
    rw [slack, total, b, sub_self]
  refine ⟨z, C.support nz exists_pos hot, fun j => ?_, fun j => ?_, ?_, fun j ne => ?_⟩
  · by_cases hj : j ∈ S
    · exact ha.le.trans (low j hj)
    exact (tie j hj).ge
  · by_cases hj : j ∈ S
    · exact .inr (total.trans_le (low j hj))
    exact .inl (tie j hj)
  · rw [term, shift i hi]
    exact mul_neg_of_pos_of_neg (ha.trans_le (low i hi)) (by simp [e])
  by_cases hj : j ∈ S
  · simp [term, shift j hj, e, ne]
  simp [term, tie j hj]

end
end LeanCH.DirectCapstone.RowProduct
