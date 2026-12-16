import checkpoints.direct_capstone.DirectCH.PaymentFirst
import checkpoints.direct_capstone.DirectCH.ContactZeros
import checkpoints.direct_capstone.DirectCH.ContactSaddle

/-! # A positive weak law cancels every signed two-step price -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SharedPayment
open Finset
open scoped Classical
noncomputable section

open SeymourCuts UnitLoads.Pressure
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {p w z : V → ℝ}

omit [DecidableEq V] in
lemma drift_column (D : V → V → Prop) [DecidableRel D] (p : V → ℝ) (j : V) :
    col (drift D) p j = outgoing D p j - incoming D p j := by
  simp only [col,drift,outgoing,incoming,outN,inN,sum_filter,
    mul_sub,mul_ite,mul_zero,mul_one,sum_sub_distrib]

/-- Incoming expansion controls the actual second neighbors, even on
an unsaturated graph. Equality of missing and incoming mass forces
that bound to be sharp in every column. -/
lemma diff_vanishes (hf : IsQFree D 3) (nn : ∀ j, 0 ≤ p j)
    (exp : Expanding D p)
    (tie : ∀ j, (∑ i ∈ holes D j, p i) = incoming D p j) (j : V) :
    col (diff D) p j = 0 := by
  let S := univ.filter fun i => second D i j
  have lower : freshParents D (inN D j) ⊆ S := by
    intro i hi
    obtain ⟨no,k,kj,ik⟩ := mem_freshParents.mp hi
    have kj' := mem_inN.mp kj
    refine mem_filter.mpr ⟨mem_univ _,?_,mt mem_inN.mpr no,k,ik,kj'⟩
    rintro rfl
    exact ResidualFlow.isQFree_asymm (by decide : 2 ≤ 3) hf ik kj'
  have upper : S ⊆ holes D j := by
    intro i hi
    obtain ⟨ne,miss,k,ik,kj⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,Ne.symm ne,ResidualFlow.isQFree_no_tri hf ik kj,miss⟩
  have eq : (∑ i ∈ S, p i) = incoming D p j := by
    exact le_antisymm ((sum_le_sum_of_subset_of_nonneg upper (fun i _ _ => nn i)).trans_eq
      (tie j)) ((exp j _ (Subset.refl _)).trans
        (sum_le_sum_of_subset_of_nonneg lower fun i _ _ => nn i))
  simp only [col,diff,mul_sub,mul_ite,mul_zero,mul_one,sum_sub_distrib,← sum_filter]
  exact sub_eq_zero.mpr eq

/-- One distribution works for every vertex weight and every real
target price. Its drift is strictly positive off its support. -/
theorem of_base [Nonempty V] (hf : IsQFree D 3)
    (pos : ∀ i, 0 < z i) (base : Base D z) :
    ∃ p, Law p ∧ (∀ j, col (diff D) p j = 0) ∧
      (∀ j, 0 ≤ col (drift D) p j) ∧
      (∀ j, col (drift D) p j = 0 ↔ 0 < p j) := by
  obtain ⟨a,p,C⟩ := Contact.coupled_reverse hf pos base
  have tie (j) : (∑ i ∈ holes D j, p i) = incoming D p j := by
    have h := C.right j
    rw [show holes (revAdj D) j = holes D j by ext; simp [holes,revAdj,and_comm]] at h
    exact h.symm
  have exp : Expanding D p := C.expand
  have each (j) : 0 ≤ col (drift D) p j ∧ (col (drift D) p j = 0 ↔ 0 < p j) := by
    have cap : p j + 3 * incoming D p j ≤ 1 ∧
        (p j + 3 * incoming D p j = 1 ↔ 0 < p j) := Contact.coupled_cap C j
    have tot := SeymourCuts.mass hf p j
    rw [tie j,C.unit] at tot
    change incoming D p j + outgoing D p j + incoming D p j + p j = 1 at tot
    rw [drift_column,← cap.2]
    refine ⟨by linarith only [tot,cap.1],?_⟩
    constructor <;> intro h <;> linarith only [tot,h]
  exact ⟨p,⟨C.nn,C.unit⟩,diff_vanishes hf C.nn exp tie,
    fun j => (each j).1,fun j => (each j).2⟩

theorem all_signed [Nonempty V] (hf : IsQFree D 3)
    (pos : ∀ i, 0 < z i) (base : Base D z) :
    ∃ p, Law p ∧ ∀ w : V → ℝ, (∀ i, 0 ≤ w i) →
      0 ≤ margin D p w ∧ ∀ x, (∑ i, p i * score D w x i) = margin D p w := by
  obtain ⟨p,hp,zero,nn,_⟩ := of_base hf pos base
  refine ⟨p,hp,fun w nw => ?_⟩
  constructor
  · simp only [margin,zero,min_self,add_zero]
    exact sum_nonneg fun i _ => mul_nonneg (nn i) (nw i)
  intro x
  rw [interchange]
  simp [margin,zero]

theorem Failure.no_positive_base [Nonempty V] {t : ℝ} (bad : Failure D w t)
    (pos : ∀ i, 0 < z i) (base : Base D z) : False := by
  obtain ⟨p,hp,all⟩ := all_signed bad.free pos base
  exact bad.unpaid ⟨p,hp,(all w (fun i => (bad.window.pos i).le)).1⟩

end
end LeanCH.DirectCapstone.SharedPayment
