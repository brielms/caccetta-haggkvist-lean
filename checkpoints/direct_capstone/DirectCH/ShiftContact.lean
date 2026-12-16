import checkpoints.direct_capstone.DirectCH.PaymentContact

/-! # Excluding the entire weakly balanced shifted case -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SharedPayment
open Finset
open scoped Classical
noncomputable section

open Q3ArcHeadClosure SeymourCuts TiedNeighborhoods UnitLoads.Pressure

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ}

/-- Even a price that vanishes at some vertices suffices. The proper
subset hypothesis is used only on unpriced children of a priced row. -/
theorem no_weak (C : ShiftCore D w) (nn : ∀ i, 0 ≤ z i)
    (nz : ∃ i, 0 < z i) (weak : ∀ i,
      (∑ j ∈ gapN D i, z j) ≤ ∑ j ∈ outN D i, z j) : False := by
  have child : Contact.Below D w (active z) univ := by
    intro i hi T ne sub
    have proper : T ⊂ univ := ssubset_iff_of_subset (subset_univ _)|>.mpr
      ⟨i,mem_univ _,fun h => (mem_sdiff.mp (sub h)).2 hi⟩
    obtain ⟨x,hx,le⟩ := C.hsub T ne proper w (fun v _ => C.hw_pos v)
    exact ⟨x,hx,by
      rw [show children D T x = outN D x ∩ T by ext; simp [mem_outN,and_comm]]
      exact le⟩
  have base : Base D z := weak
  obtain ⟨i,_,bound⟩ := Contact.small_row_nonnegative C.hf nn nz base
    (fun j => (C.hw_pos j).le) child
  unfold outgoing at bound
  linarith only [bound,C.heq i]

/-- The full premise used in the support-size argument is impossible.
No restriction on the support of the auxiliary probability is needed. -/
theorem no_tied_regime [Nonempty V] (C : ShiftCore D w)
    (weak : ∀ i, (∑ j ∈ gapN D i, w j) ≤ ∑ j ∈ outN D i, w j) : False :=
  no_weak C (fun i => (C.hw_pos i).le) ⟨Classical.arbitrary V,C.hw_pos _⟩ weak

theorem deficit_gt_one [Nonempty V] (C : ShiftCore D w) :
    ∃ i, (∑ j ∈ inN D i, w j) + 1 < ∑ j ∈ outN D i, w j := by
  by_contra! no
  apply no_tied_regime C
  intro i
  have hf2 : IsQFree D 2 := fun m lo hi => C.hf m lo (by omega)
  linarith only [four_way_sum hf2 w i,C.heq i,no i]

/-- On a completed shifted obstruction, the second-neighbor test
must be strict for every nonzero price, with arbitrary support. -/
theorem strict_row (C : ShiftCore D w) (nn : ∀ i, 0 ≤ z i)
    (nz : ∃ i, 0 < z i) : ∃ i, 0 < ∑ j, diff D i j * z j := by
  by_contra! fail
  apply no_weak C nn nz
  intro i
  have eq : (univ.filter (second D i)) = gapN D i := by
    rw [gapN_eq_secondOutN C.hB i]
    ext j
    simp only [mem_filter,mem_univ,true_and,ResidualFlow.mem_secondOutN]
    rfl
  have h := fail i
  simp only [diff,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    ← sum_filter,eq] at h
  exact sub_nonpos.mp h

/-- Strictness can be made simultaneous across all targets by a
single probability on sources. -/
theorem strict_columns [Nonempty V] (C : ShiftCore D w) :
    ∃ p, Law p ∧ ∀ j, 0 < col (diff D) p j := by
  let M (j i : V) := -(diff D i j)
  have no : ¬ ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → ∃ j, col (diff D) p j ≤ 0 := by
    intro test
    have game (p : V → ℝ) (nn : ∀ i, 0 ≤ p i) : ∃ j, 0 ≤ ∑ i, M j i * p i := by
      obtain ⟨j,le⟩ := test p nn
      refine ⟨j,?_⟩
      simpa only [M,neg_mul,mul_neg,sum_neg_distrib,neg_nonneg,col,mul_comm] using le
    obtain ⟨z,nn,one,low⟩ := (Endpoint.minimax M).mp game
    obtain ⟨j,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
    obtain ⟨i,hi⟩ := strict_row C nn ⟨j,(nn j).lt_of_ne ne.symm⟩
    apply hi.not_ge
    simpa only [M,mul_neg,sum_neg_distrib,neg_nonneg,mul_comm] using low i
  push Not at no
  obtain ⟨p,nn,cols⟩ := no
  have pos : 0 < ∑ i, p i := by
    by_contra! weak
    have zero := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => nn i)).mp
      (le_antisymm weak (sum_nonneg fun i _ => nn i))
    have empty (i) := zero i (mem_univ i)
    have bad := cols (Classical.arbitrary V)
    simp [col,empty] at bad
  refine ⟨fun i => (∑ j, p j)⁻¹ * p i,⟨fun i => mul_nonneg (inv_nonneg.mpr pos.le) (nn i),
    by rw [← mul_sum,inv_mul_cancel₀ pos.ne']⟩,?_⟩
  intro j
  simpa only [col,mul_assoc,← mul_sum] using mul_pos (inv_pos.mpr pos) (cols j)

end
end LeanCH.DirectCapstone.SharedPayment
