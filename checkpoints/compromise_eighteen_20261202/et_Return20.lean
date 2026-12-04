import checkpoints.compromise_eighteen_20261202.et_Ceiling
import checkpoints.compromise_generic_20261201.cg_ReturnCertificates
import checkpoints.compromise_eighteen_20261202.compact.h20r1.checks
import checkpoints.compromise_eighteen_20261202.compact.h20r2.checks
import checkpoints.compromise_eighteen_20261202.compact.h20r3.checks
import checkpoints.compromise_eighteen_20261202.compact.h20r4.checks
import checkpoints.compromise_eighteen_20261202.compact.h20r5.checks
import checkpoints.compromise_eighteen_20261202.affine.h20r6.n54_d18_h20_r6_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r7.n54_d18_h20_r7_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r8.n54_d18_h20_r8_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r9.n54_d18_h20_r9_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r10.n54_d18_h20_r10_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r11.n54_d18_h20_r11_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r12.n54_d18_h20_r12_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r13.n54_d18_h20_r13_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r14.n54_d18_h20_r14_checks
import checkpoints.compromise_eighteen_20261202.affine.h20r15.n54_d18_h20_r15_checks

namespace LeanCH.BR.CompromiseEighteenOrder
open CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem positive_return20 (t : ℕ) (low : 0 < t) (high : t ≤ 15) :
    MaxRoot.ReturnCertificate ⟨18,20,15,t,true⟩ := by
  interval_cases t
  · exact Or.inr ⟨Compact.n54_d18_h20_r1.weights,Compact.n54_d18_h20_r1.factors,Compact.n54_d18_h20_r1.checked⟩
  · exact Or.inr ⟨Compact.n54_d18_h20_r2.weights,Compact.n54_d18_h20_r2.factors,Compact.n54_d18_h20_r2.checked⟩
  · exact Or.inr ⟨Compact.n54_d18_h20_r3.weights,Compact.n54_d18_h20_r3.factors,Compact.n54_d18_h20_r3.checked⟩
  · exact Or.inl (Or.inr ⟨Compact.n54_d18_h20_r4.weights,Compact.n54_d18_h20_r4.factors,Compact.n54_d18_h20_r4.checked⟩)
  · exact Or.inl (Or.inr ⟨Compact.n54_d18_h20_r5.weights,Compact.n54_d18_h20_r5.factors,Compact.n54_d18_h20_r5.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r6.weights,Cases.n54_d18_h20_r6.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r7.weights,Cases.n54_d18_h20_r7.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r8.weights,Cases.n54_d18_h20_r8.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r9.weights,Cases.n54_d18_h20_r9.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r10.weights,Cases.n54_d18_h20_r10.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r11.weights,Cases.n54_d18_h20_r11.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r12.weights,Cases.n54_d18_h20_r12.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r13.weights,Cases.n54_d18_h20_r13.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r14.weights,Cases.n54_d18_h20_r14.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h20_r15.weights,Cases.n54_d18_h20_r15.checked⟩)

/-- No neutral vertex shares an outgoing neighbor with an indegree-20 root. -/
theorem zero_returns20 (g : RowReplacement.Regular A 18) (order : Fintype.card V = 54)
    (y : V) (full : (inN A y).card = 20) : MaxRoot.mark A y true = ∅ := by
  have cap := MaxRoot.maximum_return_bound (z := 15) (r := 0) g (small18 g)
    (by omega) (ceiling20 g order) (by omega) positive_return20 y full
  exact Finset.card_eq_zero.mp (by omega)

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.zero_returns20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.zero_returns20
