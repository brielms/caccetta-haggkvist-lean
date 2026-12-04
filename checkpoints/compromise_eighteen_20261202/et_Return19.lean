import checkpoints.compromise_eighteen_20261202.et_Ceiling
import checkpoints.compromise_generic_20261201.cg_ReturnCertificates
import checkpoints.compromise_eighteen_20261202.compact.r3.checks
import checkpoints.compromise_eighteen_20261202.compact.r4.checks
import checkpoints.compromise_eighteen_20261202.compact.r5.checks
import checkpoints.compromise_eighteen_20261202.compact.r6.checks
import checkpoints.compromise_eighteen_20261202.compact.r7.checks
import checkpoints.compromise_eighteen_20261202.compact.r8.checks
import checkpoints.compromise_eighteen_20261202.affine.r9.n54_d18_h19_r9_checks
import checkpoints.compromise_eighteen_20261202.affine.r10.n54_d18_h19_r10_checks
import checkpoints.compromise_eighteen_20261202.affine.r11.n54_d18_h19_r11_checks
import checkpoints.compromise_eighteen_20261202.affine.r12.n54_d18_h19_r12_checks
import checkpoints.compromise_eighteen_20261202.affine.r13.n54_d18_h19_r13_checks
import checkpoints.compromise_eighteen_20261202.affine.r14.n54_d18_h19_r14_checks
import checkpoints.compromise_eighteen_20261202.affine.r15.n54_d18_h19_r15_checks
import checkpoints.compromise_eighteen_20261202.affine.r16.n54_d18_h19_r16_checks

namespace LeanCH.BR.CompromiseEighteenOrder
open CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem upper_return19 (t : ℕ) (low : 2<t) (high : t≤16) :
    MaxRoot.ReturnCertificate ⟨18,19,16,t,true⟩ := by
  interval_cases t
  · exact Or.inl (Or.inr ⟨Compact.n54_d18_h19_r3.weights,Compact.n54_d18_h19_r3.factors,Compact.n54_d18_h19_r3.checked⟩)
  · exact Or.inl (Or.inr ⟨Compact.n54_d18_h19_r4.weights,Compact.n54_d18_h19_r4.factors,Compact.n54_d18_h19_r4.checked⟩)
  · exact Or.inl (Or.inr ⟨Compact.n54_d18_h19_r5.weights,Compact.n54_d18_h19_r5.factors,Compact.n54_d18_h19_r5.checked⟩)
  · exact Or.inl (Or.inr ⟨Compact.n54_d18_h19_r6.weights,Compact.n54_d18_h19_r6.factors,Compact.n54_d18_h19_r6.checked⟩)
  · exact Or.inl (Or.inr ⟨Compact.n54_d18_h19_r7.weights,Compact.n54_d18_h19_r7.factors,Compact.n54_d18_h19_r7.checked⟩)
  · exact Or.inl (Or.inr ⟨Compact.n54_d18_h19_r8.weights,Compact.n54_d18_h19_r8.factors,Compact.n54_d18_h19_r8.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h19_r9.weights,Cases.n54_d18_h19_r9.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h19_r10.weights,Cases.n54_d18_h19_r10.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h19_r11.weights,Cases.n54_d18_h19_r11.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h19_r12.weights,Cases.n54_d18_h19_r12.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h19_r13.weights,Cases.n54_d18_h19_r13.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h19_r14.weights,Cases.n54_d18_h19_r14.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h19_r15.weights,Cases.n54_d18_h19_r15.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n54_d18_h19_r16.weights,Cases.n54_d18_h19_r16.checked⟩)

/-- If the maximum indegree is 19, each maximum has at most two neutral
vertices with an outgoing neighbour in common with it. -/
theorem at_most_two_returns19 (g : RowReplacement.Regular A 18) (order : Fintype.card V=54)
    (bound : ∀ v, (inN A v).card≤19) (y : V) (hy : (inN A y).card=19) :
    (MaxRoot.mark A y true).card≤2 :=
  MaxRoot.maximum_return_bound (z:=16) g (small18 g) (by omega) bound (by omega)
    upper_return19 y hy

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.at_most_two_returns19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.at_most_two_returns19
