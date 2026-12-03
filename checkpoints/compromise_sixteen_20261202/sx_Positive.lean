import checkpoints.compromise_sixteen_20261202.sx_TopReduction
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r1_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r2_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r3_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r4_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r5_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r6_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r7_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r8_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r9_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r10_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r11_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r12_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r13_checks
import checkpoints.compromise_sixteen_20261202.split.n48_d16_h17_r14_checks

namespace LeanCH.BR.CompromiseSixteenOrder
open CH.CompromiseGeneric

theorem positive_returns (r : ℕ) (pos : 0<r) (max : r≤14) : MaxRoot.Certificate ⟨16,17,14,r,true⟩ := by
  rcases (show r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨Cases.n48_d16_h17_r1.weights,Cases.n48_d16_h17_r1.factors,Cases.n48_d16_h17_r1.checked⟩
  · exact Or.inr ⟨Cases.n48_d16_h17_r2.weights,Cases.n48_d16_h17_r2.factors,Cases.n48_d16_h17_r2.checked⟩
  · exact Or.inr ⟨Cases.n48_d16_h17_r3.weights,Cases.n48_d16_h17_r3.factors,Cases.n48_d16_h17_r3.checked⟩
  · exact Or.inr ⟨Cases.n48_d16_h17_r4.weights,Cases.n48_d16_h17_r4.factors,Cases.n48_d16_h17_r4.checked⟩
  · exact Or.inr ⟨Cases.n48_d16_h17_r5.weights,Cases.n48_d16_h17_r5.factors,Cases.n48_d16_h17_r5.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r6.weights,Cases.n48_d16_h17_r6.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r7.weights,Cases.n48_d16_h17_r7.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r8.weights,Cases.n48_d16_h17_r8.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r9.weights,Cases.n48_d16_h17_r9.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r10.weights,Cases.n48_d16_h17_r10.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r11.weights,Cases.n48_d16_h17_r11.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r12.weights,Cases.n48_d16_h17_r12.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r13.weights,Cases.n48_d16_h17_r13.checked⟩
  · exact Or.inl ⟨Cases.n48_d16_h17_r14.weights,Cases.n48_d16_h17_r14.checked⟩

end LeanCH.BR.CompromiseSixteenOrder

/-- info: 'LeanCH.BR.CompromiseSixteenOrder.positive_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSixteenOrder.positive_returns
