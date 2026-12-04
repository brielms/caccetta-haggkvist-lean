import checkpoints.compromise_fifteen_20261202.ff_TopReduction
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r1_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r2_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r3_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r4_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r5_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r6_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r7_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r8_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r9_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r10_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r11_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r12_checks
import checkpoints.compromise_fifteen_20261202.split.n45_d15_h16_r13_checks
import checkpoints.compromise_fifteen_20261202.star.n45_d15_h16_r0_checks
import checkpoints.compromise_fifteen_20261202.star.n45_d15_h16_r0_states0
import checkpoints.compromise_fifteen_20261202.star.n45_d15_h16_r0_states2
import checkpoints.compromise_fifteen_20261202.star.n45_d15_h16_r0_states3

namespace LeanCH.BR.CompromiseFifteenOrder
open CH.CompromiseGeneric

private theorem positive_returns (r : ℕ) (pos : 0<r) (max : r≤13) : MaxRoot.Certificate ⟨15,16,13,r,true⟩ := by
  rcases (show r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨Cases.n45_d15_h16_r1.weights,Cases.n45_d15_h16_r1.factors,Cases.n45_d15_h16_r1.checked⟩
  · exact Or.inr ⟨Cases.n45_d15_h16_r2.weights,Cases.n45_d15_h16_r2.factors,Cases.n45_d15_h16_r2.checked⟩
  · exact Or.inr ⟨Cases.n45_d15_h16_r3.weights,Cases.n45_d15_h16_r3.factors,Cases.n45_d15_h16_r3.checked⟩
  · exact Or.inr ⟨Cases.n45_d15_h16_r4.weights,Cases.n45_d15_h16_r4.factors,Cases.n45_d15_h16_r4.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r5.weights,Cases.n45_d15_h16_r5.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r6.weights,Cases.n45_d15_h16_r6.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r7.weights,Cases.n45_d15_h16_r7.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r8.weights,Cases.n45_d15_h16_r8.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r9.weights,Cases.n45_d15_h16_r9.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r10.weights,Cases.n45_d15_h16_r10.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r11.weights,Cases.n45_d15_h16_r11.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r12.weights,Cases.n45_d15_h16_r12.checked⟩
  · exact Or.inl ⟨Cases.n45_d15_h16_r13.weights,Cases.n45_d15_h16_r13.checked⟩

open Cases.n45_d15_h16_r0 in
theorem degree_fifteen_triangle {n : ℕ} (D : CH.Digraph) (pos : 0<n) (high : n≤45)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 15) : CH.HasDirectedCycleAtMost D n 3 := by
  apply of_return_certificates positive_returns weights factors starWeights lengths support _ checked D pos high loops degree
  intro a ha
  rcases ha with rfl | rfl | rfl
  · exact states0
  · exact states2
  · exact states3

end LeanCH.BR.CompromiseFifteenOrder

/-- info: 'LeanCH.BR.CompromiseFifteenOrder.degree_fifteen_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseFifteenOrder.degree_fifteen_triangle
