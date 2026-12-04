import checkpoints.compromise_seventeen_20261202.sv_TwoReturns
import checkpoints.compromise_seventeen_20261202.sv_Zero
import checkpoints.compromise_generic_20261201.cg_ExcessMaxima
import checkpoints.compromise_seventeen_20261202.compact.r3.checks
import checkpoints.compromise_seventeen_20261202.compact.r4.checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r5_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r6_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r7_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r8_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r9_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r10_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r11_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r12_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r13_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r14_checks
import checkpoints.compromise_seventeen_20261202.split.n51_d17_h18_r15_checks

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem positive_tables (t : ℕ) (more : 1<t) (width : t≤15) : MaxRoot.ReturnCertificate ⟨17,18,15,t,true⟩ := by
  rcases (show t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two_returns
  · exact Or.inl (Or.inr ⟨Compact.n51_d17_h18_r3.weights,Compact.n51_d17_h18_r3.factors,Compact.n51_d17_h18_r3.checked⟩)
  · exact Or.inl (Or.inr ⟨Compact.n51_d17_h18_r4.weights,Compact.n51_d17_h18_r4.factors,Compact.n51_d17_h18_r4.checked⟩)
  · exact Or.inl (Or.inr ⟨Cases.n51_d17_h18_r5.weights,Cases.n51_d17_h18_r5.factors,Cases.n51_d17_h18_r5.checked⟩)
  · exact Or.inl (Or.inr ⟨Cases.n51_d17_h18_r6.weights,Cases.n51_d17_h18_r6.factors,Cases.n51_d17_h18_r6.checked⟩)
  · exact Or.inl (Or.inr ⟨Cases.n51_d17_h18_r7.weights,Cases.n51_d17_h18_r7.factors,Cases.n51_d17_h18_r7.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n51_d17_h18_r8.weights,Cases.n51_d17_h18_r8.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n51_d17_h18_r9.weights,Cases.n51_d17_h18_r9.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n51_d17_h18_r10.weights,Cases.n51_d17_h18_r10.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n51_d17_h18_r11.weights,Cases.n51_d17_h18_r11.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n51_d17_h18_r12.weights,Cases.n51_d17_h18_r12.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n51_d17_h18_r13.weights,Cases.n51_d17_h18_r13.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n51_d17_h18_r14.weights,Cases.n51_d17_h18_r14.checked⟩)
  · exact Or.inl (Or.inl ⟨Cases.n51_d17_h18_r15.weights,Cases.n51_d17_h18_r15.checked⟩)

/-- The return bound holds in every orientation of the given regular degree
and order, including those obtained by row replacements. -/
theorem at_most_one (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) :
    ∀ u, (inN A u).card=18 → (MaxRoot.mark A u true).card≤1 :=
  MaxRoot.maximum_return_bound (z:=15) g (small17 g) (by omega) (ceiling18 g order) (by omega) positive_tables

/-- At order 51 there is a maximum with exactly one returning neutral. -/
theorem single_maximum [Nonempty V] (g : RowReplacement.Regular A 17) (order : Fintype.card V=51) :
    ∃ y x, (inN A y).card=18 ∧ MaxRoot.mark A y true={x} := by
  obtain ⟨y,full,live⟩ := positive_maximum g order
  have bound := at_most_one g order y full
  have positive := card_pos.mpr live
  obtain ⟨x,eq⟩ := card_eq_one.mp (show (MaxRoot.mark A y true).card=1 by omega)
  exact ⟨y,x,full,eq⟩

/-- Arbitrary excess outdegree is permitted in this graph-level consequence. -/
theorem minimum_degree_returns (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, 17≤(outN A u).card) (order : Fintype.card V=51) :
    ∀ u, (inN A u).card=18 → (MaxRoot.mark A u true).card≤1 := by
  intro u
  exact RowReplacement.transfer_returns di tri degree (by decide) (fun E _ g => at_most_one g order) u

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.single_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.single_maximum
