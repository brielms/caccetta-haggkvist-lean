import checkpoints.compromise_twelve_20261202.tw_Order35
import checkpoints.compromise_generic_20261201.cg_TwoGroupReplay
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h14_rpooled_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r0_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r1_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r2_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r3_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r4_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r5_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r6_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r7_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r8_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r9_checks
import checkpoints.compromise_twelve_20261202.cases.n36_d12_h13_r10_checks

namespace LeanCH.BR.CompromiseTwelveOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven

/-- At the top order, an unpaid root forces the maximum indegree above twelve.
A maximum-indegree root then has either nine or ten neutral labels. -/
theorem no_order36 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop) [DecidableRel A] (n : Fintype.card V = 36)
    (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (reg : ∀ u, (outN A u).card = 12) (small : SmallUpTo A 12)
    (cap : ∀ u, (second A u).card + (inN A u).card ≤ 2*12-1)
    (good : ∃ u, 12 ≤ (second A u).card) : False := by
  obtain ⟨y,largest,_,upper⟩ := MaxRoot.exists_max_root lo di tri 12 (by decide) reg small
  obtain ⟨v,rich,_⟩ := CH.CompromiseEleven.exists_underpaid 12 (by decide) di reg cap good
  have above := largest v
  obtain ⟨nA,nB⟩ := MaxRoot.partition_sizes lo di y
  rw [reg] at nA
  rw [n] at nB upper
  have big : 5 ≤ Fintype.card V := by omega
  rcases (show (inN A y).card = 14 ∨ (inN A y).card = 13 by omega) with h | h
  · have z : (MaxRoot.neutral A y).card = 9 := by omega
    apply MaxRoot.excludes_root lo di tri 12 reg small y largest big false Cases.n36_d12_h14_rpooled.weights
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg,h,z,Cases.n36_d12_h14_rpooled.shape] using
      Cases.n36_d12_h14_rpooled.checked
  have z : (MaxRoot.neutral A y).card = 10 := by omega
  have upperR : (MaxRoot.mark A y true).card ≤ 10 := by
    rw [← z]
    exact card_le_card (filter_subset _ _)
  by_cases zero : (MaxRoot.mark A y true).card = 0
  · apply TwoGroup.excludes_no_return lo di tri 12 reg small y largest big (by omega)
      (card_eq_zero.mp zero) Cases.n36_d12_h13_r0.weights
    simpa only [MaxRoot.rootShape,reg,h,z,zero,Cases.n36_d12_h13_r0.shape] using Cases.n36_d12_h13_r0.checked
  rcases (show (MaxRoot.mark A y true).card = 1 ∨ (MaxRoot.mark A y true).card = 2 ∨ (MaxRoot.mark A y true).card = 3 ∨ (MaxRoot.mark A y true).card = 4 ∨ (MaxRoot.mark A y true).card = 5 ∨ (MaxRoot.mark A y true).card = 6 ∨ (MaxRoot.mark A y true).card = 7 ∨ (MaxRoot.mark A y true).card = 8 ∨ (MaxRoot.mark A y true).card = 9 ∨ (MaxRoot.mark A y true).card = 10 by omega) with r | r | r | r | r | r | r | r | r | r
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r1.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r1.shape] using Cases.n36_d12_h13_r1.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r2.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r2.shape] using Cases.n36_d12_h13_r2.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r3.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r3.shape] using Cases.n36_d12_h13_r3.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r4.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r4.shape] using Cases.n36_d12_h13_r4.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r5.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r5.shape] using Cases.n36_d12_h13_r5.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r6.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r6.shape] using Cases.n36_d12_h13_r6.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r7.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r7.shape] using Cases.n36_d12_h13_r7.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r8.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r8.shape] using Cases.n36_d12_h13_r8.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r9.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r9.shape] using Cases.n36_d12_h13_r9.checked
  · apply MaxRoot.excludes_root lo di tri 12 reg small y largest big true Cases.n36_d12_h13_r10.weights
    simpa only [MaxRoot.rootShape,reg,h,z,r,Cases.n36_d12_h13_r10.shape] using Cases.n36_d12_h13_r10.checked

/-- The complete triangle row at degree twelve; source extension also covers smaller positive orders. -/
theorem degree_twelve_triangle {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 36)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 12) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos high _ D loops degree
  exact triangle_of_regular_exclusion (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun A _ n lo di tri reg small cap good => no_order36 A n lo di tri reg small cap good)

end LeanCH.BR.CompromiseTwelveOrder

/-- info: 'LeanCH.BR.CompromiseTwelveOrder.degree_twelve_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseTwelveOrder.degree_twelve_triangle
