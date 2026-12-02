import checkpoints.triangle_arbitrary_20261202.ShellReturns
import checkpoints.compromise_eighteen_20261202.et_Return19

namespace LeanCH.BR.CompromiseEighteenOrder
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.RowReplacement
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem shell_size_le (g : Regular A 18) (order : Fintype.card V = 54) (y : V) :
    (second A y).card + (inN A y).card ≤ 35 := by
  have sub : second A y ⊆ MaxRoot.neutral A y := by
    intro z hz
    have hs := (mem_second A y z).mp hz
    exact (neutral_iff y z).mpr ⟨hs.1,column_not_root A g.triangle hz,hs.2.1⟩
  have sizes := MaxRoot.partition_sizes (fun v e => g.digon v v e e) g.digon y
  have reg := g.degree y
  have bound := card_le_card sub
  omega

/-- Every maximum of indegree 19 has a strict second neighbor sending at
least twelve edges outside the first two outgoing layers. -/
theorem twelve_exterior19 (g : Regular A 18) (order : Fintype.card V = 54)
    (cap : ∀ v, (inN A v).card ≤ 19) (y : V) (full : (inN A y).card = 19) :
    ∃ z ∈ second A y, Disjoint (outN A z) (outN A y) ∧
      12 ≤ (outN A z \ (outN A y ∪ second A y)).card := by
  have floor := second15 g order y
  have upper := shell_size_le g order y
  obtain ⟨z,hz,dis,far⟩ := ShellSegment.exterior_of_returns g (small18 g) y
    (at_most_two_returns19 g order cap y full) (by omega) (by omega)
  exact ⟨z,hz,dis,by omega⟩

/-- At an indegree-20 maximum with zero returns, some strict second row sends
at least fourteen edges beyond the first two outgoing layers. -/
theorem fourteen_exterior20 (g : Regular A 18) (order : Fintype.card V = 54)
    (y : V) (full : (inN A y).card = 20) (clear : MaxRoot.mark A y true = ∅) :
    ∃ z ∈ second A y, 14 ≤ (outN A z \ (outN A y ∪ second A y)).card := by
  have floor := second15 g order y
  have upper := shell_size_le g order y
  obtain ⟨z,hz,_,far⟩ := ShellSegment.exterior_of_returns (t := 0) g (small18 g) y
    (by simp [clear]) (by omega) (by omega)
  exact ⟨z,hz,by omega⟩

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.twelve_exterior19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.twelve_exterior19
/-- info: 'LeanCH.BR.CompromiseEighteenOrder.fourteen_exterior20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.fourteen_exterior20
