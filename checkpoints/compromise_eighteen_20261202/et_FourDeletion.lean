import checkpoints.triangle_arbitrary_20261202.deletion.DeletionCost
import checkpoints.compromise_seventeen_20261202.sv_Triangle

namespace LeanCH.BR.CompromiseEighteenOrder
open Finset BRq2 BRq3 ExtRowInduction

/-- Removing any four vertices from a candidate of order 54 leaves at least
two lost heads beyond the allowance of one head per surviving row. -/
theorem four_deletion_cost {D : CH.Digraph} {W S : Finset ℕ} (free : QFree D W 3)
    (order : W.card = 54) (degree : ∀ u ∈ W, 18 ≤ (outN D W u).card)
    (sub : S ⊆ W) (four : S.card = 4) :
    2 ≤ ∑ u ∈ W \ S, ((outN D S u).card - 1) := by
  have rung : CofinalDegrees.Rung 3 17 :=
    fun _ hp hn G => CompromiseSeventeenOrder.degree_seventeen_triangle G hp hn
  have prior : CHdegAt 3 17 := by
    intro F U live floor clean
    by_contra! short
    exact MaximumExclusion.noHost_of_rung (by decide) rung F U live short clean floor
  exact TriangleDeletion.four_vertices free (card_pos.mp (by omega)) degree sub four order
    (by decide) prior

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.four_deletion_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.four_deletion_cost
