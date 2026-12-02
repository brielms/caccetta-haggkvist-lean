import checkpoints.compromise_seventeen_20261202.sv_Triangle
import checkpoints.triangle_arbitrary_20261202.cofinal.WeightedGrid
import checkpoints.triangle_arbitrary_20261202.cofinal.RegularQuotients

namespace LeanCH.BR.WeightedGrid
open Finset BRq2 BRq3 BR45 WeightedSD

private theorem rung_seventeen : CofinalDegrees.Rung 3 17 :=
  fun _ hn hN G => CompromiseSeventeenOrder.degree_seventeen_triangle G hn hN

/-- The mass is fixed at 51. The host and its order are arbitrary. -/
theorem mass_fifty_one {D : CH.Digraph} {V : Finset ℕ} (safe : QFree D V 3)
    (w : ℕ → ℕ) (total : ∑v∈V,w v=51) :
    ∃v∈V, 0<w v ∧ w v+3*(∑u∈outN D V v,w u)≤51 :=
  weighted_row_of_rung (by decide) (by decide) rung_seventeen safe w total

/-- Every substitution over a triangle-free quotient with constant indegree 17
preserves the weighted triangle inequality of its individual fibres. -/
theorem unequal_fibres_seventeen {D E : CH.Digraph} {V I : Finset ℕ}
    (safe : QFree E I 3) (regular : ∀ i∈I,(inN E I i).card=17)
    (P : Substitution D E V I) (inside : ∀ i∈I,SmallRow 3 D (P.fiber i)) :
    SmallRow 3 D V :=
  RegularQuotients.unequal_fibres (by decide) rung_seventeen safe regular P inside

end LeanCH.BR.WeightedGrid

/-- info: 'LeanCH.BR.WeightedGrid.mass_fifty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.WeightedGrid.mass_fifty_one
/-- info: 'LeanCH.BR.WeightedGrid.unequal_fibres_seventeen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.WeightedGrid.unequal_fibres_seventeen
