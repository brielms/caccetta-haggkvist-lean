import checkpoints.compromise_seventeen_20261202.sv_Prefix
import checkpoints.compromise_generic_20261201.cg_UniformCeiling
import checkpoints.compromise_eighteen_20261202.compact.h21.checks
import checkpoints.compromise_eighteen_20261202.affine.h22.n54_d18_h22_rpooled_checks

namespace LeanCH.BR.CompromiseEighteenOrder
open CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

theorem small18 (g : RowReplacement.Regular A 18) : SmallUpTo A 18 :=
  MaximumExclusion.universal_small A g.digon g.triangle (fun k hp hk =>
    MaximumExclusion.noHost_of_rung (by decide)
      (CompromiseSeventeenOrder.lower_eight k hp (hk.trans (by decide))))

/-- The two highest possible indegrees have pooled certificates. This ceiling
applies also after any change of outgoing rows preserving regularity and girth. -/
theorem ceiling20 (g : RowReplacement.Regular A 18) (order : Fintype.card V=54)
    (u : V) : (inN A u).card≤20 := by
  apply MaximumExclusion.ceiling_of_pooled g order (by decide) (by decide) (small18 g) _ u
  intro h z budget part large
  rcases (show h=21 ∨ h=22 by omega) with rfl|rfl
  · obtain rfl : z=14 := by omega
    exact Or.inr ⟨Compact.n54_d18_h21_rpooled.weights,Compact.n54_d18_h21_rpooled.factors,
      Compact.n54_d18_h21_rpooled.checked⟩
  · obtain rfl : z=13 := by omega
    exact Or.inl ⟨Cases.n54_d18_h22_rpooled.weights,Cases.n54_d18_h22_rpooled.checked⟩

/-- Every vertex has at least fifteen strict second neighbours at order 54.
This uses the indegree ceiling on all possible regular row replacements. -/
theorem second15 (g : RowReplacement.Regular A 18) (order : Fintype.card V=54)
    (u : V) : 15≤(second A u).card := by
  have upper := RowReplacement.second_of_indegree g (by decide)
    (fun E _ clean => ceiling20 clean order) u
  omega

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.second15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.second15
