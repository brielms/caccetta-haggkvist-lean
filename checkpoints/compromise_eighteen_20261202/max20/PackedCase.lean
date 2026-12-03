import checkpoints.compromise_eighteen_20261202.max20.PackedReplay
import checkpoints.compromise_eighteen_20261202.max20.packed.checks
import checkpoints.compromise_eighteen_20261202.max20.packed.factors
import checkpoints.compromise_eighteen_20261202.et_Ceiling

namespace LeanCH.BR.CompromiseEighteenOrder
open CH.CompromiseGeneric CH.CompromiseSeven TagCases.n54d18h20
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- The zero-return palette table rules out maximum indegree twenty once the
positive return counts have been excluded. -/
theorem ceiling19_of_zero_returns (g : RowReplacement.Regular A 18) (order : Fintype.card V=54)
    (zero : ∀ y, (inN A y).card=20 → MaxRoot.mark A y true=∅) (u : V) : (inN A u).card≤19 := by
  have cap := ceiling20 g order
  by_contra! large
  have full : (inN A u).card=20 := le_antisymm (cap u) large
  have parts := MaxRoot.partition_sizes (fun v e => g.digon v v e e) g.digon u
  have deg := g.degree u
  have H : Tagged.Context A frame u := ⟨g,small18 g,cap,full,(by change (MaxRoot.neutral A u).card=15; omega),
    zero,by decide⟩
  apply H.excludes_packed (by decide) (by decide) (by decide) (by rw [order]; decide)
    weights gram factors index gram_correct
  intro a b c d ab bc cd packed
  simpa only [pass,decide_eq_true ab,decide_eq_true bc,decide_eq_true cd,packed,
    Bool.true_and,Bool.not_true,Bool.false_or,value,fee,plain] using checked a b c d

end LeanCH.BR.CompromiseEighteenOrder

/-- info: 'LeanCH.BR.CompromiseEighteenOrder.ceiling19_of_zero_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseEighteenOrder.ceiling19_of_zero_returns
