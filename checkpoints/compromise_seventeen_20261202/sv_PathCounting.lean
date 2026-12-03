import checkpoints.compromise_seventeen_20261202.sv_SoleHead
import checkpoints.compromise_generic_20261201.cg_FirstCeilingPartners

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- At degree seventeen, thirteen paths to a partner of indegree at most
thirteen meet both numerical thresholds of the free-degree deficit argument. -/
theorem excludes_path_profile [Nonempty V] (g : RowReplacement.Regular A 17) (order : Fintype.card V=51)
    (profile : ∀ y x, (inN A y).card=18 → MaxRoot.mark A y true={x} →
      13≤(inN A x∩outN A y).card ∧ (inN A x).card≤13) : False := by
  apply MaxRoot.first_ceiling_partners g (small17 g) (by decide) (by omega) (ceiling18 g order) (at_most_two_zero g order)
  · intro u full v non
    exact (neutral_overlap_one g order full non).trans (by decide)
  · intro u full ne
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    have bound := at_most_one g order u full
    obtain ⟨x,one⟩ := card_eq_one.mp (show (MaxRoot.mark A u true).card=1 by omega)
    exact ⟨x,one,profile u x full one⟩

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.excludes_path_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.excludes_path_profile
