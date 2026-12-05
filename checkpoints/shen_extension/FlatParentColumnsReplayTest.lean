import checkpoints.shen_extension.CrossedReturnRepair
import checkpoints.shen_extension.CHFamilyWorklist

namespace LeanCH.BR.FlatParentColumnsReplayTest
open BypassBankReplay FragmentScoreEquality

/-- The catalog must reject nesting on this particular bank with the rank
and all vertex labels still free. -/
example {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x) (rank : 3 ≤ r) :
    ¬ NestedTightParents X.D (X.V \ m.bank) (r-1) m.x := by
  saturate_ch_families
  assumption

open BRq2 BRq3 BR45 BRsGen CrossedReturnRepair

/-- Both exclusions must be recovered from the original flat bank and
the lower-degree induction hypothesis, with no preselected return paths. -/
example {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x) (rank : 3 ≤ r)
    (no : ¬∃ w ∈ X.V \ m.bank,
      (outN X.D (X.V \ m.bank) w).card + (ball X.D (X.V \ m.bank) w 2).card <
        (X.V \ m.bank).card)
    (lower : BypassRepair.NoHost q (r-2)) :
    (¬ LocalCut X.D (X.V \ m.bank) (r-1) m.x) ∧
      ¬ UnsupportedCut X.D (X.V \ m.bank) (r-1) m.x := by
  saturate_ch_families
  constructor <;> assumption

end LeanCH.BR.FlatParentColumnsReplayTest
