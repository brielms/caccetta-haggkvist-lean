import checkpoints.shen_extension.CatalogFamilyPayments
import checkpoints.shen_extension.PackingForwardRules

namespace LeanCH.BR.FamilyPayments.Test
open Closure WeightedSD

theorem native_payment {q D E V} (sub : ∀ i j, E i j = true → D i j = true)
    (payment : ForwardMerge.NativeMergePays q E V) : ForwardMerge.NativeMergePays q D V := by
  saturate_ch_families
  assumption

theorem pair_payment {q D E V} (sub : ∀ i j, E i j = true → D i j = true)
    (payment : RankedMerge.PairPays q E V) : RankedMerge.PairPays q D V := by
  saturate_ch_families
  assumption

theorem strict_decay {q D V F w} (noPay : ¬ForwardMerge.NativeMergePays q D V)
    (supply : RootFamilyEntry.RetainedBill q (FirstPacketBarrier.graph D F) V w →
      ForwardMerge.NativeMergePays q (FirstPacketBarrier.graph D F) V) :
    ∀ U ⊆ V, U.card + 1 < V.card → U.Nonempty →
      q * mass (ForwardMerge.rounds q (FirstPacketBarrier.graph D F) V w U (q-1)) w < mass U w := by
  saturate_ch_families
  assumption

theorem complete_cycles {q D V F}
    (complete : ∀ M, M ∈ F ↔ ShenCycleSuccessor.Cycle (FirstPacketBarrier.graph D F) V q M) :
    ∀ {M}, M ∈ F → ShenCycleSuccessor.Cycle (FirstPacketBarrier.graph D F) V q M := by
  saturate_ch_families
  assumption

end LeanCH.BR.FamilyPayments.Test

ch_catalog_axioms LeanCH.BR.FamilyPayments.Test.native_payment
ch_catalog_axioms LeanCH.BR.FamilyPayments.Test.pair_payment
ch_catalog_axioms LeanCH.BR.FamilyPayments.Test.strict_decay
ch_catalog_axioms LeanCH.BR.FamilyPayments.Test.complete_cycles
