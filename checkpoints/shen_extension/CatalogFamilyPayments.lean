import checkpoints.shen_extension.RootFamilyEntry
import checkpoints.shen_extension.CrossValueOmissions
import checkpoints.shen_extension.RankedMerge
import checkpoints.shen_extension.CatalogRuleRegistration

namespace LeanCH.BR.FamilyPayments
open Closure BRq2 BRq3 WeightedSD

/-- A paying subgraph still pays after adding arcs to its ambient graph. -/
theorem nativeMerge_mono {q D E V}
    (sub : ∀ i j, E i j = true → D i j = true)
    (payment : ForwardMerge.NativeMergePays q E V) : ForwardMerge.NativeMergePays q D V := by
  obtain ⟨J, hJ, pay⟩ := payment
  exact ⟨J, fun i j e => sub i j (hJ i j e), pay⟩

/-- Preserve the retained carrier and its payment when the ambient graph grows. -/
theorem pairPays_mono {q D E V}
    (sub : ∀ i j, E i j = true → D i j = true)
    (payment : RankedMerge.PairPays q E V) : RankedMerge.PairPays q D V := by
  obtain ⟨U, hU, room, J, hJ, pay⟩ := payment
  exact ⟨U, hU, room, J, fun i j e => sub i j (hJ i j e), pay⟩

/-- Failure of native payment forces strict decay on each eligible retained subset
of the selected family graph whenever a retained bill would pay there. -/
theorem family_strict_decay {q D V F w}
    (noPay : ¬ForwardMerge.NativeMergePays q D V)
    (supply : RootFamilyEntry.RetainedBill q (FirstPacketBarrier.graph D F) V w →
      ForwardMerge.NativeMergePays q (FirstPacketBarrier.graph D F) V) :
    ∀ U ⊆ V, U.card + 1 < V.card → U.Nonempty →
      q * mass (ForwardMerge.rounds q (FirstPacketBarrier.graph D F) V w U (q-1)) w < mass U w := by
  intro U sub room live
  apply lt_of_not_ge
  intro bill
  exact noPay (nativeMerge_mono (fun _ _ e => CrossValueOmissions.selected_sub e)
    (supply ⟨U, sub, room, live, bill⟩))

/-- A complete family supplies the cycle-membership premise of the repair-slack rule. -/
theorem cycles_of_complete {q D V F}
    (complete : ∀ M, M ∈ F ↔ ShenCycleSuccessor.Cycle (FirstPacketBarrier.graph D F) V q M) :
    ∀ {M}, M ∈ F → ShenCycleSuccessor.Cycle (FirstPacketBarrier.graph D F) V q M :=
  fun {M} mem => (complete M).mp mem

end LeanCH.BR.FamilyPayments

ch_catalog_forward LeanCH.BR.FamilyPayments.nativeMerge_mono [sub, payment]
ch_catalog_forward LeanCH.BR.FamilyPayments.pairPays_mono [sub, payment]
ch_catalog_forward LeanCH.BR.FamilyPayments.family_strict_decay [noPay, supply]
ch_catalog_forward LeanCH.BR.FamilyPayments.cycles_of_complete [complete]
