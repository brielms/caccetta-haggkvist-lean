import checkpoints.compromise_generic_20261201.cg_CofinalDegrees
import checkpoints.shen_extension.BypassRepair

namespace LeanCH.BR.MaximumExclusion
open Finset BRq2 BRq3 BR45 BypassRepair CofinalDegrees

/-- Relabel an arbitrary induced carrier before applying a rung in the project's
original bounded-label formulation. The cutoff and minimum degree are unchanged. -/
theorem noHost_of_rung {q d : ℕ} (qp : 0 < q) (rung : Rung q d) : NoHost q d := by
  classical
  intro G U live size free degree
  have sub : U ⊆ range (U.sup id+1) := fun v hv => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hv))
  obtain ⟨e,_,_,into,onto⟩ := CH.Side.sc_finset_enumeration sub
  let E : CH.Digraph := fun i j => G (e i) (e j)
  have lift {i j k} (w : Walk E (range U.card) i j k) : Walk G U (e i) (e j) k := by
    induction w with
    | refl => exact .refl _
    | step hb hit _ ih => exact .step (into _ (mem_range.mp hb)) hit ih
  have safe : QFree E (range U.card) q := fun _ _ hp hq w => free _ _ hp hq (lift w)
  apply ShenReachTransition.no_cycle_of_free safe (rung U.card (card_pos.mpr live) size E _ _)
  · intro i hi
    change G (e i) (e i) = false
    exact Bool.eq_false_iff.mpr (loopfree free qp (into i hi))
  · intro i hi
    let H := BRq3.outN E (range U.card) i
    have covers : BRq3.outN G U (e i) ⊆ H.image e := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := onto z (outN_subset hz)
      exact mem_image.mpr ⟨j,BRq3.mem_outN.mpr ⟨mem_range.mpr hj,(BRq3.mem_outN.mp hz).2⟩,rfl⟩
    obtain ⟨T,ts,count⟩ := exists_subset_card_eq
      ((degree _ (into i hi)).trans ((card_le_card covers).trans card_image_le))
    refine ⟨T.toList,by simpa using count,T.nodup_toList,?_⟩
    intro j hj
    obtain ⟨jv,hit⟩ := BRq3.mem_outN.mp (ts (mem_toList.mp hj))
    exact ⟨mem_range.mp jv,hit⟩

end LeanCH.BR.MaximumExclusion
