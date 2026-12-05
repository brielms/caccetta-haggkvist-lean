import checkpoints.shen_extension.ReturnRectangleDensity
import checkpoints.shen_extension.CHFamilyWorklist

namespace LeanCH.BR.ReturnPruningReplayTest
open FragmentScoreEquality BypassBankReplay ReturnPruning CrossedReturnRepair BRq2 BRq3 BR45

/-- The parent and arbitrary-set exits propagate from the flat bank and
the actual lower quota, before any route or deletion is selected. -/
example {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x)
    (lower : BypassRepair.NoHost q (r-1)) :
    (¬ CountExit X.D (X.V \ m.bank) (r-1) m.x) ∧ (¬ ParentExit X.D (X.V \ m.bank) (r-1) m.x) ∧
      ¬ Repairable X.D (X.V \ m.bank) (r-1) m.x := by
  saturate_ch_families
  exact ⟨by assumption,by assumption,by assumption⟩

/-- Test the actual survivor labels from both alternatives. In the isolated
case the neighbor bound uses the very rows that blocked the two edits. -/
example {D U t x L} (front : Frontier D U t x) (rule : Both D U t x)
    (c : OneShortCarrier D U 3 t x) (flat : FlatErasure D U 3 t x)
    (size : U.card ≤ 3*t) (short : (outN D U x).card+1=t) (r : Routed D U t x L) :
    (extraReturn D U x L ∧ (returns D U x L).card ≤
      3*((missing D U t x (returns D U x L)) \ {L.h,L.k}).card+8) ∨
    ∃ w ∈ exterior U x L, ∃ z ∈ exterior U x L, w ≠ z ∧
      BlockedRow D U t x L.u L.v w ∧ BlockedRow (fun i j => D j i) U t x L.u L.v z ∧
      2 ≤ (outN D {x,L.u,L.v} w).card ∧ 2 ≤ (inN D {x,L.u,L.v} z).card ∧
      t ≤ (outN D U w ∩ outN D U x).card + (if D w x = true then 1 else 0) +
        3*(missing D U t x (exteriorHeads D U x w)).card+2 ∧
      t ≤ (inN D U z ∩ inN D U x).card + (if D x z = true then 1 else 0) +
        3*(missing (fun i j => D j i) U t x (exteriorHeads (fun i j => D j i) U x z)).card+2 := by
  rcases front.attachments L r with detour | ⟨w,wm,z,zm,ne,bw,bz,wc,zc⟩
  · exact Or.inl ⟨detour,detour_bound rule L⟩
  let E : CH.Digraph := fun i j => D j i
  have rev : OneShortCarrier E U 3 t x := ⟨c.free.reverse,c.marked,fun i hi away =>
    (c.other i hi away).trans_eq (flat.balanced i hi).symm,c.remaining⟩
  have deg : (outN E U x).card+1=t := by
    change (inN D U x).card+1=t
    rw [flat.balanced _ c.marked]
    exact short
  have real {a} (ha : a ∈ exterior U x L) := Finset.mem_erase.mp
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha).1).1
  exact Or.inr ⟨w,wm,z,zm,ne,bw,bz,wc,zc,
    row_neighbors rule.forward size short c (real wm).2 (real wm).1,
    row_neighbors rule.backward size deg rev (real zm).2 (real zm).1⟩

/-- The table-density exit is discovered with the return table on the same
labels. The numerical lower bounds do not require the quota induction. -/
example {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x)
    (turns : TurnTable X.D (X.V \ m.bank) m.x) :
    ¬ ReturnRectangles.Sparse X.D (X.V \ m.bank) m.x := by
  saturate_ch_families
  assumption

/-- Mixed tight rows and the full degree floor must force a repeated cell
without naming either of the original return intermediates. -/
example {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x)
    (rank : 3 ≤ r) (turns : TurnTable X.D (X.V \ m.bank) m.x) :
    ReturnRectangles.Repeats X.D (X.V \ m.bank) m.x := by
  saturate_ch_families
  assumption

/-- The root's lower quotas supply the induction on both endpoint sets. -/
example {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x)
    (lower : ∀ k, k < r → BypassRepair.NoHost q k) :
    ¬ ReturnRectangles.BoundedReturns X.D (X.V \ m.bank) m.x := by
  saturate_ch_families
  assumption

/-- On the actual tight endpoints, the second alternative counts all the
parents and heads with spare degree, retaining both endpoint sets. -/
example {q r} {X : ShenMinimumOrder.Source q r} {m : Cell}
    (cell : Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r-1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r-1) m.x)
    (lower : ∀ k, k < r → BypassRepair.NoHost q k) (rank : 3 ≤ r) :
    let U := X.V \ m.bank
    let P := (inN X.D U m.x).filter (fun i => (outN X.D U i).card = r-1)
    let H := (outN X.D U m.x).filter (fun i => (outN X.D U i).card = r-1)
    (∃ p ∈ P, ∃ h ∈ H, ∃ u ∈ ReturnRectangles.intermediates X.D U m.x p h,
      ∃ v ∈ ReturnRectangles.intermediates X.D U m.x p h, u ≠ v) ∨
      (outN X.D U m.x).card/2 ≤ (inN X.D U m.x \ P).card+(outN X.D U m.x \ H).card := by
  have law : ReturnRectangles.Multiplicity X.D (X.V \ m.bank) m.x := by
    saturate_ch_families
    assumption
  obtain ⟨p,pm,_,_,h,hm,_,_,_⟩ := crossed_on_bank cell flat carrier rank
  exact ReturnRectangles.repeat_or_many_omitted law (flat.balanced _ cell.xu)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) ⟨p,pm⟩ ⟨h,hm⟩


end LeanCH.BR.ReturnPruningReplayTest
