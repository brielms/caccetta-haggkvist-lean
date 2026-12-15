import checkpoints.direct_capstone.DirectCH.LightChild
import checkpoints.direct_capstone.DirectCH.DeletionCards
import checkpoints.direct_capstone.DirectCH.RectangleBalls

/-! # Restoration from proper children at cutoff three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Donor
open UnitLoads PathPrune Ranked
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D]

/-- These are genuine deletion prices. The strict shifted inequality
is only assumed on the parent. -/
theorem first_children (F : ShiftFirst D 3) (x : V) : ∃ z, Child D x z := by
  obtain ⟨j,xj⟩ := F.has_exit x
  have many : 2 ≤ Fintype.card V := by
    rw [← card_univ]
    exact one_lt_card.mpr ⟨x,mem_univ x,j,mem_univ j,TiedNeighborhoods.distinct F.free xj⟩
  obtain ⟨Q,h⟩ := DeletionFrame.exists_cards (Rectify.shifted_children F) F.reverse.free many
  refine ⟨Q x,h.nn x,h.one x,h.zero x,fun i ne => ?_⟩
  have pay := h.off x i ne
  rw [shiftMat_load,h.one] at pay
  change Q x i + (3 : ℕ) * (∑ j ∈ inN D i, Q x j) - 1 ≤ 0 at pay
  rw [slack]
  norm_num at pay
  linarith only [pay]

/-- Data available on either orientation without passing the value of
the parent game, or its optimizer, to the remaining test. -/
structure Ready (D : V → V → Prop) [DecidableRel D] : Prop where
  flat : Ranked.Flat D
  split : SeparatedHeads D
  children : ∀ x, ∃ z, Child D x z
  peel : ∀ S : Finset V, S.Nonempty → ∃ y ∈ S, Safe D S y
  acyclic : ∀ S : Finset V, S.Nonempty → ¬ Closed D S

theorem ready (F : ShiftFirst D 3) : Ready D := by
  refine ⟨first_flat F,F.split_heads,first_children F,?_,fun _ ne => no_closed F ne⟩
  obtain ⟨w,pw,b,eq⟩ := first_flat F
  intro S ne
  obtain ⟨y,mem,_,safe⟩ := minimum_safe F pw eq ne
  exact ⟨y,mem,safe⟩

/-- One adaptive restoration is enough. Alternatively check only
the total slack on deletions which preserve all last escapes. -/
def Lift (D : V → V → Prop) [DecidableRel D] : Prop :=
  (∃ x, Respond D x) ∨ ∀ x, Safe D univ x → Aggregate D x

theorem Lift.excludes (h : Lift D) (F : ShiftFirst D 3) : False := by
  have pos (i : V) := (forward_exact F i).1
  have flat (i : V) : forward D i + 3 * (∑ j ∈ outN D i, forward D j) =
      (∑ j, forward D j) + 1 := by linarith only [(forward_exact F i).2]
  rcases h with ⟨x,r⟩|all
  · obtain ⟨_,_,c,p⟩ := r.plan F.free
    exact (lt_add_one _).not_ge (p.flat F.free c (fun i => (pos i).le) flat)
  obtain ⟨x,_,least,safe⟩ := minimum_safe F pos flat univ_nonempty
  obtain ⟨i,_,le⟩ := (all x safe).away _ (fun i => (pos i).le) (fun i => least i (mem_univ i))
  linarith only [le,flat i]

end Donor

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open SquareLift.Donor UnitLoads TiedNeighborhoods

/-- It suffices to meet one deletion test in either orientation of
each remaining prime support. The universal test remains open. -/
theorem literal_CH3_of_deletion_lift
    (rule : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      Ready D → Ready (revAdj D) → Lift D ∨ Lift (revAdj D)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_pivot_rule
  intro m hm D _ F sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rcases rule m hm D F.free sat F.prime (ready F) (ready F.reverse) with h|h
  · exact (h.excludes F).elim
  exact (h.excludes F.reverse).elim

end LeanCH.DirectCapstone
