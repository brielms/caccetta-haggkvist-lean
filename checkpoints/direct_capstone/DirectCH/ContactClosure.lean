import checkpoints.direct_capstone.DirectCH.ContactFamily
import checkpoints.direct_capstone.DirectCH.ContactModule
import checkpoints.direct_capstone.DirectCH.ContactSinks
import checkpoints.direct_capstone.DirectCH.SeymourCommon
import checkpoints.direct_capstone.DirectCH.SeymourSetCuts

/-! # The prime equality classification and the one-unit indegree theorem

The local expanding law inside each outgoing neighborhood supplies
a strongly connected family of equality vertices. Their common
successors in the missing set have a boundary of exactly their own
mass. All members of the family are common parents of that set.
Decreasing boundary mass and balance force these parents to be a
module, so the family is a singleton. Its sole member is a sink.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

namespace Primitive

variable (P : Primitive D p w)
include P

/-- A tight set with at least one member has at most one common
parent. -/
theorem unique_parent {T : Finset V} (ne : T.Nonempty)
    (eq : (∑ j ∈ T, w j) = ∑ j ∈ exits D T, w j) : (allParents D T).card ≤ 1 :=
  P.parents_small ne ((P.boundary_decreases T).trans_eq eq.symm)

theorem sink (l : V) : ∃ i, SinkStep D l i := by
  obtain ⟨A, F⟩ := P.family l
  have seed (i) (hi : i ∈ A) : ∃ z ∈ holes D l, D i z := by
    have li := mem_outN.mp (F.sub hi)
    obtain ⟨z, t, iz, zt, tl⟩ := P.left.squares _ _ li
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, fun e => asym P.left.free li (e ▸ iz),
      isQFree_no_tri le_rfl P.left.free zt tl, isQFree_no_tri le_rfl P.left.free li iz⟩, iz⟩
  have ne := common_nonempty P.left.free P.right.pos P.pair.right (P.nonpositive l)
    F.ne F.sub F.tie F.strong seed
  have eq := common_exits P.left.free P.right.pos P.pair.right (P.nonpositive l)
    F.ne F.sub F.tie F.hit
  have sub : A ⊆ allParents D (common D l A) := fun i hi =>
    allParents_iff.mpr fun z hz => (mem_common.mp hz).2 i hi
  have one := card_le_one.mp ((card_le_card sub).trans (P.unique_parent ne eq))
  obtain ⟨i, hi⟩ := F.ne
  refine ⟨i, mem_outN.mp (F.sub hi), fun k lk ik => ?_⟩
  have off : k ∉ A := fun h => distinct P.left.free ik (one i hi k h)
  obtain ⟨j, hj, kj⟩ := F.hit k (mem_outN.mpr lk) off
  exact asym P.left.free ik (one j hj i hi ▸ kj)

/-- The local sink classification contradicts a least exceptional
graph, regardless of its order. -/
theorem impossible : False := by
  obtain ⟨i, _, none⟩ := P.minimum_no_sink
  obtain ⟨j, edge, sink⟩ := P.sink i
  obtain ⟨k, ik, jk⟩ := none j edge
  exact sink k ik jk

end Primitive

theorem no_primitive : ¬PrimitiveGap.{u} := by
  rintro ⟨W, _, _, H, _, a, b, P⟩
  exact P.impossible

theorem no_exceptional : ¬Exceptional.{u} :=
  mt primitive_of_exceptional no_primitive

/-- Every prime positive expanding equality graph is a tight
interval. -/
theorem prime_classification (P : PrimeTie D p) : TightInterval D :=
  Classical.byContradiction fun h => no_exceptional ⟨V, inferInstance, inferInstance, D,
    inferInstance, p, P, h⟩

theorem classified (n : ℕ) : Classified.{u} n :=
  fun _ _ _ _ _ _ _ P => prime_classification P

/-- Every positive local expanding equality law has a recursive
interval decomposition with equal mass at each split. -/
theorem Law.interval_tree (A : Law D p S) (ne : S.Nonempty) : Tree D p S :=
  A.tree ne (classified _)

end
end LeanCH.DirectCapstone.Contact

namespace LeanCH.DirectCapstone

/-- The literal ceiling bound through cutoff three with minimum
indegree at least r - 1. There is no restriction on the order, on
the tied vertices or on their neighborhoods. -/
theorem literal_CH3_near_regular {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (hi : ∀ i, r ≤ (inN (chAdj G n) i).card + 1) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_near_regular_of_primitive Contact.no_primitive hn hr hloop hmin hnr hi

end LeanCH.DirectCapstone
