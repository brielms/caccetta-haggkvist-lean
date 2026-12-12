import checkpoints.direct_capstone.DirectCH.ContactPrimitive

/-! # A least exception rules out simultaneous strict improvements

Only outgoing arcs need to be removed. A changed row must have
strictly more outgoing mass than actual second-neighbor mass.
The charges of an unchanged row are still bounded by the original
nonneighbor mass. This avoids placing any condition on the heads
of the removed arcs.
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

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma reverse_interval (h : TightInterval D) : TightInterval (revAdj D) := by
  obtain ⟨d, hd, b, law⟩ := h
  let neg : Label d ≃ Label d := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  refine ⟨d, hd, b.trans neg, fun i j => ?_⟩
  change D j i ↔ step (-b i) (-b j)
  have e (a b : Label d) : step a b ↔ 1 ≤ (b - a).val ∧ (b - a).val ≤ d := by
    rw [Fin.val_sub, show 3 * d + 1 - a.val + b.val = b.val + (3 * d + 1) - a.val by omega]
    rfl
  rw [law, e, e, neg_sub_neg]

namespace Primitive

variable (P : Primitive D p w)
include P

lemma reverse : Primitive (revAdj D) w p := by
  have base : ∀ i, (∑ j ∈ holes (revAdj D) i, w j) ≤ ∑ j ∈ inN (revAdj D) i, w j := by
    intro i
    rw [show holes (revAdj D) i = holes D i by ext j; simp [holes, revAdj, and_comm]]
    exact (P.pair.right i).symm.le
  have supp : Supports D w p := by
    intro X L cut
    by_contra! bad
    have opp : Cut (revAdj D) p L X := ⟨cut.dis.symm,
      fun i hi j hj => cut.no j hj i hi, bad⟩
    exact cut.heavy.not_ge (P.pair.supp L X opp)
  exact ⟨P.right, P.left, coupled_of_support P.right.free P.right.pos P.right.total base
    (fun i => (P.left.pos i).le) P.left.total supp, P.smaller,
    fun h => P.bad (reverse_interval h)⟩

/-- No compatible cut law can be supported on a proper set. -/
theorem supported_everywhere {q : V → ℝ}
    (nn : ∀ i, 0 ≤ q i) (total : ∑ i, q i = 1) (supp : Supports D w q) (i) : 0 < q i :=
  full_support P.right (coupled_of_support P.right.free P.right.pos P.right.total
    P.reverse.pair.base nn total supp) P.smaller P.reverse.bad i

/-- Delete any arcs simultaneously. If every changed row strictly
improves, no row at all can have a strict surplus. -/
theorem no_improvement {E : V → V → Prop} [DecidableRel E]
    (sub : ∀ i j, E i j → D i j)
    (rows : ∀ i, (∀ j, D i j → E i j) ∨
      ((∑ j ∈ exits E (outN E i), w j) < ∑ j ∈ outN E i, w j)) (l : V) :
    (∑ j ∈ outN E l, w j) ≤ ∑ j ∈ exits E (outN E l), w j := by
  classical
  let _ : Nonempty V := ⟨l⟩
  by_contra! strict
  let A := univ.filter fun i => (∑ j ∈ outN E i, w j) ≤ ∑ j ∈ exits E (outN E i), w j
  have Q : Restricted D E w A :=
    ⟨sub, fun i hi => (rows i).resolve_right (not_lt.mpr (mem_filter.mp hi).2),
      fun i hi => lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))⟩
  obtain ⟨q, nn, total, zero, support⟩ := restricted_support P.left.free P.right.pos
    (fun i => (P.pair.right i).symm.le) Q
  exact (P.supported_everywhere nn total support l).ne'
    (zero l (fun h => strict.not_ge (mem_filter.mp h).2))

end Primitive
end
end LeanCH.DirectCapstone.Contact
