import checkpoints.direct_capstone.DirectCH.LoadRigidity
import checkpoints.direct_capstone.DirectCH.ContactDeletion
import checkpoints.direct_capstone.DirectCH.SeymourMaxCut

/-! # The full nonneighbor set maximizes the defect

At a proper largest maximizer, removing a block of arcs strictly
improves every changed row as well as the root. This is impossible
at a least exception. On the full set the defect measures the
difference between the outgoing and incoming masses. Its weighted
sum is zero, so both masses must agree at every vertex.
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

theorem defect_max (l : V) {S : Finset V} (sub : S ⊆ holes D l) :
    defect D w l S ≤ defect D w l (holes D l) := by
  classical
  let A := (holes D l).powerset
  have ne : A.Nonempty := ⟨S, mem_powerset.mpr sub⟩
  obtain ⟨K, hk, max⟩ := exists_max_image A (defect D w l) ne
  let B := A.filter fun U => defect D w l U = defect D w l K
  have b : B.Nonempty := ⟨K, mem_filter.mpr ⟨hk, rfl⟩⟩
  obtain ⟨H, hh, large⟩ := exists_max_image B Finset.card b
  obtain ⟨inA, eq⟩ := mem_filter.mp hh
  by_cases full : H = holes D l
  · rw [← full, eq]
    exact max _ (mem_powerset.mpr sub)
  have top (U : Finset V) (lt : H ⊂ U) (hu : U ⊆ holes D l) :
      defect D w l U < defect D w l H := by
    rw [eq]
    refine lt_of_le_of_ne (max U (mem_powerset.mpr hu)) fun same => ?_
    exact (card_lt_card lt).not_ge (large U (mem_filter.mpr ⟨mem_powerset.mpr hu, same⟩))
  obtain ⟨E, _, incl, gain, rows⟩ := delete_of_proper_max P.left.free P.right.pos P.pair.right
    (mem_powerset.mp inA) full top
  exact (gain.not_ge (P.no_improvement incl rows l)).elim

theorem full_boundary (l : V) : exits D (holes D l) \ outN D l = inN D l := by
  ext i
  constructor
  · intro h
    obtain ⟨he, no⟩ := mem_sdiff.mp h
    obtain ⟨miss, t, ht, ti⟩ := mem_exits.mp he
    refine mem_inN.mpr (Classical.byContradiction fun e => miss (mem_filter.mpr
      ⟨mem_univ _, ?_, fun g => no (mem_outN.mpr g), e⟩))
    intro eq
    exact (mem_filter.mp ht).2.2.2 (eq ▸ ti)
  intro h
  have il := mem_inN.mp h
  obtain ⟨a, t, la, at', ti⟩ := P.left.squares i l il
  have ht : t ∈ holes D l := mem_filter.mpr ⟨mem_univ _, fun e => asym P.left.free il (e ▸ ti),
    isQFree_no_tri le_rfl P.left.free ti il, isQFree_no_tri le_rfl P.left.free la at'⟩
  exact mem_sdiff.mpr ⟨mem_exits.mpr ⟨fun hi => (mem_filter.mp hi).2.2.2 il, t, ht, ti⟩,
    fun hi => asym P.left.free il (mem_outN.mp hi)⟩

theorem full_defect (l : V) :
    defect D w l (holes D l) = outgoing D w l - incoming D w l := by
  rw [defect, P.full_boundary, ← P.pair.right]
  rfl

theorem balanced (i : V) : outgoing D w i = incoming D w i := by
  have pay (l) : 0 ≤ outgoing D w l - incoming D w l := by
    rw [← P.full_defect]
    have h := P.defect_max l (empty_subset _)
    simpa [defect, show exits D (∅ : Finset V) = ∅ by ext; simp] using h
  have zero : ∑ j, w j * (outgoing D w j - incoming D w j) = 0 := by
    simp only [mul_sub, sum_sub_distrib, sub_eq_zero, outgoing, incoming, outN, inN,
      sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [mul_ite, mul_zero, mul_comm]
  have h := (sum_eq_zero_iff_of_nonneg (s := univ) fun j _ =>
    mul_nonneg (P.right.pos j).le (pay j)).mp zero i (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (P.right.pos i).ne')

theorem triple (i : V) : w i + 3 * outgoing D w i = 1 := by
  have eq := P.balanced i
  unfold incoming outgoing at eq
  unfold outgoing
  linarith only [eq, P.pair.right i, P.pair.unit, mass P.left.free w i]

theorem nonpositive (l : V) (S : Finset V) (sub : S ⊆ holes D l) :
    defect D w l S ≤ 0 := by
  have h := P.defect_max l sub
  rwa [P.full_defect, P.balanced, sub_self] at h

omit P in
lemma shift_unique {x y : V → ℝ}
    (left : ∀ i, x i + 3 * outgoing D x i = 1)
    (right : ∀ i, y i + 3 * outgoing D y i = 1) : x = y := by
  let B : Matrix V V ℤ := Matrix.of fun i j => if D i j then 1 else 0
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    (UnitLoads.integer_shift (show 2 ≤ 3 by decide) B)
  apply inj
  ext i
  have eval (z : V → ℝ) :
      Matrix.mulVec ((Int.castRingHom ℝ).mapMatrix B) z i = outgoing D z i := by
    simp [Matrix.mulVec, dotProduct, B, RingHom.mapMatrix_apply, outgoing, outN, sum_filter,
      ite_mul]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, eval, Nat.cast_ofNat]
  exact (left i).trans (right i).symm

/-- The two laws coincide. The proof uses invertibility modulo 3 of
the integer shift, with no irreducibility hypothesis. -/
theorem same : p = w := by
  apply shift_unique (D := D) _ P.triple
  intro i
  have h : incoming D p i = outgoing D p i := P.reverse.balanced i
  have eq := P.left.tie i
  linarith only [eq, h]

end Primitive
end
end LeanCH.DirectCapstone.Contact
