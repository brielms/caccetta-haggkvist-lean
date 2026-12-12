import checkpoints.direct_capstone.DirectCH.ContactBalance
import checkpoints.direct_capstone.DirectCH.SeymourMaxCut

/-! # Decreasing boundary mass in a least exception

For any set of vertices, its whole first boundary maximizes the
defect among subsets of that boundary. Comparing with the empty set
bounds the second boundary by the first.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.Contact.Primitive
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w p : V → ℝ}
    (P : Primitive D p w)

include P

theorem setDefect_le_exits (S H : Finset V) (sub : H ⊆ exits D S) :
    setDefect D w S H ≤ setDefect D w S (exits D S) := by
  classical
  let A := (exits D S).powerset
  have ne : A.Nonempty := ⟨H, mem_powerset.mpr sub⟩
  obtain ⟨K, hk, max⟩ := exists_max_image A (setDefect D w S) ne
  let B := A.filter fun U => setDefect D w S U = setDefect D w S K
  have b : B.Nonempty := ⟨K, mem_filter.mpr ⟨hk, rfl⟩⟩
  obtain ⟨T, ht, large⟩ := exists_max_image B Finset.card b
  obtain ⟨inA, eq⟩ := mem_filter.mp ht
  by_cases full : T = exits D S
  · rw [← full, eq]
    exact max _ (mem_powerset.mpr sub)
  have top (U : Finset V) (lt : T ⊂ U) (hu : U ⊆ exits D S) :
      setDefect D w S U < setDefect D w S T := by
    rw [eq]
    refine lt_of_le_of_ne (max U (mem_powerset.mpr hu)) fun same => ?_
    exact (card_lt_card lt).not_ge (large U (mem_filter.mpr ⟨mem_powerset.mpr hu, same⟩))
  obtain ⟨E, _, l, incl, gain, rows⟩ := delete_of_set_max P.left.free P.right.pos P.pair.right
    (mem_powerset.mp inA) full top
  exact (gain.not_ge (P.no_improvement incl rows l)).elim

omit P in
lemma second_boundary (D : V → V → Prop) [DecidableRel D] (S : Finset V) :
    exits D (S ∪ exits D S) = exits D (exits D S) \ S := by
  ext z
  constructor
  · intro h
    obtain ⟨off, j, hj, jz⟩ := mem_exits.mp h
    have a : z ∉ S := fun e => off (mem_union_left _ e)
    have b : z ∉ exits D S := fun e => off (mem_union_right _ e)
    have g := (mem_union.mp hj).resolve_left (fun e => b (mem_exits.mpr ⟨a, j, e, jz⟩))
    exact mem_sdiff.mpr ⟨mem_exits.mpr ⟨b, j, g, jz⟩, a⟩
  intro h
  obtain ⟨hit, a⟩ := mem_sdiff.mp h
  obtain ⟨b, j, hj, jz⟩ := mem_exits.mp hit
  exact mem_exits.mpr ⟨fun e => (mem_union.mp e).elim a b, j, mem_union_right _ hj, jz⟩

theorem boundary_decreases (S : Finset V) :
    (∑ i ∈ exits D (S ∪ exits D S), w i) ≤ ∑ i ∈ exits D S, w i := by
  have h := P.setDefect_le_exits S ∅ (empty_subset _)
  rw [second_boundary]
  apply sub_nonneg.mp
  simpa [setDefect, show exits D (∅ : Finset V) = ∅ by ext; simp] using h

end
end LeanCH.DirectCapstone.Contact.Primitive
