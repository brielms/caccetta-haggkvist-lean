import checkpoints.direct_capstone.DirectCH.SeymourMaxCut

/-! # Local degree balance from nonpositive defects

For a successor i of a root l, the exits of i outside the root's row
lie in its nonneighbors. Compare the mass of this set with the mass
of the nonneighbors of i outside the row. The defect gives a sharp
upper bound for the internal deficit, with exact coverage at equality.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.SeymourCuts

open Finset TiedNeighborhoods
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w : V → ℝ} {l i : V}

lemma neighborhood_outside (hf : IsQFree D 3) (li : D l i) :
    outN D i \ outN D l = outN D i ∩ holes D l := by
  ext z
  simp only [mem_sdiff, mem_inter, mem_outN, holes, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.1, fun e => asym hf li (e ▸ h.1), h.2, isQFree_no_tri le_rfl hf li h.1⟩,
    fun h => ⟨h.1, h.2.2.1⟩⟩

/-- Every fresh exterior exit from the part of the row in the root's
nonneighbors is itself a nonneighbor of i. -/
lemma neighborhood_exits_subset (hf : IsQFree D 3) (li : D l i) :
    exits D (outN D i ∩ holes D l) \ outN D l ⊆ holes D i \ outN D l := by
  intro z hz
  obtain ⟨hit, off⟩ := mem_sdiff.mp hz
  obtain ⟨no, k, hk, kz⟩ := mem_exits.mp hit
  have ik := mem_outN.mp (mem_inter.mp hk).1
  have iz : ¬ D i z := by
    intro e
    apply no
    rw [← neighborhood_outside hf li]
    exact mem_sdiff.mpr ⟨mem_outN.mpr e, off⟩
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun e => asym hf ik (e ▸ kz),
    iz, isQFree_no_tri le_rfl hf ik kz⟩, off⟩

omit [Fintype V] in
private lemma inside_outside (A B : Finset V) (w : V → ℝ) :
    (∑ j ∈ A ∩ B, w j) + (∑ j ∈ A \ B, w j) = ∑ j ∈ A, w j := by
  rw [add_comm]
  have eq : A \ (A ∩ B) = A \ B := by
    ext j
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [← eq]
  exact sum_sdiff inter_subset_left

/-- The exact internal deficit is the difference of two exterior masses. -/
lemma neighborhood_identity (hf : IsQFree D 3)
    (bal : ∀ j, (∑ k ∈ outN D j, w k) = ∑ k ∈ holes D j, w k) (li : D l i) :
    (∑ j ∈ missing D (outN D l) i, w j) - (∑ j ∈ children D (outN D l) i, w j) =
      (∑ j ∈ outN D i ∩ holes D l, w j) - ∑ j ∈ holes D i \ outN D l, w j := by
  have out := inside_outside (outN D i) (outN D l) w
  have miss := inside_outside (holes D i) (outN D l) w
  have a : outN D i ∩ outN D l = children D (outN D l) i := by
    ext j
    simp [mem_outN, and_comm]
  have b : holes D i ∩ outN D l = missing D (outN D l) i := by
    ext j
    simp only [mem_inter, holes, mem_filter, mem_univ, true_and, mem_missing]
    tauto
  rw [a, neighborhood_outside hf li, bal] at out
  rw [b] at miss
  linarith only [out, miss]

/-- The defect at this row alone controls its internal deficit. -/
theorem neighborhood_le_defect (hf : IsQFree D 3) (pos : ∀ j, 0 < w j)
    (bal : ∀ j, (∑ k ∈ outN D j, w k) = ∑ k ∈ holes D j, w k) (li : D l i) :
    (∑ j ∈ missing D (outN D l) i, w j) - (∑ j ∈ children D (outN D l) i, w j) ≤
      defect D w l (outN D i ∩ holes D l) := by
  rw [neighborhood_identity hf bal li, defect]
  exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg
    (neighborhood_exits_subset hf li) (fun j _ _ => (pos j).le)) _

theorem neighborhood_of_defect (hf : IsQFree D 3) (pos : ∀ j, 0 < w j)
    (bal : ∀ j, (∑ k ∈ outN D j, w k) = ∑ k ∈ holes D j, w k)
    (zero : ∀ H ⊆ holes D l, defect D w l H ≤ 0) (li : D l i) :
    (∑ j ∈ missing D (outN D l) i, w j) ≤ ∑ j ∈ children D (outN D l) i, w j :=
  sub_nonpos.mp ((neighborhood_le_defect hf pos bal li).trans (zero _ inter_subset_right))

lemma neighborhood_tight_defect (hf : IsQFree D 3) (pos : ∀ j, 0 < w j)
    (bal : ∀ j, (∑ k ∈ outN D j, w k) = ∑ k ∈ holes D j, w k)
    (zero : ∀ H ⊆ holes D l, defect D w l H ≤ 0) (li : D l i)
    (eq : (∑ j ∈ missing D (outN D l) i, w j) = ∑ j ∈ children D (outN D l) i, w j) :
    defect D w l (outN D i ∩ holes D l) = 0 := by
  have h := neighborhood_le_defect hf pos bal li
  rw [eq, sub_self] at h
  exact le_antisymm (zero _ inter_subset_right) h

/-- Equality in the restricted row forces the corresponding fresh exits
to cover every exterior nonneighbor of that row. -/
theorem neighborhood_tight_exits (hf : IsQFree D 3) (pos : ∀ j, 0 < w j)
    (bal : ∀ j, (∑ k ∈ outN D j, w k) = ∑ k ∈ holes D j, w k)
    (zero : ∀ H ⊆ holes D l, defect D w l H ≤ 0) (li : D l i)
    (eq : (∑ j ∈ missing D (outN D l) i, w j) = ∑ j ∈ children D (outN D l) i, w j) :
    exits D (outN D i ∩ holes D l) \ outN D l = holes D i \ outN D l := by
  have h := neighborhood_identity hf bal li
  rw [eq, sub_self] at h
  have pay := neighborhood_tight_defect hf pos bal zero li eq
  rw [defect] at pay
  have sub := neighborhood_exits_subset hf li
  refine Subset.antisymm sub fun j hj => ?_
  by_contra off
  have le := sum_le_sum_of_subset_of_nonneg (f := w) (insert_subset hj sub)
    (fun z _ _ => (pos z).le)
  rw [sum_insert off] at le
  linarith only [le, h, pay, pos j]

end
end LeanCH.DirectCapstone.SeymourCuts
