import checkpoints.direct_capstone.DirectCH.GapMinimum

/-! # The minimum row sees many two-step nonneighbors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset Filter Topology
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    {w z u p : V → ℝ} {X : Finset (V × V)} {r a : ℝ}

variable [DecidableEq V]

/-- Count a nonadjacent pair if either endpoint reaches the other
in two steps. Each such pair is included in both orders. -/
def linked (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  univ.filter fun e => (e.1, e.2) ∈ second D (arrows D) ∨ (e.2, e.1) ∈ second D (arrows D)

lemma linked_sym (D : V → V → Prop) [DecidableRel D] (i j : V) (h : (i, j) ∈ linked D) :
    (j, i) ∈ linked D := mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.symm⟩

lemma linked_subset (D : V → V → Prop) [DecidableRel D] : linked D ⊆ gaps D := by
  rintro ⟨i, j⟩ h
  rcases (mem_filter.mp h).2 with a | b
  · exact second_subset a
  obtain ⟨ne, x, y⟩ := mem_gaps.mp (second_subset b)
  exact mem_gaps.mpr ⟨ne.symm, y, x⟩

private lemma child_row (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) (ha : 0 ≤ a)
    (lt : a < 1) (sg : 0 ≤ cubic a) (T : Finset V) (ne : T.Nonempty) :
    ∃ j ∈ T, (∑ k ∈ outN D j ∩ T, w k) ≤ a * ((∑ k ∈ T, w k) - w j) := by
  let _ : Nonempty T := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  let R := fun i j : T => D i.1 j.1
  have free : IsQFree R 3 := isQFree_subtype hf (· ∈ T)
  obtain ⟨i, low⟩ := weighted_cubic free (fun k : T => nn k.1) ha lt sg
  have eq : (∑ k ∈ outN R i, w k.1) = ∑ k ∈ outN D i.1 ∩ T, w k := by
    refine sum_bij (fun j _ => j.1) ?_ (fun _ _ _ _ eq => Subtype.ext eq) ?_ (fun _ _ => rfl)
    · intro j hj
      have ij := mem_outN.mp hj
      exact mem_inter.mpr ⟨mem_outN.mpr ij, j.2⟩
    intro j hj
    obtain ⟨ij, jt⟩ := mem_inter.mp hj
    have arc := mem_outN.mp ij
    exact ⟨⟨j, jt⟩, mem_outN.mpr arc, rfl⟩
  refine ⟨i.1, i.2, ?_⟩
  rw [← eq, ← sum_coe_sort T w]
  exact low

theorem row_cost (hf : IsQFree D 3) (hr : 0 < r) (f : Feasible D r w)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) (i : V)
    (tight : (∑ j ∈ outN D i, w j) = r) :
    (1 - a) * r < ∑ j ∈ rowSet (linked D) i, w j := by
  let T := (outN D i).filter fun j => 0 < w j
  have st : T ⊆ outN D i := filter_subset _ _
  have eq : (∑ j ∈ T, w j) = r := by
    refine (sum_subset st ?_).trans tight
    intro j hj miss
    exact le_antisymm (le_of_not_gt fun pos => miss (mem_filter.mpr ⟨hj, pos⟩)) (f.1 j)
  have ne : T.Nonempty := nonempty_of_ne_empty fun e => hr.ne (by simpa [e] using eq)
  obtain ⟨j, hj, small⟩ := child_row hf f.1 ha.le lt sg T ne
  have jp := (mem_filter.mp hj).2
  have sub : reached D i T ⊆ rowSet (linked D) i := by
    intro k hk
    obtain ⟨g, y, hy, yk⟩ := reach_mem.mp hk
    exact row_mem.mpr (mem_filter.mpr ⟨mem_univ _, Or.inl (mem_second.mpr
      ⟨g, y, mem_arrows.mpr (mem_outN.mp (st hy)), yk⟩)⟩)
  have price := sum_le_sum_of_subset_of_nonneg (f := w) sub (fun j _ _ => f.1 j)
  rw [eq] at small
  linarith only [f.2.2 j jp, small, mul_pos ha jp, eq, tight, price,
    leave_mass hf f.1 st hj]

end
end LeanCH.DirectCapstone.PathPrune.Cost
