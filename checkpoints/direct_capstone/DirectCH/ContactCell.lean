import checkpoints.direct_capstone.DirectCH.ContactLaw
import checkpoints.direct_capstone.DirectCH.ContactZone

/-! # Restricting and reversing the interval hierarchy

Inside a cell, parents lose the preceding d classes and nonneighbors
lose the middle d classes. These two bands have equal mass. Adjoining
the preceding band to an internal test set lets the same cancellation
work for the expansion inequality.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact

open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure
noncomputable section

variable {V : Type*} [DecidableEq V] {d : ℕ} {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V} {c : V → Label d} {m : ℝ}

private lemma backwards (a b : Label d) : step b a ↔ 2 * d < offset a b := by
  rw [offset_step a, offset_zero.mpr (rfl : a = a)]
  omega

private lemma forwards (a b : Label d) : step a b ↔ 0 < offset a b ∧ offset a b ≤ d := by
  rw [offset_step a, offset_zero.mpr (rfl : a = a)]
  omega

/-- The positive expanding tie descends to each class without rescaling. -/
theorem Law.cell_law [Fintype V] (A : Law D p S) (L : Level D p S c m) (a : Label d) :
    Law D p (cell S c a) := by
  let T := cell S c a
  let I := S.filter fun j => 2 * d < offset a (c j)
  let Z := S.filter fun j => d < offset a (c j) ∧ offset a (c j) ≤ 2 * d
  have memT (j : V) : j ∈ T ↔ j ∈ S ∧ c j = a := mem_filter
  have sub : T ⊆ S := filter_subset _ _
  have ii (j : V) : j ∈ I ↔ j ∈ S ∧ 2 * d < offset a (c j) := mem_filter
  have zz (j : V) : j ∈ Z ↔ j ∈ S ∧ d < offset a (c j) ∧ offset a (c j) ≤ 2 * d := mem_filter
  have awayI : Disjoint T I := by
    refine disjoint_left.mpr fun j h k => ?_
    have f := ((ii j).mp k).2
    rw [offset_zero.mpr ((memT j).mp h).2] at f
    omega
  have awayZ : Disjoint T Z := by
    refine disjoint_left.mpr fun j h k => ?_
    have f := ((zz j).mp k).2
    rw [offset_zero.mpr ((memT j).mp h).2] at f
    omega
  have equal : (∑ j ∈ I, p j) = ∑ j ∈ Z, p j := by
    have hi : I = S.filter (fun j => 2 * d + 1 ≤ offset a (c j) ∧
        offset a (c j) < 2 * d + 1 + d) := by
      ext j
      rw [ii, mem_filter]
      have := offset_lt a (c j)
      exact and_congr Iff.rfl (by omega)
    have hz : Z = S.filter (fun j => d + 1 ≤ offset a (c j) ∧
        offset a (c j) < d + 1 + d) := by
      ext j
      rw [zz, mem_filter]
      exact and_congr Iff.rfl (by omega)
    rw [hi, hz, L.offset_mass a _ d (by omega), L.offset_mass a _ d (by omega)]
  have par (i : V) (hi : i ∈ T) : parents D S i = parents D T i ∪ I := by
    ext j
    rw [mem_parents, mem_union, mem_parents, ii, memT]
    by_cases eq : c j = a
    · rw [offset_zero.mpr eq]
      simp [eq]
    by_cases hj : j ∈ S
    · have join := L.join j hj i (sub hi) (by rw [((memT i).mp hi).2]; exact eq)
      rw [((memT i).mp hi).2, backwards] at join
      simp [eq, hj, join]
    simp [hj]
  have miss (i : V) (hi : i ∈ T) : missing D S i = missing D T i ∪ Z := by
    ext j
    rw [mem_missing, mem_union, mem_missing, zz, memT]
    by_cases eq : c j = a
    · rw [offset_zero.mpr eq]
      simp [eq]
    by_cases hj : j ∈ S
    swap
    · simp [hj]
    have ne : c j ≠ c i := by rw [((memT i).mp hi).2]; exact eq
    have ineq := L.join j hj i (sub hi) ne
    have outeq := L.join i (sub hi) j hj ne.symm
    rw [((memT i).mp hi).2, backwards] at ineq
    rw [((memT i).mp hi).2, forwards] at outeq
    have diff : j ≠ i := fun e => ne (congrArg c e)
    have nz := mt (offset_zero (b := a) (a := c j)).mp eq
    simp only [hj, ineq, outeq, eq, true_and, and_false, false_and, false_or]
    constructor
    · rintro ⟨_, h, k⟩
      omega
    intro h
    exact ⟨diff, by omega, by omega⟩
  refine ⟨A.free, fun i hi => A.pos i (sub hi), ?_, ?_⟩
  · intro i hi
    have h := A.balance i (sub hi)
    rw [par i hi, miss i hi,
      sum_union (awayI.mono_left (show parents D T i ⊆ T from filter_subset _ _)),
      sum_union (awayZ.mono_left (show missing D T i ⊆ T from filter_subset _ _)), equal] at h
    exact add_right_cancel h
  intro i hi U incl
  have inT : U ⊆ T := incl.trans (filter_subset _ _)
  have test : U ∪ I ⊆ parents D S i := by
    rw [par i hi]
    exact union_subset_union incl (Subset.refl _)
  have cover : S ∩ freshParents D (U ∪ I) ⊆ (T ∩ freshParents D U) ∪ Z := by
    intro j hj
    obtain ⟨sj, h⟩ := mem_inter.mp hj
    obtain ⟨off, k, hk, e⟩ := mem_freshParents.mp h
    have jI : j ∉ I := fun ji => off (mem_union_right _ ji)
    have top : offset a (c j) ≤ 2 * d :=
      le_of_not_gt fun gt => jI ((ii j).mpr ⟨sj, gt⟩)
    rcases mem_union.mp hk with ku | ki
    · have tk := inT ku
      have eq : c j = a := by
        by_contra ne
        have edge := (L.join j sj k (sub tk) (by rw [((memT k).mp tk).2]; exact ne)).mp e
        rw [((memT k).mp tk).2, backwards] at edge
        exact top.not_gt edge
      exact mem_union_left _ (mem_inter.mpr ⟨(memT j).mpr ⟨sj, eq⟩, mem_freshParents.mpr
        ⟨fun z => off (mem_union_left _ z), k, ku, e⟩⟩)
    obtain ⟨sk, high⟩ := (ii k).mp ki
    have diff : c j ≠ c k := by intro eq; rw [eq] at top; omega
    have hit := (L.join j sj k sk diff).mp e
    rw [offset_step a] at hit
    exact mem_union_right _ ((zz j).mpr ⟨sj, by omega, top⟩)
  have h := (A.expand i (sub hi) _ test).trans (sum_le_sum_of_subset_of_nonneg cover (by
    intro j hj _
    exact (A.pos j (by
      rcases mem_union.mp hj with h | h
      · exact sub (mem_inter.mp h).1
      exact ((zz _).mp h).1)).le))
  rw [sum_union (awayI.mono_left inT), sum_union (awayZ.mono_left inter_subset_left), equal] at h
  exact le_of_add_le_add_right h

private lemma reverse_step (a b : Label d) : step a b ↔ step (-b) (-a) := by
  rw [forwards, forwards]
  simp only [offset, neg_sub_neg]

omit [DecidableEq V] [DecidableRel D] in
/-- Negating the cyclic labels reverses all joins. -/
lemma Level.reverse (L : Level D w S c m) :
    Level (revAdj D) w S (fun i => -c i) m := by
  refine ⟨L.hd, L.pos, L.unit, fun b => ?_, ?_⟩
  · have eq : cell S (fun i => -c i) b = cell S c (-b) := by
      ext i
      simp only [cell, mem_filter, neg_eq_iff_eq_neg]
    rw [eq, L.mass]
  intro i hi j hj ne
  have diff : c j ≠ c i := fun e => ne (congrArg Neg.neg e.symm)
  exact (L.join j hj i hi diff).trans (reverse_step _ _)

omit [DecidableEq V] [DecidableRel D] in
theorem Tree.reverse (T : Tree D w S) : Tree (revAdj D) w S := by
  induction T with
  | one i => exact .one i
  | @node d S c m L _ ih =>
    refine .node L.reverse fun b => ?_
    have eq : cell S (fun i => -c i) b = cell S c (-b) := by
      ext i
      simp only [cell, mem_filter, neg_eq_iff_eq_neg]
    rw [eq]
    exact ih (-b)

end
end LeanCH.DirectCapstone.Contact
