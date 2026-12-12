import checkpoints.direct_capstone.DirectCH.SeymourCutTies

/-! # Positive expanding ties force two-step returns and squares

The parents of a vertex and its nonneighbors have equal weight. Thus
the fresh parents of the former exhaust the latter. Moreover the closed
parent set cannot be contained in the parent set of a different vertex,
because it has strictly more mass than its own fresh parents.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.SeymourCuts

open Finset UnitLoads.Pressure TiedNeighborhoods
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

private lemma fresh_subset (hf : IsQFree D 3) (j : V) (T : Finset V)
    (lo : inN D j ⊆ T) (hi : T ⊆ insert j (inN D j)) :
    freshParents D T ⊆ holes D j := by
  intro i h
  obtain ⟨off, k, hk, ik⟩ := mem_freshParents.mp h
  have no : ¬ D i j := fun e => off (lo (mem_inN.mpr e))
  rcases mem_insert.mp (hi hk) with eq | hit
  · exact (no (eq ▸ ik)).elim
  have kj := mem_inN.mp hit
  exact mem_filter.mpr ⟨mem_univ _, fun e => asym hf kj (e ▸ ik),
    isQFree_no_tri le_rfl hf ik kj, no⟩

/-- The positive equality conditions alone supply every structural
field of a prime tie once primeness and nontriviality are known. -/
theorem prime_tie_of_positive {p : V → ℝ} (many : 2 ≤ Fintype.card V)
    (hf : IsQFree D 3) (prime : Prime D) (pos : ∀ i, 0 < p i) (total : ∑ i, p i = 1)
    (expand : Expanding D p) (tie : ∀ i, p i + outgoing D p i + 2 * incoming D p i = 1) :
    PrimeTie D p := by
  have bal (i : V) : (∑ j ∈ inN D i, p j) = ∑ j ∈ holes D i, p j := by
    have h := tie i
    unfold outgoing incoming at h
    linarith only [h, mass hf p i, total]
  have paths (i j : V) (ne : i ≠ j) (ij : ¬ D i j) (ji : ¬ D j i) :
      ∃ k, D i k ∧ D k j := by
    have h := expand j (inN D j) (Subset.refl _)
    have sub := fresh_subset hf j (inN D j) (Subset.refl _) (subset_insert _ _)
    have must : i ∈ freshParents D (inN D j) := by
      by_contra off
      have big : insert i (freshParents D (inN D j)) ⊆ holes D j :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, ne, ji, ij⟩) sub
      have le := sum_le_sum_of_subset_of_nonneg (f := p) big (fun k _ _ => (pos k).le)
      rw [sum_insert off] at le
      linarith only [le, h, bal j, pos i]
    obtain ⟨_, k, kj, ik⟩ := mem_freshParents.mp must
    exact ⟨k, ik, mem_inN.mp kj⟩
  have square (i j : V) (ij : D i j) : ∃ k l, D j k ∧ D k l ∧ D l i := by
    have witness : ∃ l, D l i ∧ ¬ D l j := by
      by_contra! bad
      have sub : insert i (inN D i) ⊆ inN D j := insert_subset (mem_inN.mpr ij)
        (fun l hl => mem_inN.mpr (bad l (mem_inN.mp hl)))
      have h := expand j _ sub
      have inc := fresh_subset hf i (insert i (inN D i)) (subset_insert _ _) (Subset.refl _)
      have le := h.trans (sum_le_sum_of_subset_of_nonneg inc (fun k _ _ => (pos k).le))
      rw [sum_insert (show i ∉ inN D i from fun h => no_self hf i (mem_inN.mp h))] at le
      linarith only [le, pos i, bal i]
    obtain ⟨l, li, lj⟩ := witness
    have ne : j ≠ l := fun e => asym hf ij (e.symm ▸ li)
    obtain ⟨k, jk, kl⟩ := paths j l ne (isQFree_no_tri le_rfl hf li ij) lj
    exact ⟨k, l, jk, kl, li⟩
  refine ⟨many, hf, prime, ?_, paths, square, pos, total, expand, tie⟩
  intro i j
  by_cases eq : i = j
  · exact ⟨0, eq⟩
  by_cases ij : D i j
  · exact ⟨1, j, ij, rfl⟩
  by_cases ji : D j i
  · obtain ⟨k, l, ik, kl, lj⟩ := square j i ji
    exact ⟨3, k, ik, l, kl, j, lj, rfl⟩
  obtain ⟨k, ik, kj⟩ := paths i j eq ij ji
  exact ⟨2, k, ik, j, kj, rfl⟩

end
end LeanCH.DirectCapstone.SeymourCuts
