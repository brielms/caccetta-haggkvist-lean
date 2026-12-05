import checkpoints.laws_external_20261130.results.ext_layer_tail_bounds

namespace LeanCH.BR.ExtDiagonalFlatCore
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6 ExtLayerTailBounds

/-- On the diagonal, an entirely flat prefix has at most one vertex in its
last tail closure. In particular its next shell pays the full degree. -/
theorem flat_core_floor {D : CH.Digraph} {V : Finset ℕ} {u q l : ℕ}
    (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, q ≤ (outN D V v).card)
    (q3 : 3 ≤ q) (l1 : 1 ≤ l) (lq : l + 2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i ≤ l → (bfs D V u i).card = q) :
    (Tl D V (bfs D V u) l).card ≤ 1 ∧ q ≤ (bfs D V u (l+1)).card := by
  classical
  have h := deep_tail_vector (k := l) (M := 1) free hu deg q3 le_rfl lq l1 1 le_rfl le_rfl
  rw [Nat.add_sub_cancel] at h
  have no_excess : (Icc 1 l).filter (fun i => (bfs D V u i).card ≠ q) = ∅ :=
    filter_eq_empty_iff.mpr fun i hi => not_not.mpr (flat i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  have bound : layerBound q q (fun i => (bfs D V u i).card) l ≤ 1 := by
    unfold layerBound
    split
    · decide
    dsimp only
    split
    · decide
    simp only [Nat.lt_irrefl, ite_false]
    exact min_le_right _ _
  have at_most_one := h.trans bound
  have width := flat l l1 le_rfl
  refine ⟨at_most_one, floor_of_proper_tail free hu deg width.le ?_⟩
  omega

/-- A top of width at most r above flat layers still has a width-r successor.
This uses the original clean-vertex theorem without an empty-tail premise. -/
theorem flat_prefix_narrow_next {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (k1 : 1 ≤ k) (kr : k + 2 ≤ r)
    (flat : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card = r)
    (top : (bfs D V u (k + 1)).card ≤ r) : r ≤ (bfs D V u (k+2)).card := by
  obtain ⟨z, hz, clean⟩ := ClaudeLawS2.cv_diag_full (bfs D V u) free (bfs_sub hu)
    r3 rq (by omega : 2 ≤ k+1) kr (fun i _ => bfs_depth i)
    (fun i i1 ik => flat i i1 (by omega)) top
    (bfs_disj _ _ (by omega))
    (fun i _ _ v vi => deg v (bfs_sub hu i vi))
    (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (fun z zt => by simpa only [Nat.add_sub_cancel] using ExtFlatTopTail.bfs_parent hu k1 zt)
  exact (deg z (bfs_sub hu _ hz)).trans (card_le_card clean)

#print axioms flat_core_floor
#print axioms flat_prefix_narrow_next
end LeanCH.BR.ExtDiagonalFlatCore
