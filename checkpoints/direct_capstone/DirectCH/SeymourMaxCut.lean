import checkpoints.direct_capstone.DirectCH.SeymourCutTies

/-! # Simultaneous deletion at a maximal defect

Fix a root and a subset H of its nonneighbors. Delete every arc from
a successor of the root to a nonneighbor outside H. For a changed row
let T be its deleted targets. Compare the actual second neighborhood
after deletion and the exterior of H ∪ T with the original holes and
the exterior of H, counting their intersections as well as their unions.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.SeymourCuts
open Finset TiedNeighborhoods
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w : V → ℝ} {l i : V} {H : Finset V}

def defect (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (l : V) (H : Finset V) : ℝ :=
  (∑ j ∈ H, w j) - ∑ j ∈ exits D H \ outN D l, w j

namespace MaxCut

private def keep (D : V → V → Prop) (l : V) (H : Finset V) (i j : V) : Prop :=
  D i j ∧ (D l i → D l j ∨ j ∈ H)

private instance (D : V → V → Prop) [DecidableRel D] (l : V) (H : Finset V) :
    DecidableRel (keep D l H) :=
  fun i j => inferInstanceAs (Decidable (D i j ∧ (D l i → D l j ∨ j ∈ H)))

private lemma path_hole (hf : IsQFree D 3) {a b z : V}
    (ab : D a b) (bz : D b z) (no : ¬ D a z) : z ∈ holes D a :=
  mem_filter.mpr ⟨mem_univ _, fun e => asym hf ab (e ▸ bz), no,
    isQFree_no_tri le_rfl hf ab bz⟩

private lemma removed (hf : IsQFree D 3) (li : D l i) {z : V}
    (hz : z ∈ outN D i \ outN (keep D l H) i) :
    z ∈ holes D l ∧ z ∉ H := by
  obtain ⟨old, gone⟩ := mem_sdiff.mp hz
  have e := mem_outN.mp old
  have away : ¬ (D l z ∨ z ∈ H) := fun h => gone (mem_outN.mpr ⟨e, fun _ => h⟩)
  exact ⟨path_hole hf li e (fun a => away (.inl a)), fun h => away (.inr h)⟩

/-- Every actual second target outside the root's outgoing row and H
is reached via H. -/
private lemma through (li : D l i) {z : V}
    (hz : z ∈ exits (keep D l H) (outN (keep D l H) i))
    (away : z ∉ outN D l) (off : z ∉ H) :
    z ∈ exits D H \ outN D l := by
  obtain ⟨_, j, hj, jz⟩ := mem_exits.mp hz
  have h : j ∈ H := ((mem_outN.mp hj).2 li).resolve_left
    (fun e => (jz.2 e).elim (fun g => away (mem_outN.mpr g)) off)
  exact mem_sdiff.mpr ⟨mem_exits.mpr ⟨off, j, h, jz.1⟩, away⟩

private lemma payment (hf : IsQFree D 3) (nn : ∀ z, 0 ≤ w z) (li : D l i) (H : Finset V) :
    let G := keep D l H
    let T := outN D i \ outN G i
    (∑ z ∈ exits G (outN G i), w z) + (∑ z ∈ exits D (H ∪ T) \ outN D l, w z) ≤
      (∑ z ∈ holes D i, w z) + ∑ z ∈ exits D H \ outN D l, w z := by
  intro G T
  let B := exits G (outN G i)
  let M := exits D (H ∪ T) \ outN D l
  let R := exits D H \ outN D l
  have before {z : V} (hz : z ∈ B) (no : ¬ D i z) : z ∈ holes D i := by
    obtain ⟨_, j, hj, jz⟩ := mem_exits.mp hz
    exact path_hole hf (mem_outN.mp hj).1 jz.1 no
  have old {z : V} (hz : z ∈ B) (iz : D i z) : z ∈ T :=
    mem_sdiff.mpr ⟨mem_outN.mpr iz, (mem_exits.mp hz).1⟩
  have one : B ⊆ holes D i ∪ R := by
    intro z hz
    by_cases iz : D i z
    · obtain ⟨miss, off⟩ := removed hf li (old hz iz)
      exact mem_union_right _ (through li hz (fun e => (mem_filter.mp miss).2.2.1
        (mem_outN.mp e)) off)
    exact mem_union_left _ (before hz iz)
  have two : M ⊆ holes D i ∪ R := by
    intro z hz
    obtain ⟨reach, away⟩ := mem_sdiff.mp hz
    obtain ⟨off, j, hj, jz⟩ := mem_exits.mp reach
    rcases mem_union.mp hj with h | t
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_exits.mpr
        ⟨fun g => off (mem_union_left _ g), j, h, jz⟩, away⟩)
    have no : ¬ D i z := by
      intro iz
      apply off
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_outN.mpr iz, ?_⟩)
      intro h
      exact ((mem_outN.mp h).2 li).elim (fun e => away (mem_outN.mpr e))
        (fun e => off (mem_union_left _ e))
    exact mem_union_left _ (path_hole hf (mem_outN.mp (mem_sdiff.mp t).1) jz no)
  have both : B ∩ M ⊆ holes D i ∩ R := by
    intro z hz
    obtain ⟨hb, hm⟩ := mem_inter.mp hz
    obtain ⟨reach, away⟩ := mem_sdiff.mp hm
    have off := (mem_exits.mp reach).1
    exact mem_inter.mpr ⟨before hb (fun e => off (mem_union_right _ (old hb e))),
      through li hb away (fun e => off (mem_union_left _ e))⟩
  conv => lhs; rw [← sum_union_inter]
  conv => rhs; rw [← sum_union_inter]
  exact add_le_add
    (sum_le_sum_of_subset_of_nonneg (union_subset one two) (fun z _ _ => nn z))
    (sum_le_sum_of_subset_of_nonneg both (fun z _ _ => nn z))

private lemma source (hf : IsQFree D 3) (pos : ∀ z, 0 < w z)
    (bal : (∑ z ∈ outN D l, w z) = ∑ z ∈ holes D l, w z)
    (sub : H ⊆ holes D l) (proper : H ≠ holes D l) :
    let G := keep D l H
    (∑ z ∈ exits G (outN G l), w z) < ∑ z ∈ outN G l, w z := by
  intro G
  have same : outN G l = outN D l := by
    ext z
    rw [mem_outN, mem_outN]
    exact ⟨fun e => e.1, fun e => ⟨e, fun h => (no_self hf l h).elim⟩⟩
  rw [same, bal]
  have dest : exits G (outN D l) ⊆ H := by
    intro z hz
    obtain ⟨off, j, lj, jz⟩ := mem_exits.mp hz
    exact (jz.2 (mem_outN.mp lj)).resolve_left (fun e => off (mem_outN.mpr e))
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg dest (fun z _ _ => (pos z).le))
  obtain ⟨a, ha, off⟩ := not_subset.mp (show ¬holes D l ⊆ H from
    fun h => proper (Subset.antisymm sub h))
  have h := sum_le_sum_of_subset_of_nonneg (f := w) (insert_subset ha sub) (fun z _ _ => (pos z).le)
  rw [sum_insert off] at h
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (pos a)) h

end MaxCut

open MaxCut in
/-- A proper inclusion-maximal maximizer allows simultaneous arc deletion.
The root has strict surplus, and every row losing any arc does too. -/
theorem delete_of_proper_max {l : V} {H : Finset V}
    (hf : IsQFree D 3) (pos : ∀ i, 0 < w i)
    (bal : ∀ i, (∑ j ∈ outN D i, w j) = ∑ j ∈ holes D i, w j)
    (sub : H ⊆ holes D l) (proper : H ≠ holes D l)
    (top : ∀ U, H ⊂ U → U ⊆ holes D l → defect D w l U < defect D w l H) :
    ∃ (G : V → V → Prop) (_ : DecidableRel G), (∀ i j, G i j → D i j) ∧
      ((∑ j ∈ exits G (outN G l), w j) < ∑ j ∈ outN G l, w j) ∧
      ∀ i, (∀ j, D i j → G i j) ∨
        ((∑ j ∈ exits G (outN G i), w j) < ∑ j ∈ outN G i, w j) := by
  let G := keep D l H
  refine ⟨G, inferInstance, fun _ _ e => e.1, source hf pos (bal l) sub proper, fun i => ?_⟩
  by_cases same : ∀ j, D i j → G i j
  · exact Or.inl same
  right
  push Not at same
  obtain ⟨j, ij, lost⟩ := same
  have li : D l i := by
    by_contra no
    exact lost ⟨ij, fun e => (no e).elim⟩
  let T := outN D i \ outN G i
  have mem : j ∈ T := mem_sdiff.mpr ⟨mem_outN.mpr ij, fun e => lost (mem_outN.mp e)⟩
  have inside : T ⊆ holes D l := fun _ e => (removed hf li e).1
  have sep : Disjoint H T := disjoint_left.mpr fun _ h e => (removed hf li e).2 h
  have strict : H ⊂ H ∪ T :=
    ⟨subset_union_left, fun h => (removed hf li mem).2 (h (mem_union_right _ mem))⟩
  have improve := top (H ∪ T) strict (union_subset sub inside)
  rw [defect, defect, sum_union sep] at improve
  have old : outN G i ⊆ outN D i := fun _ e => mem_outN.mpr (mem_outN.mp e).1
  have count : (∑ z ∈ T, w z) + (∑ z ∈ outN G i, w z) = ∑ z ∈ outN D i, w z :=
    sum_sdiff old
  have bound := payment hf (fun z => (pos z).le) li H
  change (∑ z ∈ exits G (outN G i), w z) + (∑ z ∈ exits D (H ∪ T) \ outN D l, w z) ≤
      (∑ z ∈ holes D i, w z) + ∑ z ∈ exits D H \ outN D l, w z at bound
  linarith only [bound, bal i, improve, count]

end
end LeanCH.DirectCapstone.SeymourCuts
