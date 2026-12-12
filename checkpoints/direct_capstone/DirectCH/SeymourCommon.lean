import checkpoints.direct_capstone.DirectCH.SeymourLocal

/-! # Tight exterior sets and common successors

Write the defect as twice the mass of a set minus the mass of its
closed outgoing neighborhood outside the root's row. Positivity makes
the latter operation preserve intersections of zero-defect sets.
Consequently every strongly connected family of tied rows inside the
root's row has a common successor among the root's nonneighbors, provided
each of those rows has such an exit.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.SeymourCuts
open Finset TiedNeighborhoods
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w : V → ℝ}
    {l i z : V} {H X Y A : Finset V}

/-- Closed outgoing neighborhood outside the root's row. -/
def reachCut (D : V → V → Prop) [DecidableRel D] (l : V) (H : Finset V) : Finset V :=
  (H ∪ exits D H) \ outN D l

lemma mem_reachCut :
    z ∈ reachCut D l H ↔ ¬D l z ∧ ∃ i ∈ H, z = i ∨ D i z := by
  constructor
  · intro h
    obtain ⟨hit, off⟩ := mem_sdiff.mp h
    refine ⟨fun e => off (mem_outN.mpr e), ?_⟩
    rcases mem_union.mp hit with a | b
    · exact ⟨z, a, .inl rfl⟩
    obtain ⟨_, j, hj, jz⟩ := mem_exits.mp b
    exact ⟨j, hj, .inr jz⟩
  rintro ⟨off, j, hj, rfl | e⟩
  · exact mem_sdiff.mpr ⟨mem_union_left _ hj, fun a => off (mem_outN.mp a)⟩
  refine mem_sdiff.mpr ⟨?_, fun a => off (mem_outN.mp a)⟩
  by_cases hz : z ∈ H
  · exact mem_union_left _ hz
  exact mem_union_right _ (mem_exits.mpr ⟨hz, j, hj, e⟩)

lemma reachCut_mono (sub : X ⊆ Y) : reachCut D l X ⊆ reachCut D l Y := by
  intro j hj
  obtain ⟨off, k, hk, e⟩ := mem_reachCut.mp hj
  exact mem_reachCut.mpr ⟨off, k, sub hk, e⟩

lemma reachCut_union (D : V → V → Prop) [DecidableRel D] (l : V) (X Y : Finset V) :
    reachCut D l (X ∪ Y) = reachCut D l X ∪ reachCut D l Y := by
  refine Subset.antisymm ?_ (union_subset
    (reachCut_mono subset_union_left) (reachCut_mono subset_union_right))
  intro j hj
  obtain ⟨off, k, hk, e⟩ := mem_reachCut.mp hj
  rcases mem_union.mp hk with h | h
  · exact mem_union_left _ (mem_reachCut.mpr ⟨off, k, h, e⟩)
  exact mem_union_right _ (mem_reachCut.mpr ⟨off, k, h, e⟩)

lemma defect_eq_reachCut (w : V → ℝ) (sub : H ⊆ holes D l) :
    defect D w l H = 2 * (∑ j ∈ H, w j) - ∑ j ∈ reachCut D l H, w j := by
  have off : H \ outN D l = H := sdiff_eq_self_of_disjoint
    (disjoint_left.mpr fun j hj a => (mem_filter.mp (sub hj)).2.2.1 (mem_outN.mp a))
  have sep : Disjoint H (exits D H \ outN D l) := disjoint_left.mpr fun _ h e =>
    (mem_exits.mp (mem_sdiff.mp e).1).1 h
  rw [defect, reachCut, union_sdiff_distrib, off, sum_union sep]
  ring

/-- Two tight sets have tight union and intersection. Their closed
exterior neighborhoods commute with intersection, even as sets. -/
theorem defect_inter (pos : ∀ j, 0 < w j) (zero : ∀ H ⊆ holes D l, defect D w l H ≤ 0)
    (sx : X ⊆ holes D l) (sy : Y ⊆ holes D l)
    (tx : defect D w l X = 0) (ty : defect D w l Y = 0) :
    defect D w l (X ∩ Y) = 0 ∧ defect D w l (X ∪ Y) = 0 ∧
      reachCut D l (X ∩ Y) = reachCut D l X ∩ reachCut D l Y := by
  have si : X ∩ Y ⊆ holes D l := inter_subset_left.trans sx
  have su := union_subset sx sy
  have ti := zero _ si
  have tu := zero _ su
  have inter : reachCut D l (X ∩ Y) ⊆ reachCut D l X ∩ reachCut D l Y :=
    subset_inter (reachCut_mono inter_subset_left) (reachCut_mono inter_subset_right)
  have gap : defect D w l (X ∩ Y) + defect D w l (X ∪ Y) =
      (∑ j ∈ reachCut D l X ∩ reachCut D l Y, w j) - ∑ j ∈ reachCut D l (X ∩ Y), w j := by
    rw [defect_eq_reachCut _ sx] at tx
    rw [defect_eq_reachCut _ sy] at ty
    rw [defect_eq_reachCut _ si, defect_eq_reachCut _ su, reachCut_union]
    linarith only [tx, ty, sum_union_inter (s₁ := X) (s₂ := Y) (f := w),
      sum_union_inter (s₁ := reachCut D l X) (s₂ := reachCut D l Y) (f := w)]
  have pay := sum_le_sum_of_subset_of_nonneg (f := w) inter (fun j _ _ => (pos j).le)
  refine ⟨le_antisymm ti (by linarith only [gap, tu, pay]),
    le_antisymm tu (by linarith only [gap, ti, pay]), Subset.antisymm inter ?_⟩
  intro j hj
  by_contra off
  have le := sum_le_sum_of_subset_of_nonneg (f := w) (insert_subset hj inter)
    (fun k _ _ => (pos k).le)
  rw [sum_insert off] at le
  linarith only [gap, ti, tu, le, pos j]

/-- The root's nonneighbors that receive an arc from every member of A. -/
def common (D : V → V → Prop) [DecidableRel D] (l : V) (A : Finset V) : Finset V :=
  (holes D l).filter fun z => ∀ i ∈ A, D i z

@[simp] lemma mem_common : z ∈ common D l A ↔ z ∈ holes D l ∧ ∀ i ∈ A, D i z := mem_filter

lemma common_subset : common D l A ⊆ holes D l := filter_subset _ _

private lemma one_reach (hf : IsQFree D 3) (li : D l i)
    (eq : exits D (outN D i ∩ holes D l) \ outN D l = holes D i \ outN D l) :
    reachCut D l (outN D i ∩ holes D l) = (holes D l ∪ inN D l).filter fun z => ¬D z i := by
  rw [reachCut, union_sdiff_distrib, eq, ← neighborhood_outside hf li]
  ext z
  simp only [mem_union, mem_sdiff, mem_outN, holes, mem_filter, mem_univ, true_and, mem_inN]
  have a := asym hf (i := i) (j := z)
  have b := asym hf (i := z) (j := l)
  have c : z = l → D z i := by rintro rfl; exact li
  have d : z = i → D l z := by rintro rfl; exact li
  have e : z = l → ¬ D z l := by rintro rfl; exact no_self hf _
  tauto

section Tied

variable (hf : IsQFree D 3) (pos : ∀ j, 0 < w j)
    (bal : ∀ j, (∑ k ∈ outN D j, w k) = ∑ k ∈ holes D j, w k)
    (zero : ∀ H ⊆ holes D l, defect D w l H ≤ 0)

include hf pos bal zero

/-- A nonempty intersection of tied rows has zero defect. Its closed
exterior neighborhood consists exactly of the exterior vertices other
than the root that send no arc to the family. -/
theorem common_tight (ne : A.Nonempty) (sub : A ⊆ outN D l)
    (tie : ∀ i ∈ A, (∑ j ∈ missing D (outN D l) i, w j) =
      ∑ j ∈ children D (outN D l) i, w j) :
    defect D w l (common D l A) = 0 ∧
      reachCut D l (common D l A) = (holes D l ∪ inN D l).filter fun z => ∀ i ∈ A, ¬ D z i := by
  induction A using Finset.induction_on with
  | empty => exact (not_nonempty_empty ne).elim
  | @insert i A _ ih =>
    have li := mem_outN.mp (sub (mem_insert_self i A))
    have t := tie i (mem_insert_self i A)
    have tx := neighborhood_tight_defect hf pos bal zero li t
    have ex := one_reach hf li (neighborhood_tight_exits hf pos bal zero li t)
    rcases eq_empty_or_nonempty A with rfl | ha
    · have eq : common D l {i} = outN D i ∩ holes D l := by
        ext z
        simp [mem_outN, and_comm]
      rw [show insert i (∅ : Finset V) = {i} from rfl, eq, ex]
      simpa using tx
    obtain ⟨ty, ey⟩ := ih ha (fun j hj => sub (mem_insert_of_mem hj))
      (fun j hj => tie j (mem_insert_of_mem hj))
    have eq : common D l (insert i A) = (outN D i ∩ holes D l) ∩ common D l A := by
      ext z
      simp only [mem_common, mem_inter, mem_outN, forall_mem_insert]
      tauto
    obtain ⟨ti, _, ei⟩ := defect_inter pos zero inter_subset_right common_subset tx ty
    rw [eq, ei, ex, ey]
    refine ⟨ti, ?_⟩
    ext z
    simp only [mem_inter, mem_filter, forall_mem_insert]
    tauto

/-- A nonempty family of tied rows avoiding a fixed exterior parent
has a common successor from which that parent is reached in at most
one step. -/
lemma common_cover (ne : A.Nonempty) (sub : A ⊆ outN D l)
    (tie : ∀ i ∈ A, (∑ j ∈ missing D (outN D l) i, w j) =
      ∑ j ∈ children D (outN D l) i, w j)
    (hz : z ∈ holes D l ∪ inN D l) (off : ∀ i ∈ A, ¬ D z i) :
    ∃ y ∈ common D l A, z = y ∨ D y z := by
  have h : z ∈ reachCut D l (common D l A) := by
    rw [(common_tight hf pos bal zero ne sub tie).2]
    exact mem_filter.mpr ⟨hz, off⟩
  exact (mem_reachCut.mp h).2

/-- Maximize the number of rows in the family hitting a single exterior
target. All rows with no arc from that target can hit another target
simultaneously, including every predecessor of any row hitting the first.
Thus the maximizing family of hits is closed under predecessors. -/
theorem common_nonempty (ne : A.Nonempty) (sub : A ⊆ outN D l)
    (tie : ∀ i ∈ A, (∑ j ∈ missing D (outN D l) i, w j) =
      ∑ j ∈ children D (outN D l) i, w j)
    (strong : ∀ X ⊆ A, X.Nonempty → X ≠ A → ∃ i ∈ A, i ∉ X ∧ ∃ j ∈ X, D i j)
    (seed : ∀ i ∈ A, ∃ z ∈ holes D l, D i z) :
    (common D l A).Nonempty := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨a, ha, ia⟩ := seed i hi
  obtain ⟨z, hz, best⟩ := exists_max_image (holes D l) (fun j => (parents D A j).card) ⟨a, ha⟩
  have hit : (parents D A z).Nonempty := card_pos.mp
    (lt_of_lt_of_le (card_pos.mpr ⟨i, mem_parents.mpr ⟨hi, ia⟩⟩) (best a ha))
  by_cases eq : parents D A z = A
  · exact ⟨z, mem_common.mpr ⟨hz, fun j hj =>
      (mem_parents.mp (eq.symm ▸ hj : j ∈ parents D A z)).2⟩⟩
  obtain ⟨u, hu, off, v, hv, uv⟩ := strong (parents D A z) (filter_subset _ _) hit eq
  have vz := (mem_parents.mp hv).2
  let B := insert u (parents D A z)
  have bsub : B ⊆ A := insert_subset hu (filter_subset _ _)
  have no (j : V) (hj : j ∈ B) : ¬ D z j := by
    rcases mem_insert.mp hj with rfl | h
    · exact isQFree_no_tri le_rfl hf uv vz
    exact asym hf (mem_parents.mp h).2
  obtain ⟨y, hy, _⟩ := common_cover hf pos bal zero (insert_nonempty _ _) (bsub.trans sub)
    (fun j hj => tie j (bsub hj)) (mem_union_left _ hz) no
  have b : B ⊆ parents D A y := fun j hj =>
    mem_parents.mpr ⟨bsub hj, (mem_common.mp hy).2 j hj⟩
  have le := (card_le_card b).trans (best y (common_subset hy))
  rw [show B = insert u (parents D A z) from rfl, card_insert_of_notMem off] at le
  exact (Nat.not_succ_le_self _ le).elim

/-- When every other member of the root's row sends to the family,
the common set is tight with respect to the entire graph. -/
theorem common_exits (ne : A.Nonempty) (sub : A ⊆ outN D l)
    (tie : ∀ i ∈ A, (∑ j ∈ missing D (outN D l) i, w j) =
      ∑ j ∈ children D (outN D l) i, w j)
    (hit : ∀ i ∈ outN D l, i ∉ A → ∃ j ∈ A, D i j) :
    (∑ j ∈ common D l A, w j) = ∑ j ∈ exits D (common D l A), w j := by
  have sep : Disjoint (exits D (common D l A)) (outN D l) := by
    refine disjoint_left.mpr fun i he hi => ?_
    obtain ⟨_, z, hz, zi⟩ := mem_exits.mp he
    have h := (mem_common.mp hz).2
    obtain ⟨j, hj, ij⟩ := hit i hi (fun a => asym hf (h i a) zi)
    exact isQFree_no_tri le_rfl hf zi ij (h j hj)
  have t := (common_tight hf pos bal zero ne sub tie).1
  rw [defect, sdiff_eq_self_of_disjoint sep] at t
  exact sub_eq_zero.mp t

end Tied

end
end LeanCH.DirectCapstone.SeymourCuts
