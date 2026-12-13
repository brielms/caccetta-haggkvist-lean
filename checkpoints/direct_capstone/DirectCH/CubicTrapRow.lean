import checkpoints.direct_capstone.DirectCH.CubicTrapBase

/-! # A selected successor cannot escape its parent set -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

namespace Trap

lemma escape (F : Frame D w b δ d) (sel : Selected F T)
    {i j k : V} (hj : j ∈ T i) (e : D j k) (out : k ∉ T i) :
    k ∈ extSet D T i := by
  by_cases ik : k ∈ outN D i
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ik, out⟩)
  have ij := mem_outN.mp (sel.sub i hj)
  refine mem_union_right _ (reach_mem.mpr ⟨mem_gaps.mpr
    ⟨?_, fun h => ik (mem_outN.mpr h), isQFree_no_tri le_rfl F.free ij e⟩, j, hj, e⟩)
  intro eq
  subst k
  exact isQFree_asym (by decide) F.free ij e

lemma rate (F : Frame D w b δ d) {i : V} {U : Finset V} (su : U ⊆ outN D i) :
    (1 - b) * mass w U ≤ mass w (reached D i U) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [mass, reached]
  obtain ⟨j, hj, low⟩ := Cost.child_row F.free F.nn
    (by linarith only [F.blo] : 0 ≤ b) (by linarith only [F.bhi]) F.root.ge U ne
  have l := leave_mass F.free F.nn su hj
  have reg := (F.reg j).trans (F.reg i).symm
  unfold mass at reg ⊢
  linarith only [l, reg, low, mul_nonneg (by linarith only [F.blo] : 0 ≤ b) (F.nn j)]

lemma reach_sub {i : V} {U S : Finset V} (sub : U ⊆ S) :
    reached D i U ⊆ reached D i S := by
  intro k hk
  obtain ⟨g, j, hj, e⟩ := reach_mem.mp hk
  exact reach_mem.mpr ⟨g, j, sub hj, e⟩

lemma outer (F : Frame D w b δ d) (sel : Selected F T) (i : V) :
    d - b * mass w (T i) ≤ mass w (extSet D T i) := by
  have dis : Disjoint (outN D i \ T i) (reached D i (T i)) := by
    refine disjoint_left.mpr fun j h hj => ?_
    exact (mem_gaps.mp (reach_mem.mp hj).1).2.1 (mem_outN.mp (mem_sdiff.mp h).1)
  have low := rate F (sel.sub i)
  have reg := F.reg i
  unfold mass at *
  rw [extSet, sum_union dis]
  linarith only [low, reg, sum_sdiff (f := w) (sel.sub i)]

lemma intern (F : Frame D w b δ d) (sel : Selected F T)
    {i j : V}
    (good : mass w (extSet D T i \ outN D j) ≤ δ ^ 2) :
    mass w (outN D j ∩ T i) ≤ b * mass w (T i) + δ ^ 2 := by
  have dis : Disjoint (outN D j ∩ T i) (extSet D T i ∩ outN D j) := by
    apply disjoint_left.mpr
    intro k hk he
    have kt := (mem_inter.mp hk).2
    rcases mem_union.mp (mem_inter.mp he).1 with a|a
    · exact (mem_sdiff.mp a).2 kt
    exact (mem_gaps.mp (reach_mem.mp a).1).2.1 (mem_outN.mp (sel.sub i kt))
  have both := total_pair F dis inter_subset_left inter_subset_right
  have low := outer F sel i
  have reg := F.reg j
  unfold mass at *
  linarith only [low, reg, good, both, sum_inter_add_sum_sdiff (extSet D T i) (outN D j) w]

private lemma growth (F : Frame D w b δ d) (sel : Selected F T)
    {j : V} {B R : Finset V} (ne : B.Nonempty)
    (sub : B ⊆ T j) (dis : Disjoint B R)
    (hide : ∀ k ∈ B, ∀ m ∈ R, ¬ D k m) :
    mass w (outN D j ∩ R) ≤ (1 - b) * (mass w (T j) - mass w B) + δ ^ 6 := by
  obtain ⟨k, hk, low⟩ := Cost.child_row F.free F.nn
    (by linarith only [F.blo] : 0 ≤ b) (by linarith only [F.bhi]) F.root.ge B ne
  have full : Disjoint (outN D j) (reached D j (T j)) :=
    disjoint_left.mpr fun m h h' =>
      (mem_gaps.mp (reach_mem.mp h').1).2.1 (mem_outN.mp h)
  have inside : outN D k \ B ⊆ outN D j ∪ reached D j (T j) := by
    intro m hm
    obtain ⟨e, _⟩ := mem_sdiff.mp hm
    by_cases mt : m ∈ T j
    · exact mem_union_left _ (sel.sub j mt)
    rcases mem_union.mp (escape F sel (sub hk) (mem_outN.mp e) mt) with a | a
    · exact mem_union_left _ (mem_sdiff.mp a).1
    exact mem_union_right _ a
  have a : Disjoint B (outN D k \ B) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have c : Disjoint (B ∪ (outN D k \ B)) (outN D j ∩ R) := by
    apply disjoint_left.mpr
    intro m hm mm
    have mr := (mem_inter.mp mm).2
    rcases mem_union.mp hm with e|e
    · exact disjoint_left.mp dis e mr
    exact hide k hk m mr (mem_outN.mp (mem_sdiff.mp e).1)
  have both := total_pair F c (union_subset ((sub.trans (sel.sub j)).trans
    subset_union_left) inside)
    (inter_subset_left.trans subset_union_left)
  have ub := sel.upper j
  have reg := (F.reg j).trans (F.reg k).symm
  unfold mass at *
  rw [sum_union a, sum_union full] at both
  linarith only [both, reg, ub, low, sum_inter_add_sum_sdiff (outN D k) B w,
    mul_nonneg (by linarith only [F.blo] : 0 ≤ b) (F.nn k)]

/-- Only exceptional exterior columns can belong to a child selection. -/
lemma boundary (F : Frame D w b δ d) (sel : Selected F T) (area : Area F T)
    {i j : V} (big : δ ≤ mass w (T i)) (hj : j ∈ T i) :
    mass w (T j \ T i) ≤ δ ^ 2 := by
  let B := (T j \ T i).filter fun k => mass w (T i \ inN D k) ≤ δ ^ 2
  let R := (extSet D T i).filter fun k => δ ^ 2 < mass w (T i \ inN D k)
  have cost : (∑ k ∈ extSet D T i, w k * mass w (T i \ inN D k)) ≤ 10 * δ ^ 6 := by
    unfold mass
    rw [reverse_missing]
    exact area i
  have small : mass w R ≤ δ ^ 2 := threshold_bound F.dp F.small F.nn _ _
    (fun k => nm F _) cost
  have cover : T j \ T i ⊆ B ∪ R := by
    intro k hk
    by_cases h : mass w (T i \ inN D k) ≤ δ ^ 2
    · exact mem_union_left _ (mem_filter.mpr ⟨hk, h⟩)
    obtain ⟨kj, ki⟩ := mem_sdiff.mp hk
    exact mem_union_right _ (mem_filter.mpr
      ⟨escape F sel hj (mem_outN.mp (sel.sub j kj)) ki, lt_of_not_ge h⟩)
  rcases B.eq_empty_or_nonempty with h | h
  · rw [h, empty_union] at cover
    exact (inc F cover).trans small
  have sub : B ⊆ T j := (filter_subset _ _).trans sdiff_subset
  have dis : Disjoint B (T i) :=
    disjoint_left.mpr fun _ hk => (mem_sdiff.mp (mem_filter.mp hk).1).2
  have bd := growth F sel h sub dis (fun k hk =>
    ext_no_return F sel big (mem_filter.mp hk).2)
  have split : mass w (T j) ≤ mass w (outN D j ∩ T i) + mass w (T j \ T i) := by
    apply split_le F
    intro k hk
    by_cases hi : k ∈ T i
    · exact mem_union_left _ (mem_inter.mpr ⟨sel.sub j hk, hi⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hk, hi⟩)
  have s := split_le F cover
  have bound : mass w (T j) - mass w B ≤ mass w (outN D j ∩ T i) + δ ^ 2 := by
    linarith only [s, split, small]
  have low : 3 / 10 * δ ≤ mass w (outN D j ∩ T i) := by
    linarith only [internal_floor F sel hj, tap F, F.dp,
      mul_le_mul_of_nonneg_left F.small F.dp.le,
      mul_le_mul F.blo big F.dp.le (by linarith only [F.blo])]
  have t : 1 - b ≤ 7 / 10 := by linarith only [F.blo]
  have max := mul_le_mul t bound (sub_nonneg.mpr (inc F sub)) (by norm_num)
  linarith only [bd, max, low, tap F, F.dp, mul_le_mul_of_nonneg_left F.small F.dp.le]

end Trap

end
end LeanCH.DirectCapstone.PathPrune.Separation
