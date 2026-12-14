import checkpoints.direct_capstone.DirectCH.DiagonalSigned

/-! # Conservation of the mixed prices on all reached nonedges -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

open Duplex
variable {v : V → ℝ} {h : V → V → ℝ}

/-- The reciprocal of the cheapest first arc charges each reached
nonedge. Unreached nonedges have price zero. -/
theorem quote_mass (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j) (i : V) :
    (∑ k ∈ rowSet (gaps D) i, w k * quote D h i k) = ∑ j ∈ outN D i, v j := by
  let X := outN D i
  let Y := rowSet (gaps D) i
  let L := reached D i X
  have row := H i
  rw [arcs_row] at row
  have subm := SquareRate.cost_submodular D (gaps D) (fun j => (pw j).le) i
  have nn (k) : 0 ≤ quote D h i k := by
    rcases quote_cases D h i k with e | ⟨j,hj,_,e⟩
    · exact e.ge
    rw [e]
    exact one_div_nonneg.mpr (pos i j hj).le
  have full : (∑ j ∈ X, v j * h i j) = ∑ k ∈ L, w k := by
    rw [row.total,SquareRate.cost,reach_eq]
  have restrict_sum : (∑ k ∈ Y, w k * quote D h i k) = ∑ k ∈ L, w k * quote D h i k := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro k hk off
    rcases quote_cases D h i k with e | ⟨j,hj,jk,_⟩
    · rw [e,mul_zero]
    exact (off (reach_mem.mpr ⟨row_mem.mp hk,j,hj,jk⟩)).elim
  have eq : (∑ j ∈ X, v j * h i j * (1 / h i j)) = ∑ j ∈ X, v j := by
    refine sum_congr rfl fun j hj => ?_
    have a := pos i j hj
    field_simp
  change (∑ k ∈ Y, w k * quote D h i k) = ∑ j ∈ X, v j
  rw [restrict_sum,← eq]
  have an (j) (hj : j ∈ X) := mul_nonneg (pv j).le (pos i j hj).le
  have fn (j) (hj : j ∈ X) := one_div_nonneg.mpr (pos i j hj).le
  apply le_antisymm
  · refine transfer (fun k _ => (pw k).le) an (fun k _ => nn k) fn ?_
    intro S hs
    let B := X.filter fun j => ∃ k ∈ S, quote D h i k ≤ 1 / h i j
    change (∑ k ∈ S, w k) ≤ ∑ j ∈ B, v j * h i j
    rcases (X \ B).eq_empty_or_nonempty with e|ne
    · have be : B = X := Subset.antisymm (filter_subset _ _ : B ⊆ X) (sdiff_eq_empty_iff_subset.mp e)
      rw [be,full]
      exact sum_le_sum_of_subset_of_nonneg hs fun k _ _ => (pw k).le
    obtain ⟨a,ha,lo⟩ := exists_min_image (X \ B) (h i) ne
    let U := X.filter fun j => h i j < h i a
    have sub : U ⊆ B := by
      intro j hj
      by_contra off
      exact (mem_filter.mp hj).2.not_ge (lo j (mem_sdiff.mpr ⟨(mem_filter.mp hj).1,off⟩))
    have inc : S ⊆ reached D i U := by
      intro k hk
      have ax := (mem_sdiff.mp ha).1
      have big : 1 / h i a < quote D h i k := lt_of_not_ge fun u =>
        (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨ax,k,hk,u⟩)
      rcases quote_cases D h i k with e | ⟨j,hj,jk,e⟩
      · exact (big.not_ge (e.le.trans (fn a ax))).elim
      have small : h i j < h i a := lt_of_not_ge fun bad =>
        big.not_ge (e.le.trans (one_div_le_one_div_of_le (pos i a ax) bad))
      exact reach_mem.mpr ⟨(reach_mem.mp (hs hk)).1,j,mem_filter.mpr ⟨hj,small⟩,jk⟩
    have tight : (∑ j ∈ U, v j * h i j) = ∑ k ∈ reached D i U, w k := by
      have m := row.suffix pv (by simp [SquareRate.cost, targets]) subm (h i a)
      dsimp only at m
      rw [SquareRate.cost,reach_eq] at m
      exact m
    refine (sum_le_sum_of_subset_of_nonneg inc (fun k _ _ => (pw k).le)).trans ?_
    rw [← tight]
    exact sum_le_sum_of_subset_of_nonneg sub fun j hj _ => an j (mem_filter.mp hj).1
  refine transfer an (fun k _ => (pw k).le) fn (fun k _ => nn k) ?_
  intro S hs
  apply (row.dominated pv subm hs).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => (pw k).le)
  intro k hk
  obtain ⟨a,j,hj,jk⟩ := mem_targets.mp hk
  exact mem_filter.mpr ⟨reach_mem.mpr ⟨a,j,hs hj,jk⟩,j,hj,low_quote (hs hj) jk⟩

end
end LeanCH.DirectCapstone.DiagonalRepair
