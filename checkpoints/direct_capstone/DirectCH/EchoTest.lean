import checkpoints.direct_capstone.DirectCH.EchoMass

/-! # Testing the gap prices against arbitrary functions on one row -/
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

theorem quote_test (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i)
    (H : SquareRate.Prices D (arrows D) (gaps D) v w h)
    (pos : ∀ i, ∀ j ∈ outN D i, 0 < h i j)
    (i : V) (f g : V → ℝ)
    (cmp : ∀ j ∈ outN D i, ∀ k ∈ rowSet (gaps D) i, D j k → f k ≤ g j) :
    (∑ k ∈ rowSet (gaps D) i, w k * (quote D h i k * f k)) ≤
      ∑ j ∈ outN D i, v j * g j := by
  have live : (univ : Finset V).Nonempty := ⟨i,mem_univ _⟩
  obtain ⟨x,_,hi⟩ := exists_max_image univ f live
  obtain ⟨y,_,lo⟩ := exists_max_image univ g live
  let M := max (f x) (g y)
  let u j := 1 / h i j * (M - g j)
  have un (j) (hj : j ∈ outN D i) : 0 ≤ u j :=
    mul_nonneg (one_div_nonneg.mpr (pos i j hj).le)
      (sub_nonneg.mpr ((lo j (mem_univ _)).trans (le_max_right _ _)))
  have nn (k) : 0 ≤ quote D h i k := by
    rcases quote_cases D h i k with e | ⟨j,hj,_,e⟩
    · exact e.ge
    rw [e]
    exact one_div_nonneg.mpr (pos i j hj).le
  have mx (k) : 0 ≤ M - f k := sub_nonneg.mpr
    ((hi k (mem_univ _)).trans (le_max_left _ _))
  have tr : (∑ j ∈ outN D i, v j * h i j * u j) ≤
      ∑ k ∈ rowSet (gaps D) i, w k * (quote D h i k * (M - f k)) := by
    refine transfer (fun j _ => mul_nonneg (pv j).le ((H i).nn j)) (fun k _ => (pw k).le)
      un (fun k _ => mul_nonneg (nn k) (mx k)) ?_
    intro S hs
    rw [← arcs_row] at hs
    apply ((H i).dominated pv (SquareRate.cost_submodular D _ (fun k => (pw k).le) i) hs).trans
    apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => (pw k).le)
    intro k hk
    obtain ⟨a,j,hj,jk⟩ := mem_targets.mp hk
    have ij := mem_outN.mpr (mem_arrows.mp (row_mem.mp (hs hj)))
    exact mem_filter.mpr ⟨row_mem.mpr a,j,hj,mul_le_mul (low_quote ij jk)
      (sub_le_sub_left (cmp j ij k (row_mem.mpr a) jk) _)
      (sub_nonneg.mpr ((lo j (mem_univ _)).trans (le_max_right _ _))) (nn k)⟩
  have eq : (∑ j ∈ outN D i, v j * h i j * u j) =
      ∑ j ∈ outN D i, v j * (M - g j) := by
    refine sum_congr rfl fun j hj => ?_
    have p := pos i j hj
    unfold u
    field_simp
  rw [eq] at tr
  simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul] at tr ⊢
  have con := congrArg (fun z => z * M) (quote_mass pw pv H pos i)
  linarith only [tr,con]

end
end LeanCH.DirectCapstone.DiagonalRepair
