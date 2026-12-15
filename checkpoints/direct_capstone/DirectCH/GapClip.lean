import checkpoints.direct_capstone.DirectCH.HeadExit

/-! # The positive part of unused capacity is an ordinary cut maximum -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


/-- Relative and absolute bounds, imposed on the same family of cuts. -/
structure Limit (D : V → V → Prop) [DecidableRel D] (w v : V → ℝ) (c : ℝ) (x : V → ℝ) : Prop where
  pos : ∀ j, 0 < v j
  nn : 0 ≤ c
  ratio : ∀ i, ∀ S ⊆ outN D i, (∑ j ∈ S, v j) ≤ (1+c) * ∑ k ∈ reached D i S, w k
  loss : ∀ i, ∀ S ⊆ outN D i, (∑ j ∈ S, v j) ≤ (∑ k ∈ reached D i S, w k) + x i

theorem Limit.law (pw : ∀ i, 0 < w i) (L : Limit D w v c x) :
    ∃ h, Law D w v h ∧ ∀ i k, quote D h i k ≤ 1 + c := by
  obtain ⟨h,H⟩ := prices D (arrows D) (gaps D) L.pos (fun i => (pw i).le)
  have cp : 0 < 1 + c := add_pos_of_pos_of_nonneg one_pos L.nn
  have floor (i j) (ij : j ∈ outN D i) : 1 ≤ (1 + c) * h i j := by
    obtain ⟨S,sub,js,b⟩ := (H i).witness j (by rwa [arcs_row])
    rw [arcs_row] at sub
    have e := b S (Subset.refl _)
    rw [show S \ S = ∅ by simp,show SquareRate.cost D (gaps D) w i ∅ = 0 by
      simp [SquareRate.cost,targets],sub_zero,SquareRate.cost,reach_eq] at e
    have m := (L.ratio i S sub).trans (mul_le_mul_of_nonneg_left e cp.le)
    rw [← mul_assoc] at m
    apply le_of_mul_le_mul_right _ (sum_pos (s := S) (fun k _ => L.pos k) ⟨j,js⟩)
    simpa only [one_mul] using m
  have lo (i j) (ij : j ∈ outN D i) : 0 < h i j :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (floor i j ij)) cp.le
  refine ⟨h,⟨pw,L.pos,H,lo⟩,fun i k => ?_⟩
  rcases quote_cases D h i k with e|⟨j,hj,_,e⟩
  · exact e.trans_le cp.le
  rw [e,div_le_iff₀ (lo i j hj)]
  exact floor i j hj

private lemma take (l : Law D w v h) (i : V) :
    ∑ j ∈ outN D i, v j * min (h i j) 1 ≤
      ∑ k ∈ rowSet (gaps D) i, w k * min (quote D h i k) 1 := by
  have fee (j) (hj : j ∈ outN D i) :
      v j * min (h i j) 1 = v j * h i j * min (1 / h i j) 1 := by
    have p := l.pos i j hj
    rw [mul_assoc, mul_min_of_nonneg _ _ p.le, mul_one,
      mul_one_div_cancel p.ne', min_comm]
  have nn (k) : 0 ≤ quote D h i k := by
    rcases quote_cases D h i k with e|⟨j,hj,_,e⟩
    · exact e.ge
    rw [e]; exact one_div_nonneg.mpr (l.pos i j hj).le
  rw [sum_congr rfl fee]
  refine transfer (fun j hj => mul_nonneg (l.pv j).le (l.pos i j hj).le)
    (fun k _ => (l.pw k).le)
    (fun j hj => le_min (one_div_nonneg.mpr (l.pos i j hj).le) zero_le_one)
    (fun k _ => le_min (nn k) zero_le_one) ?_
  intro S sub
  have e := l.front i
  rw [arcs_row] at e
  apply (e.dominated l.pv (cost_submodular D _ (fun j => (l.pw j).le) i) sub).trans
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => (l.pw k).le)
  intro k hk
  obtain ⟨g,j,hj,jk⟩ := mem_targets.mp hk
  exact mem_filter.mpr ⟨row_mem.mpr g,j,hj,min_le_min (low_quote (sub hj) jk) le_rfl⟩

theorem Limit.retained (L : Limit D w v c x) (l : Law D w v h) (i : V) :
    (∑ j ∈ outN D i, v j) ≤ (∑ k ∈ rowSet (gaps D) i, w k * min (quote D h i k) 1) + x i := by
  let S := (outN D i).filter fun j => h i j < 1
  have row := l.front i
  rw [arcs_row] at row
  have tight := row.suffix l.pv (by simp [SquareRate.cost,targets])
    (cost_submodular D _ (fun j => (l.pw j).le) i) 1
  dsimp only at tight
  rw [SquareRate.cost,reach_eq] at tight
  have used := L.loss i S (filter_subset _ _)
  rw [← tight] at used
  have delta : (∑ j ∈ outN D i, v j) - (∑ j ∈ outN D i, v j * min (h i j) 1) =
      (∑ j ∈ S, v j) - ∑ j ∈ S, v j * h i j := by
    rw [← sum_sub_distrib,← sum_sub_distrib]
    unfold S
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split
    next a => rw [min_eq_left a.le]
    next a => rw [min_eq_right (le_of_not_gt a),mul_one,sub_self]
  have eq : (∑ j ∈ S, v j) - ∑ j ∈ S, v j * h i j ≤ x i := by
    apply sub_le_iff_le_add'.mpr
    exact used
  linarith only [delta,eq,take l i]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall
