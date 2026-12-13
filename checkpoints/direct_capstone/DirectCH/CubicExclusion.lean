import checkpoints.direct_capstone.DirectCH.CubicLevels
import checkpoints.direct_capstone.DirectCH.CubicArea
import checkpoints.direct_capstone.DirectCH.CubicPivot
import checkpoints.direct_capstone.DirectCH.CubicTrap
import checkpoints.direct_capstone.DirectCH.CubicPrice
import checkpoints.direct_capstone.DirectCH.CubicDegree
import checkpoints.direct_capstone.DirectCH.CubicWeighted

/-! # A uniform exclusion near the root of the path cubic -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset Cost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

/-- The small parameter depends only on the number of levels and
the final threshold. It is uniform in the graph, prices and order. -/
private theorem climb (n : ℕ) (y : ℝ) (hy : 0 < y) (top : y ≤ 1 / 1000000000000) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (T : V → Finset V)
      (b δ d : ℝ) (F : Frame D w b δ d), δ ≤ c → Tests F T → Traps F T → Pivot F T →
      (n : ℝ) / 100000 ≤ mass w (bottom w T y) := by
  induction n generalizing y with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro V _ _ D _ w T b δ d F _ _ _ _
    simpa only [Nat.cast_zero, zero_div] using mass_nn F (bottom w T y)
  | succ n ih =>
    let x := y / 100000000
    have hx : 0 < x := by unfold x; positivity
    have up : x ≤ 1 / 1000000000000 := by unfold x; linarith
    obtain ⟨c, cp, level⟩ := ih x hx up
    refine ⟨min c (x / 100000000), lt_min cp (by positivity), ?_⟩
    intro V _ _ D _ w T b δ d F dc t tr p
    have u := level V D w T b δ d F (le_min_iff.mp dc).1 t tr p
    have v := gain F t tr p hx up (show x ≤ y / 100000000 from le_rfl) (le_min_iff.mp dc).2
    rw [Nat.cast_succ]
    linarith only [u, v]

/-- A sequence with vanishing atoms and regular outgoing mass
converging to the cubic bound would require a set of mass above one. -/
theorem exclusion :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000000 ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
        (w : V → ℝ) (b d : ℝ), ¬ Frame D w b δ d := by
  obtain ⟨c, cp, level⟩ := climb 100001 (1 / 1000000000000) (by norm_num) le_rfl
  refine ⟨min c (1 / 1000000), lt_min cp (by norm_num), min_le_right _ _, ?_⟩
  intro V _ _ D _ w b d F
  obtain ⟨T, sel, t⟩ := prices F
  have a := area F sel
  have excessive := level V D w T _ _ _ F (min_le_left _ _) t (traps F sel a) (pivot F sel a)
  have bad := excessive.trans (mass_le F _)
  norm_num at bad

theorem root_exists :
    ∃ b : ℝ, 342 / 1000 ≤ b ∧ b ≤ 343 / 1000 ∧ cubic b = 0 := by
  have cont : Continuous cubic := by unfold cubic; fun_prop
  obtain ⟨b, ⟨lo, hi⟩, e⟩ := intermediate_value_Icc
    (show (342 / 1000 : ℝ) ≤ 343 / 1000 by norm_num) cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (cubic (342 / 1000)) (cubic (343 / 1000)) by
      constructor <;> norm_num [cubic])
  exact ⟨b, lo, hi, e⟩

/-- A uniform positive improvement over the cubic, with order minus one. -/
theorem strict_degree :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 → cubic b = 0 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
        [DecidableRel D] (r : ℕ), IsQFree D 3 → (∀ i, r ≤ (outN D i).card) →
          (r : ℝ) ≤ (b - η) * ((Fintype.card V : ℝ) - 1) :=
  degree_gap exclusion

/-- The same improvement for the literal cycle conclusion. -/
theorem strict_cycle :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 → cubic b = 0 →
      ∀ {G : CH.Digraph} {n r : ℕ}, 0 < n → 0 < r → CH.Loopless G n →
        CH.MinOutdegreeAtLeast G n r → (b - η) * ((n : ℝ) - 1) < r →
        CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_cycle_gap exclusion

/-- The improved coefficient applies to arbitrary nonnegative vertex weights. -/
theorem strict_weighted :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 → cubic b = 0 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
        [DecidableRel D] (w : V → ℝ), IsQFree D 3 → (∀ i, 0 ≤ w i) →
        ∃ i, (∑ j ∈ outN D i, w j) ≤ (b - η) * ((∑ j, w j) - w i) :=
  weighted_gap exclusion

end
end LeanCH.DirectCapstone.PathPrune.Separation
