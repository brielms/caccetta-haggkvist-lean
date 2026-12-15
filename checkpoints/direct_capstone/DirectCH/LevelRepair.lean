import checkpoints.direct_capstone.DirectCH.LevelFour
import checkpoints.direct_capstone.DirectCH.PeriodTarget

/-! # The new stationary test succeeds on the entire Target C obstruction -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.StationaryLevel
open Finset
open scoped Classical
noncomputable section

open PeriodFour

private lemma period_vote (t : ℕ) :
    ∃ m : ℝ, vote m (weight t 0) + vote m (weight t 2) = 2 ∧
      0 ≤ period (sizeSum (fun i => vote m (weight t i) * excess i)) := by
  let m := (8 * weight t 0 + 7 * weight t 1 + 6 * weight t 2 + 7 * weight t 3) / 28
  have pm : 0 < m := by
    unfold m
    have p := weight_pos t 0
    have q := weight_pos t 1
    have r := weight_pos t 2
    have s := weight_pos t 3
    positivity
  have result := four_types (a := 8) (b := 7) (c := 6) (d := 7) (x := 28 * t)
    (u := weight t 0) (v := weight t 1) (y := weight t 2) (z := weight t 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) pm
    (by unfold m; ring) (by norm_num [m,weight]; ring) (by norm_num [m,weight]; ring)
    (by norm_num [m,weight]; ring) (by norm_num [m,weight]; ring)
  refine ⟨m,result.1,?_⟩
  norm_num [period,sizeSum,width,excess]
  linarith only [result.2.2]

private lemma occurs (t : ℕ) (c : Fin 4) : ∃ i : Vertex t, kind i = c := by
  let i : Slot t := ⟨c.val,by omega⟩
  refine ⟨⟨i,⟨0,lt_of_le_of_lt (Nat.zero_le _) (widths _)⟩⟩,?_⟩
  exact Fin.ext (Nat.mod_eq_of_lt c.isLt)

theorem pays_period (t : ℕ) :
    Pays (law t) (surplus (graph t) (28 * t + 8)) := by
  obtain ⟨m,split,bound⟩ := period_vote t
  let g : Vertex t → ℝ := fun i => vote m (weight t (kind i))
  have nz : ∃ i, 0 < g i := by
    obtain ⟨i,hi⟩ := occurs t 0
    obtain ⟨j,hj⟩ := occurs t 2
    by_contra! bad
    have a := bad i
    have b := bad j
    unfold g at a b
    rw [hi] at a
    rw [hj] at b
    linarith only [split,a,b]
  refine of_transform (g := g) (fun _ => vote_nn _ _) nz (fun i j le => ?_) ?_
  · exact vote_mono ((div_le_div_iff_of_pos_right (scale_pos t)).mp le)
  have eq (x : Vertex t) : surplus (graph t) (28 * t + 8) x = excess (kind x) :=
    local_exact x
  simp_rw [eq]
  unfold g
  rw [sum_by_type t (fun i => vote m (weight t i) * excess i)]
  exact mul_nonneg (Nat.cast_nonneg _) bound

/-- A strict separation on the same law, graph and degree. -/
theorem strict_repair {t : ℕ} (ht : 2 ≤ t) :
    (¬ResidualFlow.TargetC (graph t) (28 * t + 8) (law t)) ∧
      Pays (law t) (surplus (graph t) (28 * t + 8)) :=
  ⟨not_target ht,pays_period t⟩

end
end LeanCH.DirectCapstone.StationaryLevel
