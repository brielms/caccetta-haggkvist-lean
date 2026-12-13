import checkpoints.direct_capstone.DirectCH.CrossBandCheck

/-! # Neither the linear nor the product links suffice for arbitrary weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate.Twenty
open Finset PathPrune CrossCut
noncomputable section
open scoped Classical

private abbrev Vertex := Fin 20

def w (i : Vertex) : ℝ := units i
def h (i j : Vertex) : ℝ := left i j / (40000 : ℝ)
def g (l k : Vertex) : ℝ := right l k / (40000 : ℝ)

theorem positive (i : Vertex) : 0 < w i := Nat.cast_pos.mpr (bills i).1

theorem equal_load (i : Vertex) : allowance edge 3 w i = (load i : ℝ) := by
  have ho : (∑ j ∈ outN edge i, w j) = (load i : ℝ) := by simp [w, load]
  have hi : (∑ k ∈ inN edge i, w k) = (load i : ℝ) := by
    rw [← (bills i).2.2.1]
    simp [w]
  rw [allowance, ho, hi]
  push_cast
  ring

theorem live (i : Vertex) : 0 < allowance edge 3 w i := by
  rw [equal_load]
  exact Nat.cast_pos.mpr (bills i).2.1

private lemma in_targets (i : Vertex) {T : Finset Vertex} (sub : T ⊆ outN edge i) :
    reach i T ⊆ targets (hasWalk edge 1) (band edge 3 1) i T := by
  intro k hk
  obtain ⟨off, j, jt, jk⟩ := (mem_filter.mp hk).2
  have ij := mem_outN.mp (sub jt)
  have path : hasWalk edge 2 i k := ⟨j, ij, k, jk, rfl⟩
  have back : hasWalk edge 2 k i := by
    obtain e | ⟨t, lt, walk⟩ := complete k i
    · exact (off e).elim
    have et : t = 2 := by
      by_contra no
      exact free (2 + t) (by omega) (by omega) i (hasWalk_append path walk)
    exact et ▸ walk
  exact mem_targets.mpr ⟨in_band free (by decide) path back, j, jt, k, jk, rfl⟩

theorem strict_first (i : Vertex) (T : Finset Vertex) (sub : T ⊆ outN edge i)
    (ne : T.Nonempty) :
    w i + 2 * (∑ j ∈ T, w j) < 3 * cost (hasWalk edge 1) (band edge 3 1) w i T := by
  have le := sum_le_sum_of_subset_of_nonneg (f := w) (in_targets i sub) (fun j _ _ => (positive j).le)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left le (by norm_num : (0 : ℝ) ≤ 3))
  unfold w
  exact_mod_cast cuts i T (mem_powerset.mpr sub) ne

theorem first : FirstBand edge w := fun i T sub ne => (strict_first i T sub ne).le

theorem under : UnderBudget edge w h g := by
  refine ⟨fun i j => by unfold h; positivity, fun l k => by unfold g; positivity, ?_, ?_⟩
  · intro i
    simp only [equal_load, w, h, ← mul_div_assoc, ← sum_div]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 40000), mul_comm (load i : ℝ)]
    exact_mod_cast (bills i).2.2.2.1
  intro i
  simp only [equal_load, w, g, ← mul_div_assoc, ← sum_div]
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 40000), mul_comm (load i : ℝ)]
  exact_mod_cast (bills i).2.2.2.2.1

theorem linear : LinearLink edge w h g := by
  constructor
  · intro i j ij
    have o : (∑ k ∈ outN edge i, w k) = (load i : ℝ) := by simp [load, w]
    have lp : 0 < (load i : ℝ) := Nat.cast_pos.mpr (bills i).2.1
    have hi : (40000 : ℝ) * (2 * load i + units i) < 3 * load i * left i j := by
      exact_mod_cast (bills i).2.2.2.2.2 j ij
    rw [o, w, h]
    field_simp
    linarith only [hi]
  intro i j k l ij jk kl li
  have hi : (80000 : ℝ) < left i j + (right l k : ℝ) := by
    exact_mod_cast (squares i j ij k jk l kl li).1
  unfold h g
  linarith only [hi]

theorem product : ProductLink edge h g := by
  intro i j k l ij jk kl li
  have hi : (40000 : ℝ) * 40000 < (left i j : ℝ) * right l k := by
    exact_mod_cast (squares i j ij k jk l kl li).2
  unfold h g
  linarith only [hi]

theorem not_collision : ¬ CollisionAt edge w := fun test => test h g under linear product

theorem not_through {n : ℕ} (hn : 20 ≤ n) : ¬ CollisionThrough n :=
  fun test => not_collision (test 20 (by decide) hn edge free complete w positive live first)

end
end LeanCH.DirectCapstone.SquareRate.Twenty
