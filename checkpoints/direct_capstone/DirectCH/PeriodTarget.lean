import checkpoints.direct_capstone.DirectCH.PeriodCounts

/-! # The exact obstruction to stationary Target C and its flow hypotheses -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PeriodFour
open Finset
open scoped Classical
noncomputable section

open ResidualFlow

variable {t : ℕ}

/-- Per-vertex weights before normalization. -/
def weight (t : ℕ) (i : Fin 4) : ℝ :=
  784*(t : ℝ)^3 + if i = 0 then 784*(t : ℝ)^2 + 279*t + 42
    else if i = 1 then 840*(t : ℝ)^2 + 337*t + 56
    else if i = 2 then 784*(t : ℝ)^2 + 307*t + 56
    else 728*(t : ℝ)^2 + 253*t + 42

theorem weight_pos (t : ℕ) (i : Fin 4) : 0 < weight t i := by
  unfold weight
  split_ifs <;> positivity

def scale (t : ℕ) : ℝ := ∑ x : Vertex t, weight t (kind x)

lemma scale_pos (t : ℕ) : 0 < scale t := by
  have ne : Nonempty (Vertex t) := Fintype.card_pos_iff.mp (by rw [order]; omega)
  exact sum_pos (fun _ _ => weight_pos _ _) univ_nonempty

def law (t : ℕ) (x : Vertex t) : ℝ := weight t (kind x) / scale t

theorem incoming (x : Vertex t) :
    (∑ y ∈ inN (graph t) x, weight t (kind y)) =
      ((28*t+8 : ℕ) : ℝ) * weight t (kind x) := by
  rw [weight_in]
  generalize kind x = i
  fin_cases i <;> norm_num [period, sizeSum, width, inner, shift, weight] <;> ring

theorem stationary (t : ℕ) : IsStationary (graph t) (28*t+8) (law t) := by
  refine ⟨fun x => (div_pos (weight_pos t (kind x)) (scale_pos t)).le,?_,?_⟩
  · unfold law
    rw [← sum_div,← scale,div_self (scale_pos t).ne']
  intro x
  unfold law
  rw [← sum_div,incoming,mul_div_assoc]

def deficit (t : ℕ) : ℝ :=
  2 * (784*(t : ℝ)^3 - 392*(t : ℝ)^2 - 687*t - 147)

lemma deficit_pos (ht : 2 ≤ t) : 0 < deficit t := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  unfold deficit
  push_cast
  ring_nf
  positivity

lemma exact_period (t : ℕ) :
    period (sizeSum (fun i => weight t i * excess i)) = -deficit t := by
  norm_num [period, sizeSum, width, weight, excess, deficit]
  ring

theorem shortfall (t : ℕ) :
    (∑ x : Vertex t, law t x *
      (((inN (graph t) x).card : ℝ) + (ResidualFlow.secondOutN (graph t) x).card)) -
      2 * ((28*t+8 : ℕ) : ℝ) ≤
    -(((3*t+1 : ℕ) : ℝ) * deficit t) / scale t := by
  have local_le (x : Vertex t) (_ : x ∈ univ) :
      law t x * (((inN (graph t) x).card : ℝ) +
        (ResidualFlow.secondOutN (graph t) x).card) -
      law t x * (2 * ((28*t+8 : ℕ) : ℝ)) ≤
        weight t (kind x) * excess (kind x) / scale t := by
    rw [← mul_sub,← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (local_upper x) ((stationary t).1 x)
  have le := sum_le_sum local_le
  rw [sum_sub_distrib,← sum_mul,(stationary t).2.1,one_mul,← sum_div,
      sum_by_type t (fun i => weight t i * excess i),exact_period,mul_neg] at le
  exact le

theorem not_target (ht : 2 ≤ t) : ¬TargetC (graph t) (28*t+8) (law t) := by
  intro ok
  have hp := deficit_pos ht
  have neg : -(((3*t+1 : ℕ) : ℝ) * deficit t) / scale t < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (scale_pos t)
  exact (sub_nonneg.mpr ok).not_gt ((shortfall t).trans_lt neg)

/-- The four supplies would all force the same false inequality. -/
theorem no_flows (ht : 2 ≤ t) :
    (¬BwdTriOnlyFeasible (graph t) (law t)) ∧
    (¬ResBwdTriFeasible (graph t) (28*t+8) (law t)) ∧
    (∀ c : ℝ, ¬MFTC (graph t) (28*t+8) c (law t)) ∧
    ¬MFTC2 (graph t) (law t) := by
  have hf2 : IsQFree (graph t) 2 := fun k lo hi => free t k lo (by omega)
  have reg := regular t
  have st := stationary t
  exact ⟨fun h => not_target ht (targetC_of_bwdTriOnlyFeasible reg st h),
    fun h => not_target ht (targetC_of_resBwdTriFeasible (by omega) hf2 reg st h),
    fun _ h => not_target ht (targetC_of_mfTC reg st h),
    fun h => not_target ht (targetC_of_mfTC2 reg st h)⟩

end
end LeanCH.DirectCapstone.PeriodFour
