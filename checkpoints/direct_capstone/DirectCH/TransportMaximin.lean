import checkpoints.direct_capstone.DirectCH.TransportRadius

/-! # One fixed endpoint distribution attaining the limiting value -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Joint
open Filter Topology
variable {I : Type*} [Fintype I] [Nonempty I]
    {P : (I → ℝ) → Prop} {x : ℕ → I → ℝ}

theorem Run.optimal_mix (U : Run P x) (cl : Closed P) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
      ∀ p, P p → radius P ≤ ∑ i, a i * p i := by
  let y (n : ℕ) (i : I) := x n i / total x n
  have inBox (n) : y n ∈ Set.Icc (0 : I → ℝ) 1 := by
    refine ⟨fun i => (div_pos (U.pos n i) (U.positive n)).le, fun i => ?_⟩
    exact (div_le_one (U.positive n)).mpr (single_le_sum (f := x n)
      (fun j _ => (U.pos n j).le) (mem_univ i))
  obtain ⟨a, ha, f, inc, lim⟩ := isCompact_Icc.tendsto_subseq inBox
  have at_i (i) : Tendsto (fun n => y (f n) i) atTop (𝓝 (a i)) :=
    (tendsto_pi_nhds.mp lim) i
  refine ⟨a, ha.1, ?_, ?_⟩
  · have sum : Tendsto (fun n => ∑ i, y (f n) i) atTop (𝓝 (∑ i, a i)) :=
      tendsto_finsetSum univ fun i _ => at_i i
    have eq (n) : (∑ i, y (f n) i) = 1 := by
      simp only [y, ← sum_div]
      exact div_self (U.positive _).ne'
    simp_rw [eq] at sum
    exact tendsto_nhds_unique sum tendsto_const_nhds
  intro p pp
  have le (n) : ratio x (f n) ≤ ∑ i, y (f n) i * p i := by
    simp only [ratio, y, div_mul_eq_mul_div, ← sum_div]
    exact div_le_div_of_nonneg_right (U.best _ _ pp) (U.positive _).le
  have bound : Tendsto (fun n => ∑ i, y (f n) i * p i) atTop (𝓝 (∑ i, a i * p i)) :=
    tendsto_finsetSum univ fun i _ => (at_i i).mul_const _
  exact le_of_tendsto_of_tendsto' ((U.limit cl).comp inc.tendsto_atTop) bound le

omit [Nonempty I] in
theorem mix_lower {c : ℝ} {a : I → ℝ} (non : (ceilings P).Nonempty)
    (nn : ∀ i, 0 ≤ a i) (one : ∑ i, a i = 1)
    (test : ∀ p, P p → c ≤ ∑ i, a i * p i) : c ≤ radius P := by
  apply le_csInf non
  rintro b ⟨p, pp, cap⟩
  have le := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (cap i) (nn i)
  rw [← sum_mul, one, one_mul] at le
  exact (test p pp).trans le

theorem Run.maximin (U : Run P x) (cl : Closed P) (c : ℝ) :
    c ≤ radius P ↔ ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
      ∀ p, P p → c ≤ ∑ i, a i * p i := by
  constructor
  · intro le
    obtain ⟨a, nn, one, opt⟩ := U.optimal_mix cl
    exact ⟨a, nn, one, fun p pp => le.trans (opt p pp)⟩
  rintro ⟨_, nn, one, test⟩
  exact mix_lower U.has_ceiling nn one test
end Joint

end
end LeanCH.DirectCapstone.SquareRate
