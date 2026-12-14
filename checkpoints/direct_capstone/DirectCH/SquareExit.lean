import checkpoints.direct_capstone.DirectCH.SquareMargins
import checkpoints.direct_capstone.DirectCH.CH3Capstone

/-! # Literal cycle theorem and the signed test at a least sharp failure -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone

theorem least_loss {n : ℕ} (O : LeastSharpWeightedCH3 n)
    {I : Type} [Fintype I] [DecidableEq I] {c : Fin n → I} (onto : Function.Surjective c)
    {K : I → I → ℝ} (lo : Lower O.adj c O.w K) :
    ∃ a, Dual K a ∧ energy K a < ∑ i, a i * loss O.adj c O.w K i := by
  have high (v) : (∑ u, O.w u) + 0 < 3 * outLoad O.adj O.w v + O.w v := by
    rw [O.hW, add_zero]
    exact O.hlam.trans_le (O.hdeg v)
  obtain ⟨a,d,h⟩ := excess O.hn O.hfree O.hw_pos onto lo high
  refine ⟨a,d,?_⟩
  simpa only [zero_mul,zero_sub,mul_neg,sum_neg_distrib,← sub_eq_add_neg,sub_neg] using h

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open Finset SquareLift

theorem literal_CH3_of_block_margin {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    {I : Type} [Fintype I] [DecidableEq I] {c : Fin n → I} (onto : Function.Surjective c)
    {K : I → I → ℝ} (lo : Lower (chAdj G n) c 1 K) (good : ∀ i j, i ≠ j → 0 ≤ K i j)
    {t : ℝ} (budget : ∀ i, loss (chAdj G n) c 1 K i ≤ t * mass c 1 i)
    (size : (n : ℝ) + t < 3 * r + 1) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ free deg
  obtain ⟨v,low⟩ := weighted_margin hn free (fun _ => one_pos) onto lo good budget
  simp only [outLoad,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at low
  have d : (r : ℝ) ≤ ((outN (chAdj G n) v).card : ℝ) := by exact_mod_cast deg v
  linarith only [low,size,d]

theorem literal_CH3_of_block_scores {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {I : Type} [Fintype I] [DecidableEq I] {c : Fin n → I} (onto : Function.Surjective c)
    (same : SquareLift.Uniform (chAdj G n) c 1) (cross : Across (chAdj G n) c 1) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  refine literal_CH3_of_block_margin hn hr hloop hmin onto same.lower
    (cross.good (fun _ => zero_le_one)) (t := 0) (fun i => by simp [loss]) ?_
  rw [add_zero]
  exact_mod_cast (show n < 3 * r + 1 by omega)

end LeanCH.DirectCapstone
