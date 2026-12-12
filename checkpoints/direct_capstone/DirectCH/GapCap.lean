import checkpoints.direct_capstone.DirectCH.GapOpposite

/-! # Comparing the two bounds on the total weight

The reverse path calculation bounds the excess outdegree in terms
of the gap mass. Substituting in the forward inequality gives a cap
on the total weight. The same forward inequality and the count of
all ordered pairs give the incompatible lower bound for small costs.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h z p : V → ℝ}

variable {a g t : ℝ}

def capMass (a g : ℝ) : ℝ := g * (2 - 3 * a + 3 * a ^ 2 + a * g) / (2 * (1 - a))

def clears (a g : ℝ) : Prop :=
  1 ≤ a * capMass a g ∧
  1 < (a * capMass a g - 1) ^ 2 + a * (1 - a) * (2 - a) * g

theorem clears.mono (ok : clears a g) (ha : 0 < a) (lt : a < 1) (ng : 0 ≤ g)
    (le : g ≤ t) : clears a t := by
  have pos : 0 < 2 - 3 * a + 3 * a ^ 2 := by
    nlinarith only [sq_nonneg (2 * a - 1)]
  have bound : capMass a g ≤ capMass a t := by
    apply div_le_div_of_nonneg_right _ (by linarith only [lt])
    exact mul_le_mul le (by linarith only [mul_le_mul_of_nonneg_left le ha.le])
      (add_nonneg pos.le (mul_nonneg ha.le ng)) (ng.trans le)
  have mono := mul_le_mul_of_nonneg_left bound ha.le
  refine ⟨ok.1.trans mono, ok.2.trans_le (add_le_add ?_ ?_)⟩
  · exact pow_le_pow_left₀ (sub_nonneg.mpr ok.1) (by linarith only [mono]) _
  exact mul_le_mul_of_nonneg_left le (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr lt.le))
    (by linarith only [lt]))

private lemma compare {W d : ℝ} (ha : 0 < a) (lt : a < 1)
    (lo : 1 ≤ a * W)
    (front : 2 * W ≤ (1 + (1 - a) ^ 2) * g + 2 * a * d)
    (back : 2 * (d - W) ≤ (2 * a - 1) * g + g ^ 2)
    (pairs : 2 * d + g < W ^ 2) :
    clears a g := by
  have cap : W ≤ capMass a g := by
    unfold capMass
    rw [le_div_iff₀ (by linarith only [lt] : 0 < 2 * (1 - a))]
    linarith only [front, mul_le_mul_of_nonneg_left back ha.le]
  have order := mul_le_mul_of_nonneg_left cap ha.le
  have other : 1 < (a * W - 1) ^ 2 + a * (1 - a) * (2 - a) * g := by
    linarith only [mul_le_mul_of_nonneg_left front ha.le,
      mul_lt_mul_of_pos_left pairs (sq_pos_of_pos ha)]
  refine ⟨lo.trans order, other.trans_le (add_le_add ?_ le_rfl)⟩
  exact pow_le_pow_left₀ (sub_nonneg.mpr lo) (by linarith only [order]) _

theorem Dual.clears_price [Nonempty V] (P : Dual D w h) (hf : IsQFree D 3)
    (paid : ∀ i, 0 < chargeAt D w i)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) :
    clears a (pairMass w (gaps D)) := by
  obtain ⟨i, low⟩ := weighted_cubic hf (fun k => (P.pos k).le) ha.le lt sg
  have f : Feasible D 1 w := ⟨fun j => (P.pos j).le, ⟨i, P.pos i⟩, fun j _ => P.floor j⟩
  have wp : 0 < ∑ i, w i ^ 2 := sum_pos (fun j _ => sq_pos_of_pos (P.pos j)) univ_nonempty
  have hn : 0 ≤ ∑ i, h i ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  refine compare ha lt ?_ (forward_bound hf f P.pos ha lt sg) ?_ ?_
  · linarith only [P.floor i, low, mul_pos ha (P.pos i)]
  · linarith only [P.reverse_bound hf ha lt sg paid, wp, hn]
  · linarith only [pair_square hf w, wp]

theorem clears.numeric (ok : clears (171351 / 500000) g) (ng : 0 ≤ g) :
    2384699 < 1000000 * g := by
  by_contra! small
  have x := ok.mono (by norm_num) (by norm_num) ng
    (show g ≤ 2384699 / 1000000 by linarith only [small])
  norm_num [clears, capMass] at x

end
end LeanCH.DirectCapstone.PathPrune.Cost
