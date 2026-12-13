import checkpoints.direct_capstone.DirectCH.WheelScale

/-! # A growing packing of vertex-disjoint rims in any counterexample at three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

private lemma sufficient {n k d s : ℕ} (hk : 0 < k) (hd : 0 < d)
    (large : 2000 * k ^ 2 * d ^ 2 ≤ s) (lower : s * s ≤ n)
    (upper : n ≤ s * s + s + s) :
    (cost n k d (800 * k * d ^ 2) (4 * d * s))^2 +
      4 * d * cost n k d (800 * k * d ^ 2) (4 * d * s) < 2 * (n : ℝ) := by
  have big : 2000 * (k : ℝ)^2 * d^2 ≤ s := by exact_mod_cast large
  have kd : 1 ≤ (k : ℝ) * d := by exact_mod_cast (show 1 ≤ k * d from Nat.mul_pos hk hd)
  have dk : (d : ℝ) ≤ k * d := le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show 1 ≤ k from hk))
  have ks : (k : ℝ) * d ≤ (k : ℝ)^2 * d^2 := by rw [← mul_pow]; nlinarith only [kd]
  have sp : 20 ≤ (s : ℝ) := by linarith only [kd, ks, big]
  have ps : (0 : ℝ) < s := by linarith only [sp]
  have lo : (s : ℝ) * s ≤ n := by exact_mod_cast lower
  have hi : (n : ℝ) ≤ (s : ℝ) * s + s + s := by exact_mod_cast upper
  have tail : (n : ℝ) * d / (4 * d * s) ≤ 11 / 40 * (s : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have t : (n : ℝ) ≤ 11 / 10 * (s : ℝ)^2 := by
      nlinarith only [hi, mul_le_mul_of_nonneg_right sp ps.le]
    linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) d)]
  have mid : (k * (60 * (4 * (d : ℝ) * s) + 2 * d) + n * (d : ℝ) / (4 * d * s)) *
      (d / (800 * (k : ℝ) * d ^ 2)) ≤ 8 / 25 * (s : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have t : (k * (60 * (4 * (d : ℝ) * s) + 2 * d) + n * (d : ℝ) / (4 * d * s)) ≤
        256 * k * d * (s : ℝ) := by
      linarith only [tail, mul_le_mul_of_nonneg_right sp (show 0 ≤ (k : ℝ) * d by positivity),
        mul_le_mul_of_nonneg_right kd ps.le, ps]
    linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) d)]
  have bound : cost n k d (800 * k * d ^ 2) (4 * d * s) ≤ s := by
    unfold cost
    push_cast
    linarith only [big, mid, tail, ps]
  have pos : 0 ≤ cost n k d (800 * k * d ^ 2) (4 * d * s) := by unfold cost; positivity
  have strict : 4 * (d : ℝ) < s := by linarith only [big, dk, ks, kd]
  linarith only [pow_le_pow_left₀ pos bound 2, mul_le_mul_of_nonneg_left bound
    (show 0 ≤ 4 * (d : ℝ) by positivity), mul_lt_mul_of_pos_right strict ps, lo]

/-- A counterexample must contain k disjoint rims as soon as k and
the coloring exponent b fit the two stated bounds. -/
theorem many {k b : ℕ} (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (hk : 0 < k) (hb : 0 < b)
    (colors : Fintype.card V * k < 2 ^ b)
    (large : (2000 * k ^ 2 * (k * b) ^ 2) ^ 2 ≤ Fintype.card V) : Packed D k := by
  by_contra no
  let d := k * b
  let s := Nat.sqrt (Fintype.card V)
  have hd : 0 < d := Nat.mul_pos hk hb
  have big : 2000 * k ^ 2 * d ^ 2 ≤ s := Nat.le_sqrt.mpr (by simpa only [sq] using large)
  have sp : SparseRows D d := sparse hk (color_test hk colors) no
  have ld : d ≤ 800 * k * d ^ 2 := by
    calc
      d ≤ d ^ 2 := by nlinarith
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have ls : 800 * k * d ^ 2 ≤ s := by
    apply le_trans _ big
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have ord := ls.trans (Nat.le_mul_of_pos_left s (show 0 < 4 * d by positivity))
  have ll := hd.trans_le ld
  exact (sufficient hk hd big (Nat.sqrt_le _) (Nat.sqrt_le_add _)).not_ge
    (scales hf deg size sp no ll (ll.trans_le ord) ld (ld.trans ord) ord)

end
end LeanCH.DirectCapstone.Wheel

namespace LeanCH.DirectCapstone

/-- Literal CH at cutoff three for bounded rim packing, with an
explicit order bound depending on k and the binary size of n k. -/
theorem literal_CH3_of_few_disjoint_rims {G : CH.Digraph} {n r k b : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (hk : 0 < k) (hb : 0 < b) (colors : n * k < 2 ^ b)
    (large : (2000 * k ^ 2 * (k * b) ^ 2) ^ 2 ≤ n)
    (few : ¬ Wheel.Packed (chAdj G n) k) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  exact few (Wheel.many hf deg (by simpa only [Fintype.card_fin] using size) hk hb
    (by simpa only [Fintype.card_fin] using colors) (by simpa only [Fintype.card_fin] using large))

end LeanCH.DirectCapstone
