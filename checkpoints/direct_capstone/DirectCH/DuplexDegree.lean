import checkpoints.direct_capstone.DirectCH.DuplexCollision

/-! # An explicit improvement over the cubic for all orders and all weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


open Adaptive

/-- The explicit gain over every root in the original interval exceeds
four hundred-millionths. -/
theorem gain {b : ℝ} (hi : b ≤ 343 / 1000) (root : cubic b = 0) :
    34270185 / 100000000 + 4 / 100000000 < b := by
  let x : ℝ := 34270189 / 100000000
  have neg : cubic x < 0 := by norm_num [cubic, x]
  have pos : 0 < 2 * (x^2 + x*b + b^2) - 7 * (x+b) + 8 := by
    unfold x
    linarith only [hi,sq_nonneg b]
  by_contra! bad
  have ge : 0 ≤ x - b := by unfold x; linarith only [bad]
  unfold cubic at root neg
  linarith only [neg, root, mul_nonneg ge pos.le]

theorem order_bound : OrderBound goal := by
  intro U _ _ _ E _ r hf deg
  by_contra! bad
  obtain ⟨A, _, free, reg⟩ := CH3SmallR.exists_outReg_sub E hf deg
  obtain ⟨i, h⟩ := weighted_cubic free (w := fun _ => 1) (fun _ => zero_le_one)
    beta_pos.le beta_lt beta_cubic
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, reg] at h
  let n := (Fintype.card U : ℝ)
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  apply collision (D := A) (w := fun _ => 1 / n) (d := r / n)
  refine ⟨free, fun _ => one_div_pos.mpr np, ?_, ?_, ?_, ?_⟩
  · simp only [sum_const, nsmul_eq_mul, card_univ]
    change n * (1 / n) = 1
    field_simp
  · intro j
    simp only [mass, sum_const, nsmul_eq_mul, reg]
    ring
  · rw [div_le_iff₀ np]
    unfold n
    linarith only [h,beta_pos]
  exact (le_div_iff₀ np).mpr bad.le

theorem degree : Bound (34270185 / 100000000) := drop_root order_bound

theorem weighted [Nonempty V] (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) :
    ∃ i, (∑ j ∈ outN D i, w j) ≤ 34270185 / 100000000 * ((∑ j, w j) - w i) := by
  let c : ℝ := 34270185 / 100000000
  have hc : 0 ≤ c := by norm_num [c]
  have bound : Bound c := degree
  let W := ∑ j, w j
  rcases (show 0 ≤ W from sum_nonneg fun j _ => nn j).eq_or_lt with e | p
  · obtain ⟨i⟩ := ‹Nonempty V›
    have zero (j) : w j = 0 := le_antisymm
      ((single_le_sum (s := univ) (f := w) (fun k _ => nn k) (mem_univ j)).trans e.ge) (nn j)
    exact ⟨i, by simp [zero]⟩
  obtain ⟨i, row⟩ := remove_atom (w := fun i => w i / W) hc bound hf
    (fun i => div_nonneg (nn i) p.le) (by rw [← sum_div]; exact div_self p.ne')
  rw [← sum_div] at row
  refine ⟨i, ?_⟩
  change _ ≤ c * (W - w i)
  rw [← div_le_div_iff_of_pos_right p, mul_div_assoc, sub_div, div_self p.ne']
  exact row

end
end LeanCH.DirectCapstone.PathPrune.Duplex

namespace LeanCH.DirectCapstone

/-- The bound applies at all orders with no indegree condition. -/
theorem literal_CH3_of_duplex {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (dense : 34270185 * (n - 1) < 100000000 * r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree hloop bad k hk (h.trans hq)
  have u := PathPrune.Duplex.degree (Fin n) (chAdj G n) r free (ch_minOutdeg_to_finset_card hmin)
  rw [Fintype.card_fin] at u
  have a : 34270185 * ((n : ℝ) - 1) < 100000000 * r := by
    have h : 34270185 * ((n - 1 : ℕ) : ℝ) < 100000000 * r := by exact_mod_cast dense
    rwa [Nat.cast_sub hn, Nat.cast_one] at h
  linarith only [a,u]

end LeanCH.DirectCapstone
