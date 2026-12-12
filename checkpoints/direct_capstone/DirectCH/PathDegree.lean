import checkpoints.direct_capstone.DirectCH.PathCubic

/-! # Finite minimum outdegree bound from the cubic inequality -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E F S U : Finset (V × V)}

variable {w : V → ℝ} {α : ℝ}

theorem weighted_cubic_lt [Nonempty V] (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ w i)
    (rest : ∀ i, w i < ∑ j, w j) (ha : 0 ≤ α) (lt : α ≤ 1) (sign : 0 < cubic α) :
    ∃ i, (∑ j ∈ outN D i, w j) < α * ((∑ j, w j) - w i) := by
  have cont : Continuous cubic := by unfold cubic; fun_prop
  obtain ⟨a, ⟨lo, hi⟩, eq⟩ := intermediate_value_Icc ha cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (cubic 0) (cubic α) from ⟨by norm_num [cubic], sign.le⟩)
  have al : a < α := lt_of_le_of_ne hi (fun e => sign.ne (e ▸ eq.symm))
  obtain ⟨i, small⟩ := weighted_cubic hf nn lo (al.trans_le lt) eq.ge
  exact ⟨i, small.trans_lt (mul_lt_mul_of_pos_right al (sub_pos.mpr (rest i)))⟩

/-- An integer polynomial, with no rounded threshold. -/
theorem order_cubic [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (deg : ∀ i, r ≤ (outN D i).card) :
    let m := Fintype.card V - 1
    2 * r ^ 3 + 8 * r * m ^ 2 ≤ 7 * r ^ 2 * m + 2 * m ^ 3 := by
  let m := Fintype.card V - 1
  have n : Fintype.card V = m + 1 := (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ‹Nonempty V›)).symm
  have le : r ≤ m := by
    obtain ⟨i⟩ := ‹Nonempty V›
    have h := card_lt_univ_of_notMem (s := outN D i) (x := i)
      (fun t => isQFree_irrefl (by decide) hf i (mem_outN.mp t))
    have d := deg i
    omega
  change 2 * r ^ 3 + 8 * r * m ^ 2 ≤ 7 * r ^ 2 * m + 2 * m ^ 3
  by_cases mz : m = 0
  · have rz : r = 0 := by omega
    simp [rz]
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero mz)
  have upper : (r : ℝ) / m ≤ 1 := (div_le_one mp).mpr (Nat.cast_le.mpr le)
  have neg : cubic ((r : ℝ) / m) ≤ 0 := by
    by_contra! pos
    obtain ⟨i, low⟩ := weighted_cubic_lt hf (w := fun _ => 1) (fun _ => zero_le_one)
      (fun _ => by simp [n, mp]) (by positivity) upper pos
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, n, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, div_mul_cancel₀ _ mp.ne'] at low
    exact low.not_ge (Nat.cast_le.mpr (deg i))
  have poly : 2 * (r : ℝ) ^ 3 + 8 * r * (m : ℝ) ^ 2 ≤
      7 * (r : ℝ) ^ 2 * m + 2 * (m : ℝ) ^ 3 := by
    unfold cubic at neg
    field_simp at neg
    linarith only [neg]
  exact_mod_cast poly

theorem order_342702 [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (deg : ∀ i, r ≤ (outN D i).card) :
    500000 * r + 171351 ≤ 171351 * Fintype.card V := by
  obtain ⟨i, low⟩ := weighted_342702 hf (w := fun _ => 1) (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at low
  have a : (r : ℝ) ≤ (outN D i).card := Nat.cast_le.mpr (deg i)
  have b : 500000 * (r : ℝ) + 171351 ≤ 171351 * Fintype.card V := by linarith only [low, a]
  exact_mod_cast b

end
end LeanCH.DirectCapstone.PathPrune

namespace LeanCH.DirectCapstone
open Finset PathPrune

theorem literal_CH3_of_cubic {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (density : 7 * r ^ 2 * (n - 1) + 2 * (n - 1) ^ 3 < 2 * r ^ 3 + 8 * r * (n - 1) ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  apply density.not_ge
  simpa only [Fintype.card_fin] using order_cubic free (ch_minOutdeg_to_finset_card hmin)

theorem literal_CH3_342702 {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (density : 171351 * n < 500000 * r + 171351) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  apply density.not_ge
  simpa only [Fintype.card_fin] using order_342702 free (ch_minOutdeg_to_finset_card hmin)

end LeanCH.DirectCapstone
