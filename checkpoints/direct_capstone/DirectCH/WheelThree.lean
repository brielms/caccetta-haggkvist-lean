import checkpoints.direct_capstone.DirectCH.WheelBound

/-! # Literal CH at three under local cycle and density conditions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel
open Finset PathPrune SeymourCuts PathPrune.Separation.Price
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {H : Finset V} {a : ℝ} {q r : ℕ}

/-- A usable form of the length and deletion tradeoff with no
division by the parameter q in the hypothesis. -/
lemma positive_margin {n k r q : ℕ} (hn : 0 < n) (size : n ≤ 3 * r)
    (upper : 2 * r ≤ n) (hq : 4 ≤ q) (hr : r ≤ q ^ 2)
    (small : 8 * k ≤ q) (few : 16 * k ^ 2 ≤ n) :
    0 < margin n r k (1 - 1 / (q : ℝ)) := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have ql : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0 : ℝ) < q := by linarith only [ql]
  have r1 : (n : ℝ) ≤ 3 * r := by exact_mod_cast size
  have r2 : 2 * (r : ℝ) ≤ n := by exact_mod_cast upper
  have qr : (r : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hr
  have sk : 8 * (k : ℝ) ≤ q := by exact_mod_cast small
  have fk : 16 * (k : ℝ) ^ 2 ≤ n := by exact_mod_cast few
  let a := 1 - 1 / (q : ℝ)
  have amin : 3 / 4 ≤ a := by
    unfold a
    linarith only [(div_le_iff₀ qp).mpr (show (1 : ℝ) ≤ (1 / 4) * q by linarith only [ql])]
  have ap : 0 ≤ a := by linarith only [amin]
  have am : a ≤ 1 := sub_le_self _ (by positivity)
  have large : 3 / 2 * (n : ℝ) ≤ 2 * a * (n + (k : ℝ)) * (1 + 3 * r - (n : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_right amin np.le,
      mul_nonneg ap (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left r1 (show 0 ≤ 2 * a * (n + (k : ℝ)) by positivity)]
  have first : (1 - a) ^ 2 * n * ((n : ℝ) - 1 - 2 * r) < n := by
    unfold a
    rw [sub_sub_cancel]
    field_simp
    linarith only [qr, r1]
  have cross : 2 * a * (2 - a - a ^ 2) * r * k ≤ 3 / 8 * (n : ℝ) := by
    have loss : 2 - a - a ^ 2 ≤ 3 / (q : ℝ) := by
      have h : 1 - a = 1 / (q : ℝ) := sub_sub_cancel _ _
      rw [show 3 / (q : ℝ) = 3 * (1 / (q : ℝ)) by ring, ← h]
      linarith only [sq_nonneg (1 - a)]
    have le : (2 - a - a ^ 2) * k ≤ 3 / 8 := by
      have e : (3 / (q : ℝ)) * k ≤ 3 / 8 := by field_simp; linarith only [sk]
      exact (mul_le_mul_of_nonneg_right loss (by positivity)).trans e
    linarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ 2 * a * r by positivity),
      mul_le_mul_of_nonneg_right am (Nat.cast_nonneg (α := ℝ) r), r2]
  have last : a ^ 2 * (1 + a) * k * ((k : ℝ) - 1) ≤ (n : ℝ) / 8 := by
    have le : a ^ 2 * (1 + a) ≤ 2 := by
      have u : a ^ 2 ≤ 1 := by nlinarith only [am, ap]
      linarith only [u, am, mul_le_mul_of_nonneg_right u ap]
    linarith only [fk, mul_le_mul_of_nonneg_right le (sq_nonneg (k : ℝ)),
      show 0 ≤ a ^ 2 * (1 + a) * k by positivity]
  change 0 < margin n r k a
  unfold margin
  linarith only [first, cross, last, large]

/-- Even after a common deletion, some outgoing neighborhood still
contains a short positive closed walk. -/
theorem resilient [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (hq : 4 ≤ q) (hr : r ≤ q ^ 2)
    (small : 8 * H.card ≤ q) (few : 16 * H.card ^ 2 ≤ Fintype.card V) :
    ¬ Hits D H (q + 10) := by
  intro hit
  have upper : 2 * r ≤ Fintype.card V := by
    obtain ⟨i, low⟩ := weighted_342702 hf (w := fun _ => 1) (fun _ => zero_le_one)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at low
    have le : (r : ℝ) ≤ (outN D i).card := by exact_mod_cast deg i
    have z : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have t : 2 * (r : ℝ) ≤ Fintype.card V := by linarith only [low, le, z]
    exact_mod_cast t
  exact (positive_margin Fintype.card_pos size upper hq hr small few).not_ge
    (hit.bound hf (by omega) deg)

end
end LeanCH.DirectCapstone.Wheel

namespace LeanCH.DirectCapstone

private theorem wheel_bridge {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (block : ∀ [Nonempty (Fin n)], IsQFree (chAdj G n) 3 →
      (∀ i, r ≤ (outN (chAdj G n) i).card) → False) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  exact block (fun k hk h => ch_noCycle_to_isQFree hloop bad k hk (h.trans hq))
    (ch_minOutdeg_to_finset_card hmin)

/-- The continuous criterion allows local density estimates in
place of an excluded cycle length. -/
theorem literal_CH3_of_wheel_margin {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    {H : Finset (Fin n)} {a : ℝ} (ha : 0 ≤ a) (thin : Wheel.Thin (chAdj G n) H a)
    (strict : 0 < Wheel.margin n r H.card a) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  apply strict.not_ge
  simpa only [Fintype.card_fin] using thin.bound hf ha deg

theorem literal_CH3_of_no_short_rim {G : CH.Digraph} {n r q : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (hq : 0 < q) (cover : r ≤ 2 * q * (q - 1))
    (hit : Wheel.Hits (chAdj G n) ∅ (q + 10)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  exact Wheel.short_rim hf deg (by simpa only [Fintype.card_fin] using size) hq cover hit

theorem literal_CH3_of_few_rim_hits {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {H : Finset (Fin n)} (hit : Wheel.Hits (chAdj G n) H (n + 10))
    (few : H.card ^ 2 < n + 2 * H.card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have h := Wheel.Hits.many (H := H) (by simpa only [Fintype.card_fin] using hit)
    hf deg (by simpa only [Fintype.card_fin] using size)
  rw [Fintype.card_fin] at h
  exact few.not_ge h

theorem literal_CH3_of_short_rim_hits {G : CH.Digraph} {n r q : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {H : Finset (Fin n)} (hit : Wheel.Hits (chAdj G n) H (q + 10))
    (hq : 4 ≤ q) (cover : r ≤ q ^ 2) (small : 8 * H.card ≤ q) (few : 16 * H.card ^ 2 ≤ n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  exact Wheel.resilient hf deg (by simpa only [Fintype.card_fin] using size)
    hq cover small (by simpa only [Fintype.card_fin] using few) hit

end LeanCH.DirectCapstone
