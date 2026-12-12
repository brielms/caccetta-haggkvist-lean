import checkpoints.direct_capstone.DirectCH.ContactCertificate
import checkpoints.direct_capstone.DirectCH.ShiftInverse

/-! # The weighted three-step bound from a positive weak law

The input prices witnessing the weak inequality are independent
of the vertex weights tested in the shifted bound.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

omit [DecidableEq V] in
lemma transpose_load (p w : V → ℝ) :
    (∑ i, p i * (w i + 3 * outgoing D w i)) = ∑ i, w i * (p i + 3 * incoming D p i) := by
  simp only [outgoing, incoming, outN, inN, sum_filter, mul_sum, mul_add, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    split <;> ring

theorem small_row [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < w i) (base : Base D w)
    (z : V → ℝ) (nn : ∀ i, 0 ≤ z i) :
    ∃ i, z i + 3 * outgoing D z i ≤ ∑ j, z j := by
  obtain ⟨q, qp, qu, law⟩ := shifted_certificate hf pos base
  by_contra! bad
  have le : (∑ i, q i * (z i + 3 * outgoing D z i)) ≤ ∑ i, z i := by
    rw [transpose_load]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (nn i) (law i).1
  obtain ⟨i, hi, ne⟩ := exists_ne_zero_of_sum_ne_zero (qu.trans_ne one_ne_zero)
  have lt : (∑ i, q i * ∑ j, z j) < ∑ i, q i * (z i + 3 * outgoing D z i) :=
    sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (bad a).le (qp a))
      ⟨i, hi, mul_lt_mul_of_pos_left (bad i) ((qp i).lt_of_ne ne.symm)⟩
  rw [← sum_mul, qu, one_mul] at lt
  exact lt.not_ge le

omit [DecidableEq V] in
/-- At equality in the shifted test on strictly positive prices,
all coordinates of the certificate are positive. -/
theorem paired_equality {q z : V → ℝ} (qp : ∀ i, 0 ≤ q i) (qu : ∑ i, q i = 1)
    (law : ∀ i, q i + 3 * incoming D q i ≤ 1 ∧ (q i + 3 * incoming D q i = 1 ↔ 0 < q i))
    (zp : ∀ i, 0 < z i) (fit : ∀ i, (∑ j, z j) ≤ z i + 3 * outgoing D z i) :
    (∀ i, 0 < q i) ∧ ∀ i, z i + 3 * outgoing D z i = ∑ j, z j := by
  have lo : (∑ j, z j) ≤ ∑ i, q i * (z i + 3 * outgoing D z i) := by
    have le := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (fit i) (qp i)
    rwa [← sum_mul, qu, one_mul] at le
  have hi : (∑ i, q i * (z i + 3 * outgoing D z i)) ≤ ∑ j, z j := by
    rw [transpose_load]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (zp i).le (law i).1
  have eq := le_antisymm hi lo
  have posq (i) : 0 < q i := by
    apply (law i).2.mp
    by_contra no
    have h := (law i).1.lt_of_ne no
    rw [transpose_load] at eq
    exact (sum_lt_sum (s := univ) (fun j _ => mul_le_of_le_one_right (zp j).le (law j).1)
      ⟨i, mem_univ i, mul_lt_of_lt_one_right (zp i) h⟩).ne eq
  refine ⟨posq, ?_⟩
  intro i
  refine le_antisymm (le_of_not_gt fun gt => ?_) (fit i)
  have h := sum_lt_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (fit j) (qp j))
    ⟨i, mem_univ i, mul_lt_mul_of_pos_left gt (posq i)⟩
  rw [← sum_mul, qu, one_mul, eq] at h
  exact lt_irrefl _ h

theorem everywhere [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < w i) (base : Base D w)
    (z : V → ℝ) (zp : ∀ i, 0 < z i)
    (fit : ∀ i, (∑ j, z j) ≤ z i + 3 * outgoing D z i) :
    ∀ i, z i + 3 * outgoing D z i = ∑ j, z j := by
  obtain ⟨q, qp, qu, law⟩ := shifted_certificate hf pos base
  exact (paired_equality qp qu law zp fit).2

end
end LeanCH.DirectCapstone.Contact

namespace LeanCH.DirectCapstone
open Finset UnitLoads.Pressure SeymourCuts

theorem UnitLoads.ShiftFirst.no_base_three {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] (F : UnitLoads.ShiftFirst D 3)
    {w : V → ℝ} (pos : ∀ i, 0 < w i) (base : Base D w) : False := by
  obtain ⟨x, xp, bad⟩ := F.strict
  obtain ⟨i, le⟩ := Contact.small_row F.free pos base x fun i => (xp i).le
  exact (bad i).not_ge (by simpa [outgoing] using le)

theorem literal_CH3_of_weighted_balance {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (w : Fin n → ℝ) (pos : ∀ i, 0 < w i) (base : Base (chAdj G n) w) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk le => ch_noCycle_to_isQFree hloop bad k hk (le.trans hq)
  obtain ⟨i, le⟩ := Contact.small_row free pos base (fun _ => 1) fun _ => zero_le_one
  simp only [outgoing, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at le
  have h : (1 : ℝ) + 3 * r ≤ n :=
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (ch_minOutdeg_to_finset_card hmin i)) (by norm_num : (0 : ℝ) ≤ 3)) 1).trans le
  have bound : (n : ℝ) ≤ 3 * r := by exact_mod_cast hnr
  linarith only [h, bound]

/-- High outdegree can pay for low indegree at the same vertex. -/
theorem literal_CH3_of_degree_balance {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (degree : ∀ i, n ≤ 1 + 2 * (outN (chAdj G n) i).card + (inN (chAdj G n) i).card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk le => ch_noCycle_to_isQFree hloop bad k hk (le.trans hq)
  refine bad (literal_CH3_of_weighted_balance hn hr hloop hmin hnr (fun _ => 1)
    (fun _ => one_pos) ?_)
  intro i
  have h := mass free (fun _ => 1) i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h ⊢
  have b : (n : ℝ) ≤ 1 + 2 * (outN (chAdj G n) i).card + (inN (chAdj G n) i).card := by
    exact_mod_cast degree i
  linarith only [b, h]

end LeanCH.DirectCapstone
