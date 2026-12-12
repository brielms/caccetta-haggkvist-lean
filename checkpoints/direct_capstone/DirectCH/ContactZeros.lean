import checkpoints.direct_capstone.DirectCH.ContactLocate

/-! # Eliminating every nonzero weak law at a first shifted failure -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
noncomputable section

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {S R T : Finset V} {d : ℕ} {f : V → Label d} {m : ℝ}
    {a b : Label d} {x y : V}

open UnitLoads.Pressure SeymourCuts
variable [Fintype V]

private theorem active_sum (nn : ∀ i, 0 ≤ w i) (T : Finset V) :
    (∑ i ∈ active w ∩ T, w i) = ∑ i ∈ T, w i := by
  refine sum_subset inter_subset_right fun i hi miss => ?_
  exact le_antisymm (le_of_not_gt fun g => miss (mem_inter.mpr ⟨mem_active.mpr g, hi⟩)) (nn i)

theorem active_advantage (nn : ∀ i, 0 ≤ w i) (i : V) :
    advantage D w (active w) i = outgoing D w i - ∑ j ∈ holes D i, w j := by
  have out : children D (active w) i = active w ∩ outN D i := by ext; simp [mem_outN]
  have gap : missing D (active w) i = active w ∩ holes D i := by
    ext
    simp [holes, and_comm]
  rw [advantage, out, gap, active_sum nn, active_sum nn]
  rfl

/-- The located row is a tie for the weak law at the original prices.
Its shifted bound is for an independent test vector. -/
theorem small_row_nonnegative (hf : IsQFree D 3)
    (nn : ∀ i, 0 ≤ w i) (nz : ∃ i, 0 < w i) (base : Base D w)
    (zn : ∀ i, 0 ≤ z i) (child : Below D z (active w) univ) :
    ∃ i, outgoing D w i = (∑ j ∈ holes D i, w j) ∧
      z i + 3 * outgoing D z i ≤ ∑ j, z j := by
  obtain ⟨k, hk⟩ := nz
  obtain ⟨i, _, eq, _, small⟩ := locate hf child ⟨k, mem_active.mpr hk⟩
    (w := w) (fun _ h => mem_active.mp h) (subset_univ _) (fun i _ => zn i)
    (fun i _ => by rw [active_advantage nn]; exact sub_nonneg.mpr (base i))
  rw [active_advantage nn] at eq
  exact ⟨i, sub_eq_zero.mp eq, small⟩

omit [Fintype V] in
theorem below_acyclic (nn : ∀ i ∈ R, 0 ≤ z i)
    (acyc : ∀ i ∈ S, AcyclicOn (revAdj D) (children D R i \ S)) :
    Below D z S R := by
  intro i hi T ne sub
  obtain ⟨x, hx, src⟩ := acyc i hi T sub ne
  have emp : children D T x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨ty, xy⟩ := mem_children.mp hy
    exact src y ty xy
  refine ⟨x, hx, ?_⟩
  rw [emp, sum_empty, mul_zero, add_zero]
  exact single_le_sum (f := z) (fun j hj => nn _ (mem_children.mp (mem_sdiff.mp (sub hj)).1).1) hx

theorem below_of_first (F : UnitLoads.ShiftFirst D 3) (zp : ∀ i, 0 < z i) :
    Below D z S R := by
  intro i hi T ne sub
  let y (j : V) := if j ∈ T then z j else 0
  have nn (j) : 0 ≤ y j := by unfold y; split <;> [exact (zp _).le; exact le_rfl]
  obtain ⟨j, hj⟩ := ne
  have yj : 0 < y j := by simpa [y, hj] using zp j
  have yi : y i = 0 := ite_eq_right fun h => (mem_sdiff.mp (sub h)).2 hi
  obtain ⟨x, hx, price⟩ := F.boundary y nn ⟨j, yj⟩ ⟨i, yi⟩
  have tx : x ∈ T := by
    by_contra no
    simp [y, no] at hx
  have part : (∑ u ∈ outN D x, y u) = ∑ u ∈ children D T x, z u := by
    rw [show children D T x = (outN D x).filter (· ∈ T) by ext; simp [mem_outN, and_comm],
      sum_filter]
  have whole : (∑ u, y u) = ∑ u ∈ T, z u := by
    unfold y
    rw [← sum_filter (s := univ) (p := fun j => j ∈ T) (f := z), filter_mem_eq_inter, univ_inter]
  rw [part, whole, show y x = z x from ite_eq_left tx] at price
  exact ⟨x, tx, by simpa using price⟩

end
end LeanCH.DirectCapstone.Contact

namespace LeanCH.DirectCapstone
open Finset UnitLoads.Pressure SeymourCuts TiedNeighborhoods

theorem UnitLoads.ShiftFirst.no_nonzero_base_three
    {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    (F : UnitLoads.ShiftFirst D 3) {w : V → ℝ}
    (nn : ∀ i, 0 ≤ w i) (nz : ∃ i, 0 < w i) (base : Base D w) : False := by
  obtain ⟨z, zp, bad⟩ := F.strict
  obtain ⟨i, _, le⟩ := Contact.small_row_nonnegative F.free nn nz base (fun i => (zp i).le)
    (Contact.below_of_first F zp)
  exact (bad i).not_ge (by simpa [outgoing] using le)

/-- It suffices to check acyclicity separately on the unpriced successors
of each priced vertex. Positive prices need no extra hypothesis. -/
theorem literal_CH3_of_nonnegative_balance {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (w : Fin n → ℝ) (nn : ∀ i, 0 ≤ w i) (nz : ∃ i, 0 < w i) (base : Base (chAdj G n) w)
    (acyc : ∀ i ∈ active w, AcyclicOn (revAdj (chAdj G n)) (outN (chAdj G n) i \ active w)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases small : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin small
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk le => ch_noCycle_to_isQFree hloop bad k hk (le.trans hq)
  obtain ⟨i, _, le⟩ := Contact.small_row_nonnegative free nn nz base
    (z := fun _ => 1) (fun _ => zero_le_one) (Contact.below_acyclic (fun _ _ => zero_le_one) acyc)
  simp only [outgoing, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at le
  have h : (1 : ℝ) + 3 * r ≤ n :=
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (ch_minOutdeg_to_finset_card hmin i)) (by norm_num : (0 : ℝ) ≤ 3)) 1).trans le
  have bound : (n : ℝ) ≤ 3 * r := by exact_mod_cast hnr
  linarith only [h, bound]

end LeanCH.DirectCapstone
