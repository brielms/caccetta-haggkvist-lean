import checkpoints.direct_capstone.DirectCH.DegreeThird

/-! # Literal CH at three and the mass of high-degree neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

open PathPrune.Separation

private theorem bound_of_fixed (ch : CaccettaHaggkvistFixedQ 3) : Bound (1 / 3) := by
  apply ShortArc.literal_iff_bound.mp
  intro G n r hn hr loop deg size
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have h : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  obtain ⟨l,hc,sz⟩ := ch n r G hn hr size loop deg
  exact ⟨l,hc,sz.trans h⟩

theorem sharp_of_fixed (ch : CaccettaHaggkvistFixedQ 3) (m : ℕ) : Sharp (m + 1) 1 := by
  intro U _ _ card D _ hf z nn h lo
  let _ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  rw [one_mul]
  rcases (sum_nonneg (s := univ) (fun i _ => nn i)).eq_or_lt with eq|pos
  · have all (i) := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp eq.symm i (mem_univ i)
    simpa [load,all] using lo (Classical.arbitrary U)
  obtain ⟨i,low⟩ := remove_atom (by norm_num : (0 : ℝ) ≤ 1 / 3) (bound_of_fixed ch) hf
    (w := fun j => z j / ∑ k, z k) (fun j => div_nonneg (nn j) pos.le)
    (by rw [← sum_div,div_self pos.ne'])
  rw [← sum_div,one_sub_div pos.ne', ← mul_div_assoc,div_le_div_iff_of_pos_right pos] at low
  apply (lo i).trans
  unfold load
  linarith only [low]

/-- A bound on all graphs one order smaller is enough. -/
theorem literal_third (G : CH.Digraph) {n r : ℕ}
    (hn : 0 < n) (size : n ≤ 3 * r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (p : Third (n - 1)) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra bad
  have hf : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree loop bad
  have q := (sharp_succ_iff_third (n - 1)).mpr p
  have e := q (Fin n) (by simp; omega) (chAdj G n) hf (fun _ => 1) (fun _ => zero_le_one)
    (1 + 3 * (r : ℝ)) (fun i => by
      simp only [load,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (ch_minOutdeg_to_finset_card deg i)) (by norm_num)))
  simp only [one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  linarith only [e,show (n : ℝ) ≤ 3 * (r : ℝ) by exact_mod_cast size]

end
end LeanCH.DirectCapstone.VertexExchange

namespace LeanCH.DirectCapstone
open VertexExchange

theorem literal_CH3_iff_third :
    CaccettaHaggkvistFixedQ 3 ↔ ∀ m, Third m :=
  ⟨fun ch m => (sharp_succ_iff_third m).mp (sharp_of_fixed ch m),
    fun p n _ G hn _ size loop deg => literal_third G hn size loop deg (p (n - 1))⟩

theorem literal_CH3_iff_two_levels :
    CaccettaHaggkvistFixedQ 3 ↔ ∀ m, TwoLevels m 1 := by
  refine ⟨fun ch m => (sharp_of_fixed ch m).twoLevels,?_⟩
  intro p
  exact literal_CH3_iff_third.mpr fun m => (sharp_succ_iff_third m).mp
    ((sharp_succ_iff m zero_le_one le_rfl).mpr (p m))

end LeanCH.DirectCapstone
