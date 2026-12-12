import checkpoints.direct_capstone.DirectCH.AdaptiveSum
import checkpoints.direct_capstone.DirectCH.GapDensity

/-! # More than five quarters of the squared outdegree in linked nonedges

Each counted unordered pair contributes in both orders. The test
allows arbitrary weights on a nonempty support.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Adaptive
open Finset Cost
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h p z : V → ℝ} {i j : V} {T : Finset V}

theorem unit_linked (hf : IsQFree D 3) (f : Feasible D 1 w) :
    5 / 2 < pairMass w (linked D) := by
  induction n : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    obtain ⟨v, fv, best⟩ := minimum (linked D) zero_lt_one f
    refine lt_of_lt_of_le ?_ (best w f)
    rcases restrict_or_linked hf fv with ⟨pos, paid⟩ | ⟨S, small, child⟩
    · let _ : Nonempty V := ⟨fv.2.1.choose⟩
      have gp : 0 < pairMass v (linked D) := by
        rw [pair_rows]
        exact sum_pos (fun i _ => mul_pos (pos i) (paid i)) univ_nonempty
      obtain ⟨u, nn, tot, act, bill⟩ := multipliers (linked_sym D) gp fv pos best
      by_contra! low
      have frame : Frame D v u :=
        ⟨hf, pos, fun i => fv.2.2 i (pos i), paid, nn, tot, act, bill, tot.le.trans low⟩
      exact frame.contradiction
    · have free := isQFree_subtype hf (· ∈ S)
      have b := ih S.card (small.trans_eq n) free child (Fintype.card_coe S)
      exact b.trans_le (induced_linked D fv.1 S)

/-- A two-step nonedge is counted in both orders even when only
one direction is reached. -/
theorem weighted_linked (hf : IsQFree D 3) {r : ℝ} (hr : 0 < r) (f : Feasible D r w) :
    5 * r ^ 2 < 2 * pairMass w (linked D) := by
  let z := fun i => r⁻¹ * w i
  have ip := inv_pos.mpr hr
  obtain ⟨i, hi⟩ := f.2.1
  have fz : Feasible D 1 z := by
    refine ⟨fun j => mul_nonneg ip.le (f.1 j), ⟨i, mul_pos ip hi⟩, fun j jp => ?_⟩
    have pj : 0 < w j := pos_of_mul_pos_right jp ip.le
    unfold z
    rw [← mul_sum, le_inv_mul_iff₀ hr, mul_one]
    exact f.2.2 j pj
  have le := unit_linked hf fz
  rw [show z = (fun i => r⁻¹ * w i) from rfl, scale_pair, inv_pow,
    ← div_eq_inv_mul, lt_div_iff₀ (sq_pos_of_pos hr)] at le
  linarith only [le]

theorem linked_count [Nonempty V] (hf : IsQFree D 3) {k : ℕ} (hk : 0 < k)
    (degree : ∀ i, k ≤ (outN D i).card) :
    5 * k ^ 2 < 2 * (linked D).card := by
  have f : Feasible D (k : ℝ) (fun _ => 1) := by
    obtain ⟨i⟩ := ‹Nonempty V›
    refine ⟨fun _ => zero_le_one, ⟨i, zero_lt_one⟩, fun j _ => ?_⟩
    simpa using (Nat.cast_le (α := ℝ)).mpr (degree j)
  have h := weighted_linked hf (Nat.cast_pos.mpr hk) f
  simp only [pairMass, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem dense_order [Nonempty V] (hf : IsQFree D 3) {k : ℕ} (hk : 0 < k)
    (degree : ∀ i, k ≤ (outN D i).card) :
    5 * k ^ 2 + 4 * (arrows D).card + 2 * Fintype.card V < 2 * Fintype.card V ^ 2 := by
  have p := pair_square hf (fun _ => 1)
  simp only [pairMass, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] at p
  have eq : (gaps D).card + 2 * (arrows D).card + Fintype.card V = Fintype.card V ^ 2 := by
    exact_mod_cast p
  have le := linked_count hf hk degree
  have sub := card_le_card (linked_subset D)
  omega

end
end LeanCH.DirectCapstone.PathPrune.Adaptive

namespace LeanCH.DirectCapstone
open Finset PathPrune

theorem literal_CH3_of_linked_weight {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) {w : Fin n → ℝ} {s : ℝ}
    (hs : 0 < s) (f : Cost.Feasible (chAdj G n) s w)
    (few : 2 * pairMass w (Cost.linked (chAdj G n)) ≤ 5 * s ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  exact few.not_gt (Adaptive.weighted_linked free hs f)

theorem literal_CH3_of_linked_count {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (few : 2 * (Cost.linked (chAdj G n)).card ≤ 5 * r ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  exact few.not_gt (Adaptive.linked_count free hr (ch_minOutdeg_to_finset_card hmin))

theorem literal_CH3_of_arc_count {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    (dense : 2 * n ^ 2 ≤ 5 * r ^ 2 + 4 * (arrows (chAdj G n)).card + 2 * n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  apply dense.not_gt
  simpa only [Fintype.card_fin] using Adaptive.dense_order free hr
    (ch_minOutdeg_to_finset_card hmin)

end LeanCH.DirectCapstone
