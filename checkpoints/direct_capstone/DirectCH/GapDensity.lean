import checkpoints.direct_capstone.DirectCH.GapSupport
import checkpoints.direct_capstone.DirectCH.GapCap

/-! # An unconditional lower bound on the number of missing pairs

For outgoing weight at least r, ordered nonedges have weight strictly
greater than 2.384699 r². This estimate uses both orientations and
counts all nonedges. It requires no lower bound on incoming weights.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w h z p : V → ℝ}

variable {a r : ℝ}

lemma price_nonneg (D : V → V → Prop) [DecidableRel D] (nn : ∀ i, 0 ≤ w i) :
    0 ≤ pairMass w (gaps D) :=
  sum_nonneg fun _ _ => mul_nonneg (nn _) (nn _)

theorem unit_cost (hf : IsQFree D 3) (f : Feasible D 1 w)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) :
    clears a (pairMass w (gaps D)) := by
  induction n : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    obtain ⟨v, fv, best⟩ := minimum (gaps D) zero_lt_one f
    refine clears.mono ?_ ha lt (price_nonneg D fv.1) (best w f)
    rcases restrict_or_positive hf fv with ⟨pos, paid⟩ | ⟨T, small, child⟩
    · let _ : Nonempty V := ⟨fv.2.1.choose⟩
      obtain ⟨h, P⟩ := dual_at_minimum hf fv pos best
      exact P.clears_price hf paid ha lt sg
    · have free := isQFree_subtype hf (· ∈ T)
      have bound := ih T.card (small.trans_eq n) free child (Fintype.card_coe T)
      exact bound.mono ha lt (price_nonneg _ child.1) (induced_price D fv.1 T)

theorem density (hf : IsQFree D 3) (hr : 0 < r) (f : Feasible D r w)
    (ha : 0 < a) (lt : a < 1) (sg : 0 ≤ cubic a) :
    clears a (pairMass w (gaps D) / r ^ 2) := by
  let z := fun i => r⁻¹ * w i
  have ip := inv_pos.mpr hr
  obtain ⟨i, hi⟩ := f.2.1
  have fz : Feasible D 1 z := by
    refine ⟨fun j => mul_nonneg ip.le (f.1 j), ⟨i, mul_pos ip hi⟩, fun j jp => ?_⟩
    have pj : 0 < w j := pos_of_mul_pos_right jp ip.le
    unfold z
    rw [← mul_sum, le_inv_mul_iff₀ hr, mul_one]
    exact f.2.2 j pj
  have le := unit_cost hf fz ha lt sg
  rwa [show z = (fun i => r⁻¹ * w i) from rfl, scale_pair, inv_pow,
    ← div_eq_inv_mul] at le

theorem weighted_missing (hf : IsQFree D 3) (hr : 0 < r) (f : Feasible D r w) :
    2384699 * r ^ 2 < 1000000 * pairMass w (gaps D) := by
  have ok := density (a := 171351 / 500000) hf hr f
    (by norm_num) (by norm_num) (by norm_num [cubic])
  have lt := ok.numeric (div_nonneg (price_nonneg _ f.1) (sq_nonneg _))
  rwa [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hr)] at lt

theorem missing_count [Nonempty V] (hf : IsQFree D 3) {k : ℕ} (hk : 0 < k)
    (degree : ∀ i, k ≤ (outN D i).card) :
    2384699 * k ^ 2 < 1000000 * (gaps D).card := by
  have f : Feasible D (k : ℝ) (fun _ => 1) := by
    obtain ⟨i⟩ := ‹Nonempty V›
    refine ⟨fun _ => zero_le_one, ⟨i, zero_lt_one⟩, fun j _ => ?_⟩
    simpa using (Nat.cast_le (α := ℝ)).mpr (degree j)
  have h := weighted_missing hf (Nat.cast_pos.mpr hk) f
  simp only [pairMass, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

theorem density_order [Nonempty V] (hf : IsQFree D 3) {k : ℕ} (hk : 0 < k)
    (degree : ∀ i, k ≤ (outN D i).card) :
    2384699 * k ^ 2 + 2000000 * (arrows D).card + 1000000 * Fintype.card V <
      1000000 * Fintype.card V ^ 2 := by
  have p := pair_square hf (fun _ => 1)
  simp only [pairMass, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] at p
  have eq : (gaps D).card + 2 * (arrows D).card + Fintype.card V = Fintype.card V ^ 2 := by
    exact_mod_cast p
  have le := missing_count hf hk degree
  omega

end
end LeanCH.DirectCapstone.PathPrune.Cost

namespace LeanCH.DirectCapstone
open Finset PathPrune

/-- The arc count includes all ordered arcs of the digraph. -/
theorem literal_CH3_of_dense_arcs {G : CH.Digraph} {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hloop : CH.Loopless G n) (hmin : CH.MinOutdegreeAtLeast G n r)
    (dense : 1000000 * n ^ 2 ≤ 2384699 * r ^ 2 +
      2000000 * (arrows (chAdj G n)).card + 1000000 * n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  apply dense.not_gt
  simpa only [Fintype.card_fin] using Cost.density_order free hr (ch_minOutdeg_to_finset_card hmin)

end LeanCH.DirectCapstone
