import checkpoints.direct_capstone.DirectCH.SquareInverse

/-! # Cycle transport at a first shifted failure and on literal graphs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j k l : V}
    {S R E F : Finset (V × V)} {u v a b : V → ℝ}

open UnitLoads
variable {q : ℕ} {f : V × V → V × V → ℝ}

/-- It suffices to charge all errors to the separation of the two
inverse vectors, at a least failure with all short returns completed. -/
def InverseTest : Prop :=
  ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
    ShiftFirst D q → ShortReturnComplete D q →
    let p := weights (revAdj D) q
    let w := weights D q
    ∃ f, Plan D q f ∧ (q : ℝ) * errors D q f p w ≤ (q - 2 : ℝ) * ∑ i, (p i - w i) ^ 2

theorem InverseTest.close (test : InverseTest) : CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨r, m, hm, G, _, first, sat⟩ := shiftFirst_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨f, route, low⟩ := test r m hm G first sat
  have h := (inverse_errors first route).trans low
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) first.hq)
  have pos : 0 < ∑ i, weights G r i :=
    sum_pos (fun i _ => weights_positive first i) univ_nonempty
  linarith only [h, mul_pos rp pos]

/-- Specialization at three. The cost is measured once for a symmetric
assignment. -/
theorem square_errors (hf : IsQFree D 3) (send : Opposes (arrows D) D D f)
    (sym : ∀ e t, f e t = f t e) (pu : ∀ i, 0 < u i) (pv : ∀ j, 0 < v j) :
    2 * crossMass u v (arrows D) ≤ pairMass u (gaps D) + pairMass v (gaps D) +
      2 * errorCost (arrows D) u v (leftLoad (arrows D) f) := by
  apply send.paired _ sym pu pv
  intro i j k l ij kl jk li
  exact ⟨(arc_corners hf k l i j kl ij li jk).1, (arc_corners hf i j k l ij kl jk li).2⟩

theorem square_unit (hf : IsQFree D 3) (send : Opposes (arrows D) D D f)
    (sym : ∀ e t, f e t = f t e) {r : ℕ} (deg : ∀ i, r ≤ (outN D i).card) :
    (Fintype.card V : ℝ) * (1 + 3 * (r : ℝ) - Fintype.card V) ≤
      ∑ e ∈ arrows D, (1 - leftLoad (arrows D) f e) ^ 2 := by
  have h := square_errors hf send sym (fun _ => one_pos) (fun _ => one_pos)
  rw [gap_mass hf, show crossMass (fun _ => 1) (fun _ => 1) (arrows D) =
    pairMass (fun _ => 1) (arrows D) from rfl, arc_rows, distinctMass] at h
  simp only [sum_const, nsmul_eq_mul, one_mul, mul_one, card_univ, errorCost, div_one] at h
  have size : (Fintype.card V : ℝ) * r ≤ ∑ i, ((outN D i).card : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => Nat.cast_le (α := ℝ) |>.mpr (deg i))
  linarith only [h, size]

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open Finset SquareRate PathPrune

theorem literal_CH_of_inverse_transport (test : InverseTest) : CH.CaccettaHaggkvistConjecture :=
  test.close

theorem literal_CH3_of_square_error {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {f : Fin n × Fin n → Fin n × Fin n → ℝ}
    (send : Opposes (arrows (chAdj G n)) (chAdj G n) (chAdj G n) f)
    (sym : ∀ e t, f e t = f t e)
    (low : (∑ e ∈ arrows (chAdj G n), (1 - leftLoad (arrows (chAdj G n)) f e) ^ 2) < (n : ℝ)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  have h := square_unit free send sym (ch_minOutdeg_to_finset_card hmin)
  rw [Fintype.card_fin] at h
  have rge : (n : ℝ) ≤ 3 * r := by exact_mod_cast size
  have pos := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr rge)
  linarith only [pos, h, low]

end LeanCH.DirectCapstone
