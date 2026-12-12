import checkpoints.direct_capstone.DirectCH.SquareBand

/-! # Adding the error bounds over all internal distances

Transport between two copies of the arcs at each separation.
Different separations do not compete for the same ordered pair.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j k l : V}
    {S R E F : Finset (V × V)} {u v a b : V → ℝ}

variable {q : ℕ} {f : ℕ → V × V → V × V → ℝ}

def Plan (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (f : ℕ → V × V → V × V → ℝ) : Prop :=
  ∀ t ∈ positions q, Opposes (arrows D) (hasWalk D t) (hasWalk D (q - 1 - t)) (f t)

def errors (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (f : ℕ → V × V → V × V → ℝ) (u v : V → ℝ) :=
  ∑ t ∈ positions q, (errorCost (arrows D) u v (leftLoad (arrows D) (f t)) +
    errorCost (arrows D) u v (rightLoad (arrows D) (f t)))

theorem Plan.bound (P : Plan D q f) (hf : IsQFree D q) (pu : ∀ i, 0 < u i)
    (pv : ∀ j, 0 < v j) :
    2 * ((q - 2 : ℕ) : ℝ) * crossMass u v (arrows D) ≤
      pairMass u (gaps D) + pairMass v (gaps D) + errors D q f u v := by
  classical
  have each (t) (ht : t ∈ positions q) :
      2 * crossMass u v (arrows D) ≤ pairMass u (band D q t) + pairMass v (band D q t) +
        (errorCost (arrows D) u v (leftLoad (arrows D) (f t)) +
          errorCost (arrows D) u v (rightLoad (arrows D) (f t))) := by
    have h := (P t ht).bound (band_corners hf ht) pu pv pu pv
    rw [two_mul, ← add_assoc]
    exact h
  have count := sum_le_sum each
  rw [sum_const, nsmul_eq_mul, positions_card, sum_add_distrib, sum_add_distrib] at count
  have ub := bands_mass hf (fun i => (pu i).le)
  have vb := bands_mass hf (fun i => (pv i).le)
  unfold errors
  linarith only [count, ub, vb]

theorem Plan.same (P : Plan D q f) (hq : 3 ≤ q) (hf : IsQFree D q) (pu : ∀ i, 0 < u i) :
    2 * ((q : ℝ) * pairMass u (arrows D) - distinctMass u) ≤ errors D q f u u := by
  have free : IsQFree D 3 := fun k hk le => hf k hk (le.trans hq)
  have h := P.bound hf pu pu
  rw [gap_mass free, Nat.cast_sub (show 2 ≤ q by omega), Nat.cast_ofNat,
    show crossMass u u (arrows D) = pairMass u (arrows D) from rfl] at h
  linarith only [h]

theorem Plan.unit (P : Plan D q f) (hq : 3 ≤ q) (hf : IsQFree D q) {r : ℕ}
    (deg : ∀ i, r ≤ (outN D i).card) :
    2 * (Fintype.card V : ℝ) * (1 + q * (r : ℝ) - Fintype.card V) ≤
      errors D q f (fun _ => 1) (fun _ => 1) := by
  have h := P.same hq hf (fun _ => one_pos)
  rw [arc_rows, distinctMass] at h
  simp only [sum_const, nsmul_eq_mul, one_mul, mul_one, card_univ] at h
  have size : (Fintype.card V : ℝ) * r ≤ ∑ i, ((outN D i).card : ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ => Nat.cast_le (α := ℝ) |>.mpr (deg i))
  linarith only [h, mul_le_mul_of_nonneg_left size (Nat.cast_nonneg q)]

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open Finset PathPrune SquareRate

/-- At the actual ceiling, a family of approximate matchings between
positions on closed walks suffices. No degree assumption is made in
the other direction. -/
theorem literal_CH_of_cycle_transport {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r)
    {f : ℕ → Fin n × Fin n → Fin n × Fin n → ℝ}
    (plan : Plan (chAdj G n) (CH.ceilDiv n r) f)
    (small : errors (chAdj G n) (CH.ceilDiv n r) f (fun _ => 1) (fun _ => 1) <
      2 * (n : ℝ) * (1 + (CH.ceilDiv n r : ℝ) * r - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have hf := ch_noCycle_to_isQFree hloop bad
  apply small.not_ge
  simpa only [Fintype.card_fin] using plan.unit hq hf (ch_minOutdeg_to_finset_card hmin)

end LeanCH.DirectCapstone
