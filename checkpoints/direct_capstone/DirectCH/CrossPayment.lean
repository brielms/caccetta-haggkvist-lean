import checkpoints.direct_capstone.DirectCH.CrossCut

/-! # Paying the opposite deficits by column cuts at every cutoff -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section


namespace CrossCut
open UnitLoads
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {w a b d : V → ℝ} {q t : ℕ}
    {X : Finset (V × V)} {r : ℝ}

/-- Only selected arcs have to pass the first family of column tests.
The second family charges the ordinary backward deficits on all arcs.
Both prices are denominated in the same weight on the target band. -/
def Pays (D : V → V → Prop) [DecidableRel D] (q t : ℕ) (w : V → ℝ) (r : ℝ) : Prop :=
  ∃ (X : Finset (V × V)) (a b d : V → ℝ), X ⊆ arrows D ∧ (∀ i, 0 ≤ a i) ∧
    TwoPrices (revAdj (hasWalk D (q - 1 - t))) (flipSet X) (band D q t) w a b ∧
    TwoPrices (revAdj (hasWalk D t)) (flipSet (arrows D)) (flipSet (band D q t)) w w d ∧
    r + budget w b + budget w d + crossMass a w (ends (hasWalk D t) (band D q t) X) ≤
      crossMass a w X

theorem Pays.band_le (pay : Pays D q t w r) (free : IsQFree D q)
    (ht : t ∈ positions q) (nn : ∀ i, 0 ≤ w i) :
    pairMass w (arrows D) + r ≤ pairMass w (band D q t) := by
  obtain ⟨S, u, b, d, sub, nu, l, h, earn⟩ := pay
  have corners (j i k y : V) (ij : (j, i) ∈ flipSet S)
      (yk : (k, y) ∈ flipSet (arrows D))
      (ki : revAdj (hasWalk D (q - 1 - t)) i k) (jy : revAdj (hasWalk D t) y j) :
      (j, k) ∈ band D q t ∧ (i, y) ∈ ends (hasWalk D t) (band D q t) S := by
    have e := flip_mem.mp ij
    obtain ⟨a, c⟩ := band_corners free ht i j y k (sub e) (flip_mem.mp yk) jy ki
    exact ⟨c, mem_ends.mpr ⟨a, j, e, jy⟩⟩
  have le := bound nn nu nn l h corners
  rw [flip_mass, flip_mass, show crossMass w w (arrows D) = pairMass w (arrows D) from rfl] at le
  linarith only [le, earn]

/-- Allow one separation to cover a shortfall at another. -/
def Paid (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ t ∈ positions q, Pays D q t w (r t)) ∧ 0 ≤ ∑ t ∈ positions q, r t

theorem Paid.density (pay : Paid D q w) (free : IsQFree D q) (nn : ∀ i, 0 ≤ w i) :
    ((q - 2 : ℕ) : ℝ) * pairMass w (arrows D) ≤ pairMass w (gaps D) := by
  obtain ⟨v, cuts, sum⟩ := pay
  have le := (sum_le_sum (s := positions q) fun t ht =>
    (cuts t ht).band_le free ht nn).trans (bands_mass free nn)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, positions_card] at le
  exact (le_add_of_nonneg_right sum).trans le

omit [DecidableEq V] in
private lemma reverse_mass (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :
    pairMass w (arrows (revAdj D)) = pairMass w (arrows D) := by
  classical
  rw [show arrows (revAdj D) = flipSet (arrows D) by ext ⟨i, j⟩; simp [flip_mem, revAdj]]
  exact flip_mass w w _

def EitherWay (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) : Prop :=
  Paid D q w ∨ Paid (revAdj D) q w

theorem small_of_density [Nonempty V]
    (le : ((q - 2 : ℕ) : ℝ) * pairMass w (arrows D) ≤ pairMass w (gaps D)) (free : IsQFree D q)
    (hq : 3 ≤ q) (pos : ∀ i, 0 < w i) :
    ∃ i, w i + q * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat,
    gap_mass (show IsQFree D 3 from fun k hk lt => free k hk (lt.trans hq)), arc_rows] at le
  by_contra! bad
  have strict := sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
    mul_lt_mul_of_pos_left (show (∑ j, w j) - w i < q * (∑ j ∈ outN D i, w j) by
      linarith only [bad i]) (pos i))
  simp_rw [mul_left_comm (w _) (q : ℝ), ← mul_sum] at strict
  unfold distinctMass at le
  linarith only [le, strict]

theorem EitherWay.small [Nonempty V] (pay : EitherWay D q w) (free : IsQFree D q)
    (hq : 3 ≤ q) (pos : ∀ i, 0 < w i) :
    ∃ i, w i + q * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  have nn (i) := (pos i).le
  have le : ((q - 2 : ℕ) : ℝ) * pairMass w (arrows D) ≤ pairMass w (gaps D) := by
    rcases pay with h | h
    · exact h.density free nn
    have t := h.density (isQFree_revAdj free) nn
    rw [reverse_mass, show gaps (revAdj D) = gaps D by ext ⟨i, j⟩; simp [revAdj, and_comm]] at t
    exact t
  exact small_of_density le free hq pos

theorem exclude [Nonempty V] (first : ShiftFirst D q)
    (pay : EitherWay D q (weights D q)) : False := by
  obtain ⟨i, h⟩ := pay.small first.free first.hq (weights_positive first)
  have eq : weights D q i + q * (∑ j ∈ outN D i, weights D q j) - (∑ j, weights D q j) = 1 :=
    first.row_sum i
  linarith only [eq, h]

end CrossCut

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate UnitLoads TiedNeighborhoods

/-- The remaining selection problem is to pay the column deficits
in one direction at one stable minimum-order obstruction. -/
theorem literal_CH_of_cross_cuts
    (test : ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D q → ShortReturnComplete D q → Stable D q → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      CrossCut.EitherWay D q (weights D q) ∨
        CrossCut.EitherWay (revAdj D) q (weights (revAdj D) q)) :
    CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, D, _, P, sat, best⟩ := stable_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases test q m hm D P sat best P.prime P.split_heads P.reverse.split_heads with h | h
  · exact CrossCut.exclude P h
  exact CrossCut.exclude P.reverse h

end LeanCH.DirectCapstone
