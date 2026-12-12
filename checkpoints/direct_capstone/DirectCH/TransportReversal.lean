import checkpoints.direct_capstone.DirectCH.TransportStable

/-! # An exact cut test with a single-arc escape -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {u v : V → ℝ}

open UnitLoads

/-- Reverse just one arc. -/
def turn (D : V → V → Prop) (i j x y : V) : Prop :=
  (D x y ∧ ¬(x = i ∧ y = j)) ∨ (x = j ∧ y = i)

instance turn_dec (D : V → V → Prop) [DecidableRel D] (i j : V) :
    DecidableRel (turn D i j) := fun x y => by unfold turn; infer_instance

/-- The finite minimum-ratio procedure, one score per separation. -/
def Optimal (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (u v : V → ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ t ∈ positions q, Score (partners D q t) (request u v) (request u v)
    (arrows D) (arrows D) (d t)

theorem optimal_exists (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) : ∃ d, Optimal D q u v d := by
  have p (e : V × V) : 0 < request u v e := mul_pos (pu _) (pv _)
  choose d h using fun t => score_exists (partners D q t) (arrows D) (arrows D) p p
  exact ⟨d, fun t _ => h t⟩

theorem Optimal.best {d : ℕ → ℝ} (o : Optimal D q u v d)
    (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) (ht : t ∈ positions q) (x : ℝ) :
    Earns D q t u v x ↔ x ≤ d t :=
  (o t ht).exact (fun _ => mul_pos (pu _) (pv _)) (fun _ => mul_pos (pu _) (pv _))

/-- At the same graph, both optimal losses exceed their allowances. -/
def Misses (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (p w : V → ℝ) (d e : ℕ → ℝ) : Prop :=
  Optimal D q p w d ∧ Optimal D q (p + w) (p + w) e ∧
  (q - 2 : ℝ) * (∑ i, (p i - w i) ^ 2) <
    q * (2 * (q - 2 : ℝ) * crossMass p w (arrows D) - ∑ t ∈ positions q, d t) ∧
  -2 * value D q (p - w) <
    2 * (q - 2 : ℝ) * pairMass (p + w) (arrows D) - ∑ t ∈ positions q, e t

theorem optimal_misses [Nonempty V] (P : ShiftFirst D q) :
    ∃ d e, Misses D q (weights (revAdj D) q) (weights D q) d e := by
  have pp := weights_positive P.reverse
  have pw := weights_positive P
  have zz : ∀ i, 0 < (weights (revAdj D) q + weights D q) i :=
    fun i => add_pos (pp i) (pw i)
  obtain ⟨d, od⟩ := optimal_exists D q pp pw
  obtain ⟨e, oe⟩ := optimal_exists D q zz zz
  have p : 0 < ∑ i, weights D q i := sum_pos (fun i _ => pw i) univ_nonempty
  have a := inverse_affinity P (d := d) fun _ ht => (od.best pp pw ht _).mpr le_rfl
  have b := sum_bound P (d := e) fun _ ht => (oe.best zz zz ht _).mpr le_rfl
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) P.hq)
  exact ⟨d, e, od, oe, by linarith only [a, mul_pos qp p], by linarith only [b, p]⟩

/-- This is an open sufficient condition. It asks for a local improvement
only when the two exact cut scores fail on a completed first failure. -/
def ReversalTest : Prop :=
  ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
    ShiftFirst D q → ShortReturnComplete D q →
    ∀ d e, Misses D q (weights (revAdj D) q) (weights D q) d e →
    ∃ i j, D i j ∧ Improves (turn D i j) q (∑ k, weights D q k)

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate

theorem literal_CH_of_reversal_test (test : ReversalTest) : CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, D, _, first, sat, best⟩ := stable_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨d, e, miss⟩ := optimal_misses first
  obtain ⟨i, j, _, improve⟩ := test q m hm D first sat d e miss
  exact best (turn D i j) improve

end LeanCH.DirectCapstone
