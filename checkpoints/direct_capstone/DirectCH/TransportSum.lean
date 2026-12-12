import checkpoints.direct_capstone.DirectCH.TransportDegree

/-! # Combining both inverse prices on the same side of the transport -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {u v : V → ℝ}

open UnitLoads

/-- Signed quadratic form of I + qA - J. -/
def value (D : V → V → Prop) [DecidableRel D] (q : ℕ) (x : V → ℝ) : ℝ :=
  q * pairMass x (arrows D) - distinctMass x

omit [Fintype V] [DecidableEq V] in
private lemma pair_parallelogram (S : Finset (V × V)) (p w : V → ℝ) :
    pairMass (p + w) S + pairMass (p - w) S = 2 * pairMass p S + 2 * pairMass w S := by
  unfold pairMass
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring

omit [DecidableEq V] in
private lemma distinct_parallelogram (p w : V → ℝ) :
    distinctMass (p + w) + distinctMass (p - w) = 2 * distinctMass p + 2 * distinctMass w := by
  unfold distinctMass
  simp only [Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
  rw [mul_sum, mul_sum]
  conv_lhs => rw [← sum_add_distrib]
  conv_rhs => rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => by ring

private lemma value_weights [Nonempty V] (P : ShiftFirst D q) :
    value D q (weights D q) = ∑ i, weights D q i := by
  rw [value, arc_rows, distinctMass, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : weights D q i + (q : ℝ) * (∑ j ∈ outN D i, weights D q j) -
      (∑ j, weights D q j) = 1 := P.row_sum i
  linarith only [congrArg (fun z => weights D q i * z) h]

omit [DecidableEq V] in
private lemma rev_value (D : V → V → Prop) [DecidableRel D] (q : ℕ) (p : V → ℝ) :
    value (revAdj D) q p = value D q p := by
  have eq : arrows (revAdj D) = flipSet (arrows D) := by
    ext ⟨i, j⟩
    rw [mem_arrows, flip_mem, mem_arrows]
    rfl
  rw [value, value, eq]
  exact congrArg (fun x => (q : ℝ) * x - distinctMass p) (flip_mass p p (arrows D))

theorem sum_identity [Nonempty V] (P : ShiftFirst D q) :
    let p := weights (revAdj D) q
    let w := weights D q
    value D q (p + w) + value D q (p - w) = 4 * ∑ i, w i := by
  dsimp only
  have r := value_weights P.reverse
  rw [rev_value, weights_total] at r
  have f := value_weights P
  unfold value at r f ⊢
  have a := pair_parallelogram (arrows D) (weights (revAdj D) q) (weights D q)
  have b := distinct_parallelogram (weights (revAdj D) q) (weights D q)
  linarith only [r, f, congrArg (fun z => (q : ℝ) * z) a, b]

theorem uniform_earnings {d : ℕ → ℝ} (hf : IsQFree D q) (hq : 3 ≤ q)
    (pu : ∀ i, 0 < u i) (pay : ∀ t ∈ positions q, Earns D q t u u (d t)) :
    2 * value D q u ≤
      2 * (q - 2 : ℝ) * pairMass u (arrows D) - ∑ t ∈ positions q, d t := by
  have h := earnings_bound hf pu pu pay
  rw [gap_mass (show IsQFree D 3 from fun k p b => hf k p (b.trans hq))] at h
  unfold value
  linarith only [h]

theorem sum_bound [Nonempty V] (P : ShiftFirst D q) {d : ℕ → ℝ}
    (pay : ∀ t ∈ positions q, Earns D q t (weights (revAdj D) q + weights D q)
      (weights (revAdj D) q + weights D q) (d t)) :
    let p := weights (revAdj D) q
    let w := weights D q
    8 * (∑ i, w i) - 2 * value D q (p - w) ≤
      2 * (q - 2 : ℝ) * pairMass (p + w) (arrows D) - ∑ t ∈ positions q, d t := by
  have pos : ∀ i, 0 < (weights (revAdj D) q + weights D q) i := fun i =>
    add_pos (weights_positive P.reverse i) (weights_positive P i)
  dsimp only
  linarith only [uniform_earnings P.free P.hq pos pay, sum_identity P]

/-- A single common request at the two ends, with an allowance computed
entirely from the signed difference of the inverse prices. -/
def SumTest : Prop :=
  ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
    ShiftFirst D q → ShortReturnComplete D q →
    let p := weights (revAdj D) q
    let w := weights D q
    ∃ d : ℕ → ℝ, (∀ t ∈ positions q, Earns D q t (p + w) (p + w) (d t)) ∧
      2 * (q - 2 : ℝ) * pairMass (p + w) (arrows D) - (∑ t ∈ positions q, d t) ≤
        -2 * value D q (p - w)

/-- The choice between the two requests may depend on the graph. -/
def EitherTest : Prop :=
  ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
    ShiftFirst D q → ShortReturnComplete D q →
    let p := weights (revAdj D) q
    let w := weights D q
    ∃ d : ℕ → ℝ,
      ((∀ t ∈ positions q, Earns D q t p w (d t)) ∧
        q * (2 * (q - 2 : ℝ) * crossMass p w (arrows D) - ∑ t ∈ positions q, d t) ≤
          (q - 2 : ℝ) * ∑ i, (p i - w i) ^ 2) ∨
      ((∀ t ∈ positions q, Earns D q t (p + w) (p + w) (d t)) ∧
        2 * (q - 2 : ℝ) * pairMass (p + w) (arrows D) - (∑ t ∈ positions q, d t) ≤
          -2 * value D q (p - w))

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate UnitLoads

theorem literal_CH_of_either_test (test : EitherTest) : CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, G, _, first, sat⟩ := shiftFirst_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have pos : 0 < ∑ i, weights G q i := Finset.sum_pos (fun i _ => weights_positive first i)
    Finset.univ_nonempty
  obtain ⟨d, alt⟩ := test q m hm G first sat
  rcases alt with ⟨pay, low⟩ | ⟨pay, low⟩
  · have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) first.hq)
    linarith only [(inverse_affinity first pay).trans low, mul_pos qp pos]
  linarith only [(sum_bound first pay).trans low, pos]

theorem literal_CH_of_sum_test (test : SumTest) : CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, G, _, first, sat⟩ := shiftFirst_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨d, pay, low⟩ := test q m hm G first sat
  have h := (sum_bound first pay).trans low
  have pos : 0 < ∑ i, weights G q i := Finset.sum_pos (fun i _ => weights_positive first i)
    Finset.univ_nonempty
  linarith only [h, pos]

end LeanCH.DirectCapstone
