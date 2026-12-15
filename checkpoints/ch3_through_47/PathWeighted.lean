import checkpoints.ch3_through_47.PathCost

/-! # Real weights for the two-mask pruning inequality

The cost of rounding a row bound is bounded by the number of vertices
divided by the common denominator. No positivity is assumed at any vertex.
-/

set_option autoImplicit false
namespace LeanCH.CH3Through47.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {E : Finset (V × V)}
    {w b : V → ℝ}

open Filter Topology

private def up (w : V → ℝ) (k : ℕ) (i : V) : ℝ :=
  (⌈((k : ℝ) + 1) * w i⌉₊ : ℝ) / (k + 1)

private def extra (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

omit [Fintype V] [DecidableEq V] in
private lemma rounded (nn : ∀ i, 0 ≤ w i) (k : ℕ) (i : V) :
    w i ≤ up w k i ∧ up w k i ≤ w i + extra k := by
  have cp : 0 < (k : ℝ) + 1 := by positivity
  unfold up extra
  rw [le_div_iff₀ cp, div_le_iff₀ cp, add_mul (w i), div_mul_cancel₀ _ cp.ne', mul_comm (w i)]
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (mul_nonneg cp.le (nn i))).le⟩

omit [Fintype V] [DecidableEq V] in
private lemma approx (nn : ∀ i, 0 ≤ w i) (i : V) :
    Tendsto (fun k => up w k i) atTop (𝓝 (w i)) := by
  have t : Tendsto extra atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h : Tendsto (fun k => w i + extra k) atTop (𝓝 (w i)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := w i)).add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => (rounded nn k i).1) (fun k => (rounded nn k i).2)

/-- Different masks on the two diagonals. The row tests only charge
endpoints in the first mask. -/
theorem Corners.weighted {S F : Finset (V × V)} (h : Corners D S E F)
    (sym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E)
    (nn : ∀ i, 0 ≤ w i) (bound : RowBound D S E w b) :
    2 * pairMass w S ≤ pairMass w E + pairMass w F + 2 * budget w b := by
  let f (k : ℕ) (i : V) := b i + Fintype.card V * extra k
  have test (k : ℕ) : RowBound D S E (up w k) (f k) := by
    intro i T st
    have l := sum_le_sum (s := T) fun j _ => (rounded nn k j).2
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at l
    have pos : 0 ≤ extra k := by unfold extra; positivity
    have m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ T)) pos
    have t := sum_le_sum (s := targets D E i T) fun j _ => (rounded nn k j).1
    dsimp only [f]
    linarith only [bound i T st, l, m, t]
  have tw (T : Finset (V × V)) :
      Tendsto (fun k => pairMass (up w k) T) atTop (𝓝 (pairMass w T)) :=
    tendsto_finsetSum T fun x _ => (approx nn x.1).mul (approx nn x.2)
  have te : Tendsto extra atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tf (i) : Tendsto (fun k => f k i) atTop (𝓝 (b i)) := by
    simpa [f] using (tendsto_const_nhds (x := b i)).add (te.const_mul (Fintype.card V : ℝ))
  have tb : Tendsto (fun k => budget (up w k) (f k)) atTop (𝓝 (budget w b)) :=
    tendsto_finsetSum univ fun i _ => (approx nn i).mul (tf i)
  refine le_of_tendsto_of_tendsto' ((tw S).const_mul 2) (((tw E).add (tw F)).add (tb.const_mul 2))
    (fun k => ?_)
  have cp : 0 < (k : ℝ) + 1 := by positivity
  exact h.scaled sym cp (fun i => ⌈((k : ℝ) + 1) * w i⌉₊)
    (fun i => (mul_div_cancel₀ _ cp.ne').symm) (test k)

end
end LeanCH.CH3Through47.PathPrune
