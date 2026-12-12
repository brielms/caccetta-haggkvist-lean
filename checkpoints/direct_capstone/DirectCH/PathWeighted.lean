import checkpoints.direct_capstone.DirectCH.PathCost

/-! # Two compatible families of cuts with real weights

The cost of rounding a tail inequality is bounded by the number of
vertices divided by the common denominator. No positivity is assumed
at a particular vertex.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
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

private lemma rounded_covers (nn : ∀ i, 0 ≤ w i) (bound : Covers D w b) (k : ℕ) :
    Covers D (up w k) (fun i => b i + Fintype.card V * extra k) := by
  intro i T st
  have h := sum_le_sum (s := T) fun j _ => (rounded nn k j).2
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  have pos : 0 ≤ extra k := by unfold extra; positivity
  have m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ T)) pos
  have t := sum_le_sum (s := reached D i T) fun j _ => (rounded nn k j).1
  linarith only [bound i T st, h, m, t]

omit [Fintype V] [DecidableEq V] in
private lemma approx (nn : ∀ i, 0 ≤ w i) (i : V) :
    Tendsto (fun k => up w k i) atTop (𝓝 (w i)) := by
  have t : Tendsto extra atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h : Tendsto (fun k => w i + extra k) atTop (𝓝 (w i)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := w i)).add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => (rounded nn k i).1) (fun k => (rounded nn k i).2)

/-- If the two selections never use a reversed pair, their total
saving is at most twice the row budget plus twice the excess of the
mask over the arc mass. The mask need only contain the actual second
neighbors and both directions of the selected pairs. -/
theorem weighted (hf : IsQFree D 3)
    (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E)
    (sx : X ⊆ E) (sy : Y ⊆ E)
    (sx' : ∀ i j, (i, j) ∈ X → (j, i) ∈ E)
    (sy' : ∀ i j, (i, j) ∈ Y → (j, i) ∈ E)
    (sep : separate X Y) (nn : ∀ i, 0 ≤ w i) (bound : Covers D w b) :
    2 * pairMass w (arrows D) + saving D w X + saving D w Y ≤
      2 * pairMass w E + 2 * budget w b := by
  let f (k : ℕ) (i : V) := b i + Fintype.card V * extra k
  have tw (T : Finset (V × V)) :
      Tendsto (fun k => pairMass (up w k) T) atTop (𝓝 (pairMass w T)) :=
    tendsto_finsetSum T fun x _ => (approx nn x.1).mul (approx nn x.2)
  have ts (T : Finset (V × V)) :
      Tendsto (fun k => saving D (up w k) T) atTop (𝓝 (saving D w T)) :=
    (tw T).sub (tw (charge D T))
  have te : Tendsto extra atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tf (i) : Tendsto (fun k => f k i) atTop (𝓝 (b i)) := by
    simpa [f] using (tendsto_const_nhds (x := b i)).add (te.const_mul (Fintype.card V : ℝ))
  have tb : Tendsto (fun k => budget (up w k) (f k)) atTop (𝓝 (budget w b)) :=
    tendsto_finsetSum univ fun i _ => (approx nn i).mul (tf i)
  refine le_of_tendsto_of_tendsto' ((((tw (arrows D)).const_mul 2).add (ts X)).add (ts Y))
    (((tw E).const_mul 2).add (tb.const_mul 2)) (fun k => ?_)
  have cp : 0 < (k : ℝ) + 1 := by positivity
  exact scaled_bound hf closed sx sy sx' sy' sep cp (fun i => ⌈((k : ℝ) + 1) * w i⌉₊)
    (fun i => (mul_div_cancel₀ _ cp.ne').symm) (rounded_covers nn bound k)

theorem weighted_gaps (hf : IsQFree D 3)
    (sx : X ⊆ gaps D) (sy : Y ⊆ gaps D) (sep : separate X Y)
    (nn : ∀ i, 0 ≤ w i) (bound : Covers D w b) :
    2 * pairMass w (arrows D) + saving D w X + saving D w Y ≤
      2 * pairMass w (gaps D) + 2 * budget w b := by
  have rev (i j) (h : (i, j) ∈ gaps D) : (j, i) ∈ gaps D := by
    obtain ⟨ne, no, back⟩ := mem_gaps.mp h
    exact mem_gaps.mpr ⟨ne.symm, back, no⟩
  exact weighted hf (fun _ _ _ _ _ h => h) sx sy (fun _ _ h => rev _ _ (sx h))
    (fun _ _ h => rev _ _ (sy h)) sep nn bound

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
end LeanCH.DirectCapstone.PathPrune
