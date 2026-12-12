import checkpoints.direct_capstone.DirectCH.RadiusGrowth

/-! # A uniform additive ten bound for directed girth -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortCycle
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q k : ℕ} {w : V → ℝ}
    {H L S T R : Finset V} {i j v : V} {δ : ℝ}

variable {a b : ℕ}

omit [DecidableRel D] in
theorem ball_budget (hf : IsQFree D q) (pw : ∀ i, 0 < w i) (le : a + b ≤ q) :
    (∑ i, w i * (volume D w i a + volume D w i b)) ≤
      (∑ i, w i)^2 - ∑ i, w i ^ 2 := by
  have swap := transpose (outBall D b) univ w w
  simp only [inter_univ] at swap
  have localBound (i : V) :
      w i * ((∑ j ∈ outBall D a i, w j) + ∑ j ∈ column univ (outBall D b) i, w j) ≤
      w i * (∑ j, w j) - w i ^ 2 := by
    have avoid : Disjoint (outBall D a i) (column univ (outBall D b) i) := by
      apply disjoint_left.mpr
      intro j ij ji
      obtain ⟨r, rp, ra, p⟩ := mem_ball.mp ij
      obtain ⟨s, sp, sb, t⟩ := mem_ball.mp (mem_column.mp ji).2
      exact hf (r + s) (by omega) (by omega) i (hasWalk_append p t)
    have sub : outBall D a i ∪ column univ (outBall D b) i ⊆ univ.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨fun e => ?_, mem_univ _⟩
      subst j
      rcases mem_union.mp hj with h | h
      · obtain ⟨r, rp, ra, p⟩ := mem_ball.mp h
        exact hf r rp (by omega) i p
      obtain ⟨s, sp, sb, t⟩ := mem_ball.mp (mem_column.mp h).2
      exact hf s sp (by omega) i t
    have row := sum_le pw sub
    rw [sum_union avoid, sum_erase_eq_sub (mem_univ _)] at row
    linarith only [mul_le_mul_of_nonneg_left row (pw i).le]
  have total := sum_le_sum (s := univ) fun i _ => localBound i
  simp_rw [mul_add, sum_add_distrib, sum_sub_distrib] at total
  rw [← sum_mul] at total
  unfold volume
  simp_rw [mul_add, sum_add_distrib]
  rw [swap, sq]
  exact total

/-- The loss bound before rounding, retaining the diagonal term. -/
theorem weighted_order [Nonempty V] (hf : IsQFree D q) (qp : 0 < q)
    (pw : ∀ i, 0 < w i) (deg : ∀ i, 1 ≤ ∑ j ∈ outN D i, w j) :
    ((q : ℝ) - 10) * (∑ i, w i) + (∑ i, w i ^ 2) < (∑ i, w i)^2 := by
  let a := q / 2
  let b := q - a
  have eq : a + b = q := by dsimp [a, b]; omega
  have eq' : (a : ℝ) + (b : ℝ) = q := by exact_mod_cast eq
  have row (i : V) : w i * ((q : ℝ) - 10) <
      w i * (volume D w i a + volume D w i b) := by
    apply mul_lt_mul_of_pos_left _ (pw i)
    have x := prefix_growth hf pw deg qp i a (by dsimp [a]; omega)
    have y := prefix_growth hf pw deg qp i b (by dsimp [b, a]; omega)
    linarith only [x, y, eq']
  have budget := ball_budget hf pw eq.le
  have main := (sum_lt_sum_of_nonempty univ_nonempty fun i _ => row i).trans_le budget
  rw [← sum_mul] at main
  linarith only [main]

theorem order_add_ten [Nonempty V] (hf : IsQFree D q) {r : ℕ} (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) : q * r + 1 < Fintype.card V + 10 * r := by
  by_cases qp : q = 0
  · subst q
    omega
  have rp : 0 < (r : ℝ) := by exact_mod_cast hr
  have np : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  let w := fun _ : V => 1 / (r : ℝ)
  have d (i : V) : 1 ≤ ∑ j ∈ outN D i, w j := by
    simp only [w, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact (one_le_div rp).mpr (Nat.cast_le.mpr (deg i))
  have low := weighted_order hf (Nat.pos_of_ne_zero qp) (w := w) (fun _ => by dsimp [w]; positivity) d
  simp only [w, sum_const, nsmul_eq_mul, card_univ] at low
  field_simp at low
  have h : (q : ℝ) * r + 1 < Fintype.card V + 10 * (r : ℝ) := by linarith only [low]
  exact_mod_cast h

end
end LeanCH.DirectCapstone.ShortCycle

namespace LeanCH.DirectCapstone

/-- Every loopless digraph of minimum outdegree at least r has a directed
cycle of length at most the ceiling of n/r plus ten. -/
theorem girth_add_ten {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r + 10) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have cap : n ≤ CH.ceilDiv n r * r := by
    unfold CH.ceilDiv
    have b := Nat.div_add_mod (n + r - 1) r
    rw [mul_comm] at b
    have c := Nat.mod_lt (n + r - 1) hr
    omega
  by_contra bad
  have h := ShortCycle.order_add_ten (ch_noCycle_to_isQFree hloop bad)
    hr (ch_minOutdeg_to_finset_card hmin)
  rw [Fintype.card_fin, Nat.add_mul] at h
  omega

end LeanCH.DirectCapstone
