import checkpoints.direct_capstone.DirectCH.TransportReversal

/-! # Changing one direction by moving slack between three rows -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {u v : V → ℝ}

open UnitLoads
variable {i j k : V} {a b : ℝ}

/-- The direction adds one at i and b at k, funded by a at j. -/
def direction (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (i j k : V) (a b : ℝ) (x : V) :=
  shiftInverse D q x i + b * shiftInverse D q x k - a * shiftInverse D q x j

structure Move (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (i j k : V) (a b : ℝ) : Prop where
  edge : D i j
  legal : IsQFree (turn D i j) q
  distinct : i ≠ k ∧ j ≠ k
  extra : 0 ≤ b
  balance : weights (revAdj D) q i + b * weights (revAdj D) q k = a * weights (revAdj D) q j
  scale : 0 < 1 - q * direction D q i j k a b j
  pos : ∀ x, 0 < (1 - q * direction D q i j k a b j) * weights D q x +
      q * weights D q j * direction D q i j k a b x
  gain : a * weights D q j < (1 - q * direction D q i j k a b j) * weights D q i +
      q * weights D q j * direction D q i j k a b i

namespace Move
variable (M : Move D q i j k a b)
include M

theorem zero : (∑ x, direction D q i j k a b x) = 0 := by
  have eq := M.balance
  unfold weights at eq
  rw [shiftInverse_reverse] at eq
  simp only [direction, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  exact sub_eq_zero.mpr eq

variable [Nonempty V] (P : ShiftFirst D q)
include P

theorem slack (x : V) :
    direction D q i j k a b x + q * (∑ l ∈ outN D x, direction D q i j k a b l) =
      (if x = i then 1 else 0) + b * (if x = k then 1 else 0) -
        a * (if x = j then 1 else 0) := by
  have z := M.zero
  simp only [direction, sum_sub_distrib, sum_add_distrib, ← mul_sum] at z ⊢
  linarith only [P.column x i, congrArg (fun r => b * r) (P.column x k),
    congrArg (fun r => a * r) (P.column x j), z]

theorem improves : Improves (turn D i j) q (∑ x, weights D q x) := by
  let w := weights D q
  let z := direction D q i j k a b
  let r : ℝ := 1 - q * z j
  let h : ℝ := q * w j / r
  let y (x : V) := w x + h * z x
  have rp : 0 < r := M.scale
  have qp : 0 < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) P.hq)
  have hp : 0 < h := div_pos (mul_pos qp (weights_positive P j)) rp
  have hs : h * r = q * w j := div_mul_cancel₀ _ rp.ne'
  have eq (x) : r * y x = r * w x + q * w j * z x := by
    unfold y
    linarith only [congrArg (fun a => a * z x) hs]
  have same : y j = w j / r := by
    rw [eq_div_iff rp.ne', mul_comm]
    linarith only [eq j, show r * w j = (1 - q * z j) * w j from rfl]
  have tail : h = q * y j := by rw [same, ← mul_div_assoc]
  have head : h * a < q * y i := by
    rw [tail, mul_assoc]
    apply mul_lt_mul_of_pos_left _ qp
    rw [same, div_mul_eq_mul_div, div_lt_iff₀ rp, mul_comm (w j), mul_comm (y i), eq]
    exact M.gain
  have ne : i ≠ j := fun e => isQFree_irrefl (by have := P.hq; omega) P.free j (e ▸ M.edge)
  have back := isQFree_asym (by have := P.hq; omega) P.free M.edge
  have row (x) : y x + q * (∑ l ∈ outN D x, y l) =
      (∑ l, w l) + 1 + h * ((if x = i then 1 else 0) +
        b * (if x = k then 1 else 0) - a * (if x = j then 1 else 0)) := by
    have u : w x + q * (∑ l ∈ outN D x, w l) - (∑ l, w l) = 1 := P.row_sum x
    have v := M.slack P x
    change z x + q * (∑ l ∈ outN D x, z l) = _ at v
    simp only [y, sum_add_distrib, ← mul_sum]
    linarith only [u, congrArg (fun t => h * t) v]
  have plus : outN (turn D i j) j = insert i (outN D j) := by
    ext l
    simp [mem_outN, turn, ne.symm, or_comm]
  have win : (∑ l, w l) + 1 < y j + q * ∑ l ∈ outN (turn D i j) j, y l := by
    rw [plus, sum_insert (show i ∉ outN D j from fun m => back (mem_outN.mp m))]
    have rj := row j
    simp [ne.symm, M.distinct.2] at rj
    linarith only [rj, head]
  refine ⟨M.legal, y, ?_, ?_, ?_, j, win⟩
  · intro l
    apply pos_of_mul_pos_right _ rp.le
    rw [eq]
    exact M.pos l
  · simp only [y, sum_add_distrib, ← mul_sum]
    have zy : (∑ l, z l) = 0 := M.zero
    rw [zy, mul_zero, add_zero]
  intro x
  by_cases xj : x = j
  · subst x
    exact win.le
  by_cases xi : x = i
  · subst x
    have minus : outN (turn D i j) i = (outN D i).erase j := by
      ext l
      simp [mem_outN, turn, ne, and_comm]
    rw [minus]
    have ri := row i
    simp [ne, M.distinct.1] at ri
    have cut := sum_erase_add _ y (show j ∈ outN D i from mem_outN.mpr M.edge)
    change (∑ l, w l) + 1 ≤ _
    linarith only [ri, tail, congrArg (fun r => (q : ℝ) * r) cut]
  have still : outN (turn D i j) x = outN D x := by ext l; simp [mem_outN, turn, xi, xj]
  rw [still, row]
  simp only [ite_eq_right xi, ite_eq_right xj, mul_zero, sub_zero, zero_add]
  have nn : 0 ≤ (if x = k then 1 else (0 : ℝ)) := by split <;> norm_num
  exact le_add_of_nonneg_right (mul_nonneg hp.le (mul_nonneg M.extra nn))

end Move

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate UnitLoads

/-- A sufficient condition involving just three columns on a graph
where the two optimal transport prices both miss. -/
theorem literal_CH_of_three_columns
    (test : ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D q → ShortReturnComplete D q →
      ∀ d e, Misses D q (weights (revAdj D) q) (weights D q) d e →
      ∃ i j k a b, Move D q i j k a b) : CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_reversal_test
  intro q m hm D _ first sat d e miss
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, j, _, _, _, move⟩ := test q m hm D first sat d e miss
  exact ⟨i, j, move.edge, move.improves first⟩

end LeanCH.DirectCapstone
