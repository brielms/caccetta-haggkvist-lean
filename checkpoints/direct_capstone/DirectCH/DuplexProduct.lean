import checkpoints.direct_capstone.DirectCH.DuplexPath

/-! # Paying for uncovered nonedges in both orders -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


def residual (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (t : ℝ) (i k : V) :=
  1 - t * quote D h i k

def ledger (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (f : V → V → ℝ) :=
  ∑ i, w i * ∑ k ∈ rowSet (gaps D) i, w k * f i k

def Floor (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (t : ℝ) :=
  ∀ i, ∀ j ∈ outN D i, t ≤ h i j

theorem nonneg (tp : 0 < t) (low : Floor D h t) (i k : V) :
    0 ≤ quote D h i k ∧ 0 ≤ residual D h t i k := by
  unfold residual
  rcases quote_cases D h i k with e|⟨j,hj,_,e⟩
  · simp [e]
  have a := low i j hj
  have b := tp.trans_le a
  rw [e, ← mul_div_assoc, mul_one, sub_nonneg, div_le_iff₀ b, one_mul]
  exact ⟨by positivity, a⟩

theorem transfer_row (hf : IsQFree D 3) (pw : ∀ i, 0 < w i)
    (H : Front D w h) (G : Back D w g) (tp : 0 < t) (low : Floor D h t) (i : V) :
    2 * mass w (outN D i) - t * (∑ j ∈ outN D i, w j * g j i) ≤
      ∑ k ∈ rowSet (gaps D) i, w k * (quote D h i k * (2 - t * quote D h k i)) := by
  let f j := 1 / h i j * max 0 (2 - t * g j i)
  have fn (j) (hj : j ∈ outN D i) : 0 ≤ f j :=
    mul_nonneg (one_div_nonneg.mpr (tp.le.trans (low _ _ hj))) (le_max_left _ _)
  have sign (k) : 0 ≤ 2 - t * quote D h k i := by
    have a := (nonneg tp low k i).2
    unfold residual at a
    linarith only [a]
  refine le_trans ?_ (move pw H i fn (fun k _ => mul_nonneg (nonneg tp low i k).1 (sign k)) ?_)
  · unfold mass
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have a := tp.trans_le (low _ _ hj)
    unfold f
    rw [← mul_assoc (w j * h i j), show w j * h i j * (1 / h i j) = w j by field_simp]
    linarith only [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (2 - t * g j i)) (pw j).le]
  intro j hj k _ jk
  apply mul_le_mul (low_quote hj jk) _ (le_max_left _ _) (nonneg tp low i k).1
  exact max_le (sign k) (sub_le_sub_left (mul_le_mul_of_nonneg_left (opposite hf pw H G hj jk) tp.le) _)

theorem back_sum (pw : ∀ i, 0 < w i) (G : Back D w g) :
    (∑ i, w i * ∑ j ∈ outN D i, w j * g j i) ≤ pairMass w (gaps D) := by
  have eq : (∑ i, w i * ∑ j ∈ outN D i, w j * g j i) =
      ∑ j, w j * ∑ i ∈ rowSet (flipSet (arrows D)) j, w i * g j i := by
    simp only [outN, rowSet, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases e : D i j <;> simp [flip_mem, e, mul_left_comm]
  rw [eq, ← Cost.self_chargeAt]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (Prices.cap G (fun j => (pw j).le) i) (pw i).le

lemma ledger_swap (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (f : V → V → ℝ) :
    ledger D w (fun i k => f k i) = ledger D w f := by
  simp only [ledger, rowSet, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have eq : (j,i) ∈ gaps D ↔ (i,j) ∈ gaps D := ⟨Cost.gap_symm _ _ _, Cost.gap_symm _ _ _⟩
  simp [eq, mul_left_comm]

theorem product (hf : IsQFree D 3) (pw : ∀ i, 0 < w i)
    (H : Front D w h) (G : Back D w g) (tp : 0 < t) (low : Floor D h t) :
    ledger D w (fun i k => residual D h t i k * residual D h t k i) +
      2 * t * pairMass w (arrows D) ≤ (1 + t ^ 2) * pairMass w (gaps D) := by
  have a := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (transfer_row hf pw H G tp low i) (pw i).le
  have b := back_sum pw G
  have c := ledger_swap D w (quote D h)
  have e (i k) : residual D h t i k * residual D h t k i =
      1 - t * (quote D h i k * (2 - t * quote D h k i)) +
        t * quote D h i k - t * quote D h k i := by unfold residual; ring
  rw [arc_rows, ← Cost.self_chargeAt]
  rw [← Cost.self_chargeAt] at b
  simp only [ledger, e, Cost.chargeAt, mass, mul_sub, mul_add, mul_one, sum_sub_distrib,
    sum_add_distrib, mul_left_comm (w _) t, mul_left_comm (w _) (2 : ℝ), ← mul_sum] at a b c ⊢
  linarith only [mul_le_mul_of_nonneg_left a tp.le, mul_le_mul_of_nonneg_left b (sq_nonneg t),
    congrArg (fun x => t * x) c]

end
end LeanCH.DirectCapstone.PathPrune.Duplex
