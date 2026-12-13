import checkpoints.direct_capstone.DirectCH.TransportPressure

/-! # Budget contraction under successive cut-price updates -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

open UnitLoads

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {a b c w : V → ℝ} {left : Bool}

def massSum (a : V → ℝ) := ∑ i, a i

/-- Replace a while keeping b fixed. The flag determines which side
of the cut contains a. -/
def Step (D : V → V → Prop) [DecidableRel D] (q : ℕ) (left : Bool)
    (w a b c : V → ℝ) : Prop :=
  ∃ h g, Priced D q left w a b h g ∧
    c = revise (allowance D q w) (pressure D q left w h) a

theorem Step.earns (S : Step D q left w a b c)
    (sp : ∀ i, 0 < allowance D q w i) :
    ∃ d, Updated D q left w c b d ∧
      (∑ t ∈ positions q, d t) = 2 * charge (allowance D q w) c := by
  obtain ⟨h, g, P, rfl⟩ := S
  exact P.improve sp

theorem Step.contracts [Nonempty V] (P : ShiftFirst D q)
    (S : Step D q left (weights D q) a b c)
    (cn : ∀ i, 0 ≤ c i) (bn : ∀ i, 0 ≤ b i) :
    let s := allowance D q (weights D q)
    charge s c + massSum c + massSum b ≤ charge s b := by
  intro s
  have row (i) : weights D q i + q * (∑ j ∈ outN D i, weights D q j) -
      (∑ j, weights D q j) = 1 := P.row_sum i
  have pw := weights_positive P
  have sp := allowance_pos P.free P.hq pw (fun i => by linarith only [row i])
  obtain ⟨d, Pk, eq⟩ := S.earns sp
  have ln (i) : 0 ≤ (if left then c else b) i := by split; exact cn i; exact bn i
  have rn (i) : 0 ≤ (if left then b else c) i := by split; exact bn i; exact cn i
  have both (i) : (if left then c else b) i + (if left then b else c) i = c i + b i := by
    cases left <;> simp [add_comm]
  have bound := endpoint_slack P.free P.hq ln pw rn (d := d) Pk
  simp only [eq, row, both, mul_one, add_mul, sum_add_distrib] at bound
  unfold charge massSum s
  unfold charge at bound
  linarith only [bound]

/-- Two initial vectors, followed by the successive replacements.
The previous result becomes the fixed side at the next step. -/
structure Orbit (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ)
    (u : ℕ → V → ℝ) : Prop where
  first : u 0 = w
  second : u 1 = w
  nn : ∀ n i, 0 ≤ u n i
  advance : ∀ n, Step D q (decide (n % 2 = 0)) w (u n) (u (n + 1)) (u (n + 2))

variable {u : ℕ → V → ℝ}

theorem Orbit.total [Nonempty V] (P : ShiftFirst D q)
    (U : Orbit D q (weights D q) u) (n : ℕ) :
    let s := allowance D q (weights D q)
    charge s (u (n + 1)) + (∑ j ∈ range n, (massSum (u (j + 1)) + massSum (u (j + 2)))) ≤
      charge s (weights D q) := by
  intro s
  induction n with
  | zero => simp [U.second]
  | succ n ih =>
    rw [sum_range_succ]
    have step : charge s (u (n + 2)) + massSum (u (n + 2)) + massSum (u (n + 1)) ≤
        charge s (u (n + 1)) := (U.advance n).contracts P (U.nn _) (U.nn _)
    linarith only [ih, step]

theorem Orbit.decay [Nonempty V] (P : ShiftFirst D q)
    (U : Orbit D q (weights D q) u) {M : ℝ} (mp : 1 ≤ M)
    (cap : ∀ i, allowance D q (weights D q) i ≤ M) (n : ℕ) :
    let s := allowance D q (weights D q)
    charge s (u (n + 1)) ≤ ((M - 1) / (M + 1)) ^ n * charge s (weights D q) := by
  intro s
  have upper (j) : charge s (u j) ≤ M * massSum (u j) := by
    unfold charge massSum
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (cap i) (U.nn j i)
  induction n with
  | zero => simp [U.second]
  | succ n ih =>
    have step : charge s (u (n + 2)) + massSum (u (n + 2)) + massSum (u (n + 1)) ≤
        charge s (u (n + 1)) := (U.advance n).contracts P (U.nn _) (U.nn _)
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih
      (div_nonneg (sub_nonneg.mpr mp) (by linarith only [mp])))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [mp] : 0 < M + 1)]
    linarith only [mul_le_mul_of_nonneg_left step (show 0 ≤ M by linarith only [mp]),
      upper (n + 1), upper (n + 2)]

theorem Updated.upper {d : ℕ → ℝ} (U : Updated D q left w a b d)
    {h g : ℕ → V × V → ℝ} (Q : Priced D q (!left) w b a h g) :
    (∑ t ∈ positions q, d t) ≤ 2 * charge (pressure D q (!left) w h) b := by
  have price (t) (ht : t ∈ positions q) : d t ≤ 2 * ∑ e ∈ arrows D,
      b (lead (!left) e) * bill (!left) w e * h t e := by
    have p := U t ht
    have z := Q t ht
    cases left
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true] at z p
      have h₀ := p _ _ z.hn z.gn z.link
      rw [← z.equal_cost, ← two_mul] at h₀
      exact h₀
    · simp only [Bool.not_true, ↓reduceIte, Bool.false_eq_true] at z p
      have h₀ := p _ _ z.hn z.gn z.link
      rw [z.equal_cost, ← two_mul] at h₀
      simpa only [request, lead, bill, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        mul_comm (b _) (w _)] using h₀
  apply (sum_le_sum price).trans_eq
  rw [← mul_sum]
  congr 1
  unfold charge pressure
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun _ _ => by simp [mul_assoc]

omit [DecidableEq V] in
private lemma charge_sq (s p a : V → ℝ) (sp : ∀ i, 0 < s i) (ap : ∀ i, 0 < a i)
    (pos : 0 < charge s a) :
    charge p a ^ 2 ≤ charge s a * charge s (revise s p a) := by
  let A := charge s a
  let B := charge p a
  have bound : 0 ≤ A ^ 2 * charge s (revise s p a) - 2 * A * B * charge p a + B ^ 2 * charge s a := by
    unfold charge
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_nonneg fun i _ => ?_
    have eq : A ^ 2 * (revise s p a i * s i) - 2 * A * B * (a i * p i) +
        B ^ 2 * (a i * s i) = a i / s i * (A * p i - B * s i) ^ 2 := by
      have := (sp i).ne'
      unfold revise tilt
      field_simp
      ring
    rw [eq]
    exact mul_nonneg (div_pos (ap i) (sp i)).le (sq_nonneg _)
  apply le_of_mul_le_mul_left _ pos
  unfold A B at bound
  linarith only [bound]

theorem Step.log_convex [Nonempty V] {d : V → ℝ}
    (S : Step D q left w a b c) (T : Step D q (!left) w b c d)
    (sp : ∀ i, 0 < allowance D q w i) (bp : ∀ i, 0 < b i) (cp : ∀ i, 0 < c i) :
    let s := allowance D q w
    charge s c ^ 2 ≤ charge s b * charge s d := by
  intro s
  obtain ⟨p, pay, eq⟩ := S.earns sp
  obtain ⟨h, g, Q, rfl⟩ := T
  have le := pay.upper Q
  rw [eq] at le
  have low : 0 < charge s c := sum_pos (fun i _ => mul_pos (cp i) (sp i)) univ_nonempty
  have big : 0 < charge s b := sum_pos (fun i _ => mul_pos (bp i) (sp i)) univ_nonempty
  have aux : charge s c ≤ charge (pressure D q (!left) w h) b := le_of_mul_le_mul_left le two_pos
  exact (pow_le_pow_left₀ low.le aux 2).trans (charge_sq s _ b sp bp big)

/-- The consecutive ratios cannot decrease. This fact is independent
of the first-failure assumptions. -/
theorem Orbit.log_convex [Nonempty V] (U : Orbit D q w u)
    (sp : ∀ i, 0 < allowance D q w i) (pos : ∀ n i, 0 < u n i) (n : ℕ) :
    let s := allowance D q w
    charge s (u (n + 2)) ^ 2 ≤ charge s (u (n + 1)) * charge s (u (n + 3)) := by
  have t := U.advance (n + 1)
  have flip : decide ((n + 1) % 2 = 0) = !(decide (n % 2 = 0)) := by
    by_cases eq : n % 2 = 0
    · simp [eq, show (n + 1) % 2 ≠ 0 by omega]
    simp [eq, show (n + 1) % 2 = 0 by omega]
  rw [flip] at t
  exact (U.advance n).log_convex t sp (pos _) (pos _)

end
end LeanCH.DirectCapstone.SquareRate
