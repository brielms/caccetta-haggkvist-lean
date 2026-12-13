import checkpoints.direct_capstone.DirectCH.TransportFloor

/-! # Paying for matched mass and unused requests separately -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

open UnitLoads
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {a b : V → ℝ} {f u r : ℕ → V × V → V × V → ℝ}

def reserve (D : V → V → Prop) [DecidableRel D] (q t : ℕ) (e : V × V) :=
  if t = 1 then firstRate D q e.1 else 0

/-- Left and right endpoint multipliers may be zero. Neither needs to
be a probability distribution. The choice f = u = r gives a linear program.
Independent amounts permit any nonnegative geometric mean up to the cell bound. -/
structure BudgetFlow (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (a b : V → ℝ) (f u r : ℕ → V × V → V × V → ℝ) : Prop where
  left : ∀ i, 0 ≤ a i
  right : ∀ i, 0 ≤ b i
  some : ∃ i, 0 < a i + b i
  cells : ∀ t ∈ positions q, ∀ e ∈ arrows D, ∀ z ∈ arrows D,
    0 ≤ f t e z ∧ 0 ≤ u t e z ∧
    (0 < r t e z → partners D q t e z ∧ r t e z ^ 2 ≤ f t e z * u t e z)
  rows : ∀ t ∈ positions q, ∀ e ∈ arrows D,
    leftLoad (arrows D) (f t) e ≤ request a (weights D q) e
  cols : ∀ t ∈ positions q, ∀ z ∈ arrows D,
    rightLoad (arrows D) (u t) z ≤ request (weights D q) b z

def flowPayment (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (a : V → ℝ) (f r : ℕ → V × V → V × V → ℝ) (t : ℕ) :=
  ∑ e ∈ arrows D, let z := leftLoad (arrows D) (f t) e
                 2 * leftLoad (arrows D) (r t) e + reserve D q t e * (request a (weights D q) e - z)

theorem BudgetFlow.payment (B : BudgetFlow D q a b f u r) (ht : t ∈ positions q)
    {h g : V × V → ℝ} (floor : ∀ e ∈ arrows D, reserve D q t e ≤ h e)
    (hn : ∀ e, 0 ≤ h e) (gn : ∀ z, 0 ≤ g z)
    (recip : ∀ e ∈ arrows D, ∀ z ∈ arrows D, partners D q t e z → 1 ≤ h e * g z) :
    flowPayment D q a f r t ≤ (∑ e ∈ arrows D, request a (weights D q) e * h e) +
      ∑ z ∈ arrows D, request (weights D q) b z * g z := by
  let S := arrows D
  have gate (e) (he : e ∈ S) (z) (hz : z ∈ S) :
      2 * r t e z - f t e z * h e ≤ u t e z * g z := by
    obtain ⟨fnn, unn, link⟩ := B.cells t ht e he z hz
    have x := mul_nonneg fnn (hn e)
    have y := mul_nonneg unn (gn z)
    by_cases pos : 0 < r t e z
    · obtain ⟨edge, sq⟩ := link pos
      have prod := mul_le_mul_of_nonneg_left (recip e he z hz edge) (mul_nonneg fnn unn)
      by_contra! bad
      have lt := mul_lt_mul_of_pos_right
        (show f t e z * h e + u t e z * g z < 2 * r t e z by linarith only [bad])
        (show 0 < 2 * r t e z + (f t e z * h e + u t e z * g z) by linarith only [pos, x, y])
      linarith only [lt, sq, prod, sq_nonneg (f t e z * h e - u t e z * g z)]
    linarith only [x, y, pos]
  have flow : (∑ e ∈ S, (2 * leftLoad S (r t) e - leftLoad S (f t) e * h e)) ≤
      ∑ z ∈ S, rightLoad S (u t) z * g z := by
    simp only [leftLoad, rightLoad, sum_mul, mul_sum]
    simp only [← sum_sub_distrib]
    rw [sum_comm (s := S) (t := S) (f := fun z e => u t e z * g z)]
    exact sum_le_sum fun e he => sum_le_sum (gate e he)
  have col := sum_le_sum (s := S) fun z hz =>
    mul_le_mul_of_nonneg_right (B.cols t ht z hz) (gn z)
  apply le_trans _ (add_le_add_right (flow.trans col) _)
  rw [flowPayment, ← sum_add_distrib]
  refine sum_le_sum fun e he => ?_
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right (floor e he) (sub_nonneg.mpr (B.rows t ht e he))]

theorem BudgetFlow.band_bound [Nonempty V] (B : BudgetFlow D q a b f u r) (P : ShiftFirst D q)
    (sat : ShortReturnComplete D q) (ht : t ∈ positions q) :
    flowPayment D q a f r t ≤ crossMass a (weights D q) (band D q t) +
      crossMass (weights D q) b (band D q t) := by
  let w := weights D q
  have pw : ∀ i, 0 < w i := weights_positive P
  classical
  let S := arrows D
  let E := band D q t
  let J := hasWalk D t
  obtain ⟨h, H⟩ := prices J S E pw (fun i => (pw i).le)
  obtain ⟨g, G⟩ := prices (revAdj J) (flipSet S) (flipSet E) pw (fun i => (pw i).le)
  have ok : ∀ e ∈ S, ∀ z ∈ S, partners D q t e z → 1 ≤ h e.1 e.2 * g z.2 z.1 := by
    rintro ⟨i, j⟩ a ⟨k, l⟩ b ⟨jk, li⟩
    refine reciprocal pw pw H G ?_ a (flip_mem.mpr b) jk
    intro x y ix ly xy
    obtain ⟨c, f⟩ := band_corners P.free ht i x y l ix (flip_mem.mp ly) xy li
    exact ⟨c, flip_mem.mpr f⟩
  have floor (e : V × V) (he : e ∈ S) : reserve D q t e ≤ h e.1 e.2 := by
    unfold reserve
    split
    next eq =>
      subst t
      exact price_floor P sat H he
    exact (H _).nn _
  have gate := B.payment ht (h := fun e => h e.1 e.2) (g := fun z => g z.2 z.1)
    floor (fun e => (H _).nn _) (fun z => (G _).nn _) ok
  have left := H.total_cost B.left (fun i => (pw i).le)
  have right := G.total_cost B.right (fun i => (pw i).le)
  rw [flip_mass] at right
  have sw : (∑ z ∈ S, request w b z * g z.2 z.1) =
      ∑ z ∈ flipSet S, b z.1 * w z.2 * g z.1 z.2 := by
    rw [flipSet, sum_map]
    refine sum_congr rfl fun ⟨i, j⟩ _ => ?_
    change w i * b j * g j i = b j * w i * g j i
    rw [mul_comm (w i)]
  exact gate.trans (add_le_add left (sw.le.trans right))

theorem BudgetFlow.excludes [Nonempty V] (B : BudgetFlow D q a b f u r) (P : ShiftFirst D q)
    (sat : ShortReturnComplete D q)
    (pay : (∑ i, (a i + b i) * allowance D q (weights D q) i) ≤
      ∑ t ∈ positions q, flowPayment D q a f r t) : False := by
  have le := (endpoint_slack_of_bands P.free P.hq B.left (weights_positive P)
    B.right (d := flowPayment D q a f r) (fun _ ht => B.band_bound P sat ht)).trans pay
  have eq (i) : weights D q i + q * (∑ j ∈ outN D i, weights D q j) -
      (∑ j, weights D q j) = 1 := P.row_sum i
  simp only [eq, mul_one] at le
  obtain ⟨i, pos⟩ := B.some
  have h : 0 < ∑ j, (a j + b j) := sum_pos' (fun j _ => add_nonneg (B.left j) (B.right j))
    ⟨i, mem_univ _, pos⟩
  linarith only [le, h]

def FlowPass (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Prop :=
  ∃ a b f u r, BudgetFlow D q a b f u r ∧
    (∑ i, (a i + b i) * allowance D q (weights D q) i) ≤
      ∑ t ∈ positions q, flowPayment D q a f r t

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma reverse_complete (sat : ShortReturnComplete D q) :
    ShortReturnComplete (revAdj D) q := by
  have rev (r : ℕ) (i j : V) (walk : hasWalk D r i j) : hasWalk (revAdj D) r j i := by
    induction r generalizing i with
    | zero => exact Eq.symm walk
    | succ r ih =>
      obtain ⟨x, ix, p⟩ := walk
      exact hasWalk_append (ih x p) (show hasWalk (revAdj D) 1 x i from ⟨i, ix, rfl⟩)
  intro i j
  obtain ij | ⟨k, lt, w⟩ := sat j i
  · exact Or.inl ij
  exact Or.inr ⟨k, lt, rev k j i w⟩

theorem FlowPass.excludes [Nonempty V] (pass : FlowPass D q)
    (P : ShiftFirst D q) (sat : ShortReturnComplete D q) : False := by
  obtain ⟨_, _, _, _, _, B, pay⟩ := pass
  exact B.excludes P sat pay

theorem FlowPass.excludes_reverse [Nonempty V] (pass : FlowPass (revAdj D) q)
    (P : ShiftFirst D q) (sat : ShortReturnComplete D q) : False :=
  pass.excludes P.reverse (reverse_complete sat)

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open UnitLoads SquareRate TiedNeighborhoods

/-- The flow problem is needed only if neither variance test
works. Both directions use the original completed graph. -/
theorem literal_CH_of_budget_flow
    (test : ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D q → ShortReturnComplete D q → Stable D q → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      ContactGap D q (weights D q) → ContactGap (revAdj D) q (weights (revAdj D) q) →
      ∀ d e, Misses D q (weights (revAdj D) q) (weights D q) d e →
      ¬ VariancePass D q (weights D q) → ¬ VariancePass (revAdj D) q (weights (revAdj D) q) →
      FlowPass D q ∨ FlowPass (revAdj D) q) :
    CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_separated_variance
  intro q m hm D _ first sat best prime hd hr cf cr d e miss
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_contra! no
  rcases test q m hm D first sat best prime hd hr cf cr d e miss no.1 no.2 with f | r
  · exact f.excludes first sat
  exact r.excludes_reverse first sat

end LeanCH.DirectCapstone
