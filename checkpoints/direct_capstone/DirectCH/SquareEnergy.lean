import checkpoints.direct_capstone.DirectCH.SquareRoute

/-! # Quadratic cost of unmatched mass

Both margins of a nonnegative transport may differ from the requested
products. On each side the charge is the squared error divided by the
requested mass. A perfect fit is a special case.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j k l : V}
    {S R E F : Finset (V × V)} {u v a b : V → ℝ}

variable {h g : V → V → ℝ} {f : V × V → V × V → ℝ}

def errorCost (S : Finset (V × V)) (a v : V → ℝ) (m : V × V → ℝ) : ℝ :=
  ∑ e ∈ S, (a e.1 * v e.2 - m e) ^ 2 / (a e.1 * v e.2)

private lemma square_charge {c h m : ℝ} (cp : 0 < c) (hn : 0 ≤ h) :
    c + 2 * (m * (√h - 1)) ≤ c * h + (c - m) ^ 2 / c := by
  have t := sq_nonneg (c * √h - m)
  rw [sub_sq, mul_pow, Real.sq_sqrt hn] at t
  field_simp
  linarith only [t]

theorem Prices.error_bound (H : Prices D S E v u h) (pa : ∀ i, 0 < a i)
    (pv : ∀ j, 0 < v j) (nu : ∀ k, 0 ≤ u k) (m : V × V → ℝ) :
    crossMass a v S + 2 * (∑ e ∈ S, m e * (√(h e.1 e.2) - 1)) ≤
      crossMass a u E + errorCost S a v m := by
  apply le_trans _ (add_le_add_left (H.total_cost (fun i => (pa i).le) nu) _)
  rw [crossMass, errorCost, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun e _ => square_charge (mul_pos (pa _) (pv _)) ((H _).nn _)

/-- Four independent price vectors, two masks and arbitrary amounts
sent between the two families of roots. -/
theorem Route.error_bound (P : Route D S R E F f)
    (pa : ∀ i, 0 < a i) (pv : ∀ j, 0 < v j) (pu : ∀ k, 0 < u k) (pb : ∀ l, 0 < b l) :
    crossMass a v S + crossMass b u R ≤ crossMass a u E + crossMass b v F +
      errorCost S a v (leftLoad R f) + errorCost R b u (rightLoad S f) := by
  obtain ⟨h, H⟩ := prices D S E pv (fun k => (pu k).le)
  obtain ⟨g, G⟩ := prices (revAdj D) R F pu (fun j => (pv j).le)
  have left := H.error_bound pa pv (fun k => (pu k).le) (leftLoad R f)
  have right := G.error_bound pb pu (fun j => (pv j).le) (rightLoad S f)
  linarith only [left, right, P.root_sum pu pv H G]

omit [Fintype V] [DecidableEq V] in
lemma error_zero (fit : ∀ e ∈ S, leftLoad R f e = a e.1 * v e.2) :
    errorCost S a v (leftLoad R f) = 0 := by
  exact sum_eq_zero fun e he => by simp [fit e he]

theorem Route.exact_bound (P : Route D S R E F f)
    (pa : ∀ i, 0 < a i) (pv : ∀ j, 0 < v j) (pu : ∀ k, 0 < u k) (pb : ∀ l, 0 < b l)
    (left : ∀ e ∈ S, leftLoad R f e = a e.1 * v e.2)
    (right : ∀ t ∈ R, rightLoad S f t = b t.1 * u t.2) :
    crossMass a v S + crossMass b u R ≤ crossMass a u E + crossMass b v F := by
  have h := P.error_bound pa pv pu pb
  have eq : errorCost R b u (rightLoad S f) = 0 :=
    sum_eq_zero fun e he => by simp [right e he]
  rwa [error_zero left, eq, add_zero, add_zero] at h

end
end LeanCH.DirectCapstone.SquareRate
