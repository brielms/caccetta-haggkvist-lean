import checkpoints.direct_capstone.DirectCH.SquarePrice

/-! # Sending mass between opposite pairs

The left pair is (i, j) and the right pair is written as (l, k).
The transition is j to k. A pair of roots i and l can be used only
if every such transition gives allowed diagonal pairs (i, k) and (l, j).
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j k l : V}
    {S R E F : Finset (V × V)} {u v a b : V → ℝ}

variable {h g : V → V → ℝ} {m n : V × V → ℝ} {f : V × V → V × V → ℝ}

lemma split_rows (S : Finset (V × V)) (m : V × V → ℝ) :
    (∑ e ∈ S, m e) = ∑ i, ∑ j ∈ rowSet S i, m (i, j) := by
  rw [← univ_inter S, ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
  simp only [rowSet, sum_filter, mem_filter, mem_univ, true_and]

theorem Prices.total_cost (H : Prices D S E v u h) (na : ∀ i, 0 ≤ a i) (nu : ∀ i, 0 ≤ u i) :
    (∑ e ∈ S, a e.1 * v e.2 * h e.1 e.2) ≤ crossMass a u E := by
  rw [split_rows, crossMass, split_rows]
  simp only [mul_assoc, ← mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (H.cap nu i) (na i)

/-- Only incidences with positive mass have to pass the test. -/
structure Route (D : V → V → Prop) (S R E F : Finset (V × V)) (f : V × V → V × V → ℝ) :
    Prop where
  nn : ∀ e ∈ S, ∀ t ∈ R, 0 ≤ f e t
  meet : ∀ e ∈ S, ∀ t ∈ R, 0 < f e t → D e.2 t.2
  close : ∀ e ∈ S, ∀ t ∈ R, 0 < f e t → ∀ x y, (e.1, x) ∈ S → (t.1, y) ∈ R →
    D x y → (e.1, y) ∈ E ∧ (t.1, x) ∈ F

def leftLoad (R : Finset (V × V)) (f : V × V → V × V → ℝ) (e : V × V) :=
  ∑ t ∈ R, f e t

def rightLoad (S : Finset (V × V)) (f : V × V → V × V → ℝ) (t : V × V) :=
  ∑ e ∈ S, f e t

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
theorem Route.sum_le (P : Route D S R E F f)
    (meet : ∀ e ∈ S, ∀ t ∈ R, 0 < f e t → 0 ≤ m e + n t) :
    0 ≤ (∑ e ∈ S, leftLoad R f e * m e) + ∑ t ∈ R, rightLoad S f t * n t := by
  simp only [leftLoad, rightLoad, sum_mul]
  rw [sum_comm (s := R) (t := S), ← sum_add_distrib]
  apply sum_nonneg
  intro e he
  rw [← sum_add_distrib]
  apply sum_nonneg
  intro t ht
  rw [← mul_add]
  rcases (P.nn e he t ht).eq_or_lt with z | p
  · rw [← z, zero_mul]
  exact mul_nonneg p.le (meet e he t ht p)

omit [Fintype V] [DecidableEq V] in
private lemma roots {x y : ℝ} (nx : 0 ≤ x) (h : 1 ≤ x * y) :
    0 ≤ (√x - 1) + (√y - 1) := by
  have t := Real.sqrt_le_sqrt h
  rw [Real.sqrt_one, Real.sqrt_mul nx] at t
  nlinarith only [t, sq_nonneg (√x - √y), Real.sqrt_nonneg x, Real.sqrt_nonneg y]

theorem Route.root_sum (P : Route D S R E F f)
    (pu : ∀ k, 0 < u k) (pv : ∀ j, 0 < v j)
    (H : Prices D S E v u h) (G : Prices (revAdj D) R F u v g) :
    0 ≤ (∑ e ∈ S, leftLoad R f e * (√(h e.1 e.2) - 1)) +
      ∑ t ∈ R, rightLoad S f t * (√(g t.1 t.2) - 1) := by
  apply P.sum_le
  intro e he t ht pos
  exact roots ((H e.1).nn e.2)
    (reciprocal pu pv H G (P.close e he t ht pos) he ht (P.meet e he t ht pos))


end
end LeanCH.DirectCapstone.SquareRate
