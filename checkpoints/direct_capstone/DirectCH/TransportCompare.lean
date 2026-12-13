import checkpoints.direct_capstone.DirectCH.TransportMaximin

/-! # Bounding the alternating iteration by the simultaneous limit -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Joint
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {w a b c : V → ℝ} {h g : ℕ → V × V → ℝ}

private lemma bill_cap (sp : ∀ i, 0 < allowance D q w i)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i)
    {u v : ℝ} (L : ∀ i, loads D q w h g (.inl i) ≤ u)
    (R : ∀ i, loads D q w h g (.inr i) ≤ v) :
    (∑ t ∈ positions q, ((∑ e ∈ arrows D, request a w e * h t e) +
      ∑ z ∈ arrows D, request w b z * g t z)) ≤
      u * charge (allowance D q w) a + v * charge (allowance D q w) b := by
  let s := allowance D q w
  let x : V ⊕ V → ℝ := Sum.elim (fun i => a i * s i) (fun i => b i * s i)
  have A : left D q w x = a := funext fun i => mul_div_cancel_right₀ _ (sp i).ne'
  have B : right D q w x = b := funext fun i => mul_div_cancel_right₀ _ (sp i).ne'
  have eq := loads_cost D q w x h g
  rw [A, B] at eq
  rw [← eq, Fintype.sum_sum_type, charge, charge, mul_sum, mul_sum]
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    rw [mul_comm u]
    exact mul_le_mul_of_nonneg_left (L i) (mul_nonneg (an i) (sp i).le)
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm v]
  exact mul_le_mul_of_nonneg_left (R i) (mul_nonneg (bn i) (sp i).le)

private lemma rescale {r : ℝ} (rp : 0 < r)
    (pp : Pair D q h g) (cap : ∀ i, loads D q w h g i ≤ r) :
    ∃ H G, Pair D q H G ∧ (∀ i, loads D q w H G (.inl i) ≤ 1) ∧
      ∀ i, loads D q w H G (.inr i) ≤ r ^ 2 := by
  let H := fun t e => h t e * r⁻¹
  let G := fun t e => g t e * r
  refine ⟨H, G, ⟨fun t ht e => mul_nonneg (pp.hn t ht e) (inv_pos.mpr rp).le,
    fun t ht e => mul_nonneg (pp.gn t ht e) rp.le, ?_⟩, ?_, ?_⟩
  · intro t ht e he z hz edge
    unfold H G
    rw [mul_mul_mul_comm, inv_mul_cancel₀ rp.ne', mul_one]
    exact pp.link _ ht _ he _ hz edge
  · intro i
    have eq : loads D q w H G (.inl i) = loads D q w h g (.inl i) * r⁻¹ := by
      simp only [loads, H, pressure, ← mul_assoc, ← sum_mul]
      ring
    rw [eq, ← div_eq_mul_inv, div_le_one rp]
    exact cap _
  intro i
  have eq : loads D q w H G (.inr i) = loads D q w h g (.inr i) * r := by
    simp only [loads, G, pressure, ← mul_assoc, ← sum_mul]
    ring
  rw [eq, sq]
  exact mul_le_mul_of_nonneg_right (cap _) rp.le

theorem step_le {r : ℝ} (rp : 0 < r) (cap : r ∈ ceilings (feasible D q w))
    (sp : ∀ i, 0 < allowance D q w i) (bn : ∀ i, 0 ≤ b i) (cn : ∀ i, 0 ≤ c i)
    (S : Step D q true w a b c) :
    charge (allowance D q w) c ≤ r ^ 2 * charge (allowance D q w) b := by
  obtain ⟨p, ⟨h, g, pair, rfl⟩, le⟩ := cap
  obtain ⟨H, G, P, lo, hi⟩ := rescale rp pair le
  obtain ⟨d, pay, eq⟩ := S.earns sp
  have bound := sum_le_sum (s := positions q) fun t ht =>
    (pay t ht) _ _ (P.hn t ht) (P.gn t ht) (P.link t ht)
  have cost := bill_cap sp cn bn lo hi
  linarith only [eq, bound.trans cost]


/-- Every alternating ratio is bounded by the square of the joint
limit. A comparison on left updates suffices by log-convexity. -/
theorem alternating_le [Nonempty V] {x : ℕ → V ⊕ V → ℝ} {u : ℕ → V → ℝ}
    (U : Run (feasible D q w) x) (A : Orbit D q w u)
    (sp : ∀ i, 0 < allowance D q w i) (pos : ∀ n i, 0 < u n i) (n : ℕ) :
    let s := allowance D q w
    √(charge s (u (n + 2)) / charge s (u (n + 1))) ≤ radius (feasible D q w) := by
  intro s
  apply le_csInf U.has_ceiling
  intro r cap
  have rp : 0 < r := by
    obtain ⟨p, pp, h⟩ := cap
    exact (U.ratio_pos 0).trans_le (U.upper 0 pp h)
  have cp (k) : 0 < charge s (u k) := sum_pos (fun i _ => mul_pos (pos k i) (sp i)) univ_nonempty
  have even (k : ℕ) (lk : k % 2 = 0) :
      charge s (u (k + 2)) ≤ r ^ 2 * charge s (u (k + 1)) := by
    have S := A.advance k
    rw [decide_eq_true lk] at S
    exact step_le rp cap sp (A.nn _) (A.nn _) S
  rw [Real.sqrt_le_iff, div_le_iff₀ (cp _)]
  refine ⟨rp.le, ?_⟩
  by_cases e : n % 2 = 0
  · exact even n e
  have logc : charge s (u (n + 2)) ^ 2 ≤ charge s (u (n + 1)) * charge s (u (n + 3)) :=
    A.log_convex sp pos n
  have h := mul_le_mul_of_nonneg_left (even (n + 1) (by omega)) (cp (n + 1)).le
  apply le_of_mul_le_mul_right _ (cp (n + 2))
  linarith only [logc, h]

end Joint

end
end LeanCH.DirectCapstone.SquareRate
