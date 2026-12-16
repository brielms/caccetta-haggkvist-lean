import checkpoints.direct_capstone.DirectCH.DegreeReserve

/-! # The same one-third cut on both sides of a deletion -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

open SquareRate UnitLoads
variable {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {X L : Finset V}
    {z q : V → ℝ} {T r s a b : ℝ}

/-- Exact two-level prices with the marked set at the boundary of
the one-third inequality. -/
structure Center (D : V → V → Prop) [DecidableRel D] (X L : Finset V)
    (z : V → ℝ) (T r : ℝ) : Prop where
  pos : ∀ i, 0 < z i
  size : 0 < T
  drop : 0 < r
  total : (∑ i, z i) = T
  third : 3 * (∑ i ∈ X, z i) = T
  row : ∀ i, load D z i = T + 1 + r - (if i ∈ L then 3 * r else 0)

/-- A signed test costs one maximum on X and two outside X. -/
structure Caps (D : V → V → Prop) [DecidableRel D] (X L : Finset V)
    (q : V → ℝ) (a b : ℝ) : Prop where
  total : (∑ i, q i) = 1
  budget : 3 * (∑ i ∈ L, q i) ≤ 1
  col : ∀ i, load (revAdj D) q i ≤ if i ∈ X then a else b

omit [DecidableEq V] in
lemma swap_load (D : V → V → Prop) [DecidableRel D] (q z : V → ℝ) :
    (∑ i, q i * load D z i) = ∑ j, z j * load (revAdj D) q j := by
  have rev : (∑ i, q i * ∑ j ∈ outN D i, z j) =
      ∑ j, z j * ∑ i ∈ outN (revAdj D) j, q i := by
    change _ = ∑ j, z j * ∑ i ∈ inN D j, q i
    simp only [outN,inN,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp only [mul_comm]
  simp only [load,mul_add,sum_add_distrib,mul_left_comm _ (3 : ℝ),← mul_sum]
  rw [rev]
  simp only [mul_comm]

/-- The lower bound uses only the mass budget on L. -/
theorem Center.lower (c : Center D X L z T r) (unit : (∑ i, q i) = 1)
    (pay : 3 * (∑ i ∈ L, q i) ≤ 1) : T + 1 ≤ ∑ i, q i * load D z i := by
  simp only [c.row,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_mem,univ_inter,
    ← sum_mul,unit,one_mul]
  linarith only [mul_le_mul_of_nonneg_left pay c.drop.le]

/-- The upper bound uses only the column caps and the one-third split on X. -/
theorem Caps.upper (p : Caps D X L q a b) (nn : ∀ i, 0 ≤ z i)
    (total : (∑ i, z i) = T) (third : 3 * (∑ i ∈ X, z i) = T) :
    3 * (∑ i, q i * load D z i) ≤ (a + 2 * b) * T := by
  rw [swap_load]
  have bound := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (p.col i) (nn i)
  have part : (∑ i, z i * (if i ∈ X then a else b)) =
      (∑ i ∈ X, z i) * (a - b) + T * b := by
    rw [← total,sum_mul,sum_mul,← univ_inter X,← sum_ite_mem,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [univ_inter]
    split <;> ring
  rw [part] at bound
  linarith only [bound,congrArg (fun t : ℝ => t * (a - b)) third]

theorem Center.gap (c : Center D X L z T r) (p : Caps D X L q a b) :
    3 + 3 / T ≤ a + 2 * b := by
  rw [add_comm (3 : ℝ),← le_sub_iff_add_le,div_le_iff₀ c.size]
  linarith only [c.lower p.total p.budget,p.upper (fun i => (c.pos i).le) c.total c.third]

theorem Center.clash (c : Center D X L z T r) (p : Caps D X L q a b)
    (upper : a + 2 * b ≤ 3) : False := by
  have gt := div_pos (by norm_num : (0 : ℝ) < 3) c.size
  linarith only [gt,c.gap p,upper]

/-- The bound is attained by a positive distribution on the reverse side. -/
theorem Center.attains (c : Center (revAdj D) L X z T s) :
    ∃ q a b, (∀ i, 0 < q i) ∧ Caps D X L q a b ∧ a + 2 * b = 3 + 3 / T := by
  refine ⟨fun i => z i / T, (T + 1 - 2 * s) / T, (T + 1 + s) / T,
    fun i => div_pos (c.pos i) c.size,⟨?_,?_,?_⟩,?_⟩
  · rw [← sum_div,c.total,div_self c.size.ne']
  · rw [← sum_div,← mul_div_assoc,c.third,div_self c.size.ne']
  · intro i
    simp only [load,← sum_div,← mul_div_assoc,← add_div]
    change load (revAdj D) z i / T ≤ _
    rw [c.row]
    split <;> exact le_of_eq (by ring)
  field_simp [c.size.ne']
  ring

end
end LeanCH.DirectCapstone.VertexExchange
