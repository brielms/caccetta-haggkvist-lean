import checkpoints.direct_capstone.DirectCH.SelectorRadius
import checkpoints.direct_capstone.DirectCH.PathFirst
import checkpoints.direct_capstone.DirectCH.TransportPrime

/-! # Moving incoming mass to nonneighbors with a variable diagonal -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Charge
open Finset UnitLoads
noncomputable section

open SeymourCuts
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {X : V → V → ℝ} {K : ℝ}

/-- A symmetric doubly nonnegative matrix, written as a function. -/
structure Admissible (X : V → V → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ X i j
  symm : ∀ i j, X i j = X j i
  psd : ∀ v : V → ℝ, 0 ≤ ∑ i, ∑ j, v i * X i j * v j

/-- Scores are indexed first by the tested row, then by the price column. -/
def score (D : V → V → Prop) [DecidableRel D] (X : V → V → ℝ) (i j : V) :=
  selectorCost 3 D (X j) i

def gain (D : V → V → Prop) [DecidableRel D] (X : V → V → ℝ) (z : V → ℝ) (i : V) :=
  (∑ j ∈ outN D i, (score D X i j - z j)) +
    ∑ j ∈ holes D i, max (z j - score D X i j) 0

def Test (D : V → V → Prop) [DecidableRel D] (K : ℝ) : Prop :=
  ∀ X : V → V → ℝ, Admissible X → ∀ z : V → ℝ,
    ∃ i j, score D X i i ≤ K * gain D X z j

/-- Rows of Z are indexed by the original tail. The signed matrix
d_i A_ij - Z_ij has column sums zero. -/
def Balance (D : V → V → Prop) [DecidableRel D] (K : ℝ) : Prop :=
  ∃ (a d : V → ℝ) (Z : V → V → ℝ),
    (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ (∀ i, 0 ≤ d i) ∧ ∑ i, d i = K ∧
    (∀ i j, 0 ≤ Z i j) ∧ (∀ i j, Z i j ≤ if j ∈ holes D i then d i else 0) ∧
    (∀ j, ∑ i, ((if D i j then d i else 0) - Z i j) = 0) ∧
    ∀ X, Admissible X → (∑ i, a i * score D X i i) ≤
      ∑ i, ∑ j, ((if D i j then d i else 0) - Z i j) * score D X i j

theorem Balance.test [Nonempty V] (h : Balance D K) : Test D K := by
  obtain ⟨a, d, Z, na, sa, nd, sd, nz, cap, bal, pay⟩ := h
  intro X hx z
  obtain ⟨l, _, lo⟩ := exists_min_image univ (fun i => score D X i i) univ_nonempty
  obtain ⟨r, _, hi⟩ := exists_max_image univ (gain D X z) univ_nonempty
  have vanish : (∑ i, ∑ j, ((if D i j then d i else 0) - Z i j) * z j) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun j _ => by rw [← sum_mul, bal, zero_mul]
  refine ⟨l, r, ?_⟩
  calc
    score D X l l = ∑ i, a i * score D X l l := by rw [← sum_mul, sa, one_mul]
    _ ≤ ∑ i, a i * score D X i i :=
      sum_le_sum fun i m => mul_le_mul_of_nonneg_left (lo i m) (na i)
    _ ≤ _ := pay X hx
    _ = ∑ i, ∑ j, ((if D i j then d i else 0) - Z i j) * (score D X i j - z j) := by
      simp only [mul_sub, sum_sub_distrib, vanish, sub_zero]
    _ ≤ ∑ i, d i * gain D X z i := by
      apply sum_le_sum
      intro i _
      rw [gain, outN, sum_filter, holes, sum_filter, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have part : Z i j * (z j - score D X i j) ≤ d i *
          (if j ≠ i ∧ ¬D i j ∧ ¬D j i then max (z j - score D X i j) 0 else 0) := by
        have c := cap i j
        simp only [holes, mem_filter, mem_univ, true_and] at c
        split
        · next m =>
          rw [ite_eq_left m] at c
          exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (nz i j)).trans
            (mul_le_mul_of_nonneg_right c (le_max_right _ _))
        next m =>
          rw [ite_eq_right m] at c
          rw [c.antisymm (nz i j), zero_mul, mul_zero]
      by_cases e : D i j <;> simp only [e, ↓reduceIte] at part ⊢ <;> linarith only [part]
    _ ≤ ∑ i, d i * gain D X z r :=
      sum_le_sum fun i m => mul_le_mul_of_nonneg_left (hi i m) (nd i)
    _ = K * gain D X z r := by rw [← sum_mul, sd]

omit [DecidableEq V] in
lemma rank_one {x : V → ℝ} (n : ∀ i, 0 ≤ x i) :
    Admissible (fun i j => x i * x j) := by
  refine ⟨fun i j => mul_nonneg (n i) (n j), fun i j => mul_comm _ _, fun v => ?_⟩
  have eq : (∑ i, ∑ j, v i * (x i * x j) * v j) = (∑ i, v i * x i)^2 := by
    rw [sq, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [eq]
  exact sq_nonneg _

end
end LeanCH.DirectCapstone.Charge
