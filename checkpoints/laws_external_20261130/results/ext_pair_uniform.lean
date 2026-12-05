import Mathlib

namespace LeanCH.BR.ExtPairUniform
open Finset

/-- Summing a one-step estimate for the area under the truncated linear
weight. Positive earlier excess absorbs the cost of its slope. -/
theorem mass_telescoping (r : ℤ) (w X f : ℕ → ℤ) (k : ℕ)
    (f0 : f 0 = 0) (x0 : X 0 = 0)
    (excess : ∀ i, i < k → 0 ≤ X i)
    (balance : ∀ i, i < k → w i = r + X (i + 1) - X i)
    (slope : ∀ i, i < k → f i ≤ f (i + 1) ∧ f (i + 1) ≤ f i + r ∧ 0 ≤ f i) :
    (f k)^2+2*X k*f k ≤
      2*(∑ i ∈ range k, w i*f (i+1)) + 2*r*(∑ i ∈ range k, X i) := by
  induction k with
  | zero => simp [f0,x0]
  | succ k ih =>
    have prev := ih (fun i hi => excess i (by omega)) (fun i hi => balance i (by omega))
      (fun i hi => slope i (by omega))
    obtain ⟨up,cap,nonneg⟩ := slope k (by omega)
    have area : (f (k+1))^2 - (f k)^2 ≤ 2*r*f (k+1) := by
      have term := mul_nonneg (show 0 ≤ r-(f (k+1)-f k) by omega)
        (show 0 ≤ 2*f (k+1) by omega)
      nlinarith [sq_nonneg (f (k+1)-f k)]
    have cost := mul_nonneg (excess k (by omega)) (show 0 ≤ r-(f (k+1)-f k) by omega)
    rw [sum_range_succ,sum_range_succ,balance k (by omega)]
    nlinarith

/-- If the pair budget holds, then the square of any terminal ramp of
height H is small. This includes the full penalty from nonflat prefixes. -/
theorem profile_budget (r n E : ℤ) (w X f : ℕ → ℤ) (k : ℕ)
    (rpos : 0 < r) (f0 : f 0 = 0) (x0 : X 0 = 0) (endpos : 0 ≤ X k)
    (e_lt : E < r) (e_eq : E = X k + n)
    (excess : ∀ i, i < k → 0 ≤ X i)
    (balance : ∀ i, i < k → w i = r + X (i + 1) - X i)
    (slope : ∀ i, i < k → f i ≤ f (i + 1) ∧ f (i + 1) ≤ f i + r ∧ 0 ≤ f i)
    (terminal : 2 * r ≤ f k)
    (pair : (∑ i ∈ range k, w i * f (i + 1)) ≤ r * k * (r - 1) + 2 * r*k*E
      - 2 * r *(∑ i ∈ range k, X i) + (X k) ^ 2 - X k + 2 * n*X k) :
    (f k)^2 ≤ 6*r^2*k := by
  have area := mass_telescoping r w X f k f0 x0 excess balance slope
  have xBound := mul_nonneg endpos (show 0 ≤ f k-X k+1-2*n by omega)
  have sumpos : 0 ≤ ∑ i ∈ range k, X i := sum_nonneg (fun i hi => excess i (mem_range.mp hi))
  have rp := mul_nonneg rpos.le sumpos
  have kr : 0 ≤ r*(k : ℤ) := mul_nonneg rpos.le (by exact_mod_cast (Nat.zero_le k))
  have eBound := mul_nonneg kr (show 0 ≤ r-E by omega)
  nlinarith

/-- Uniform bill at a first failure. n is the signed excess of N, E the
cumulative excess through N, and [n]₊ bounds the lost boundary heads. -/
theorem signed_bill {r d n E loss : ℤ} (d2 : 2 ≤ d) (nmin : -r ≤ n)
    (nr : n ≤ E) (e0 : 0 ≤ E) (er : E < r) (big : d + r ≤ d ^ 2)
    (lost : loss ≤ max 0 n) :
    max 1 (d+n)*(1+max 0 (d-(E+1))) - n + loss ≤ d^2 := by
  by_cases small : d+n ≤ 1
  · rw [max_eq_left small]
    rw [max_eq_left (show n ≤ 0 by omega)] at lost
    have bound : 1+max 0 (d-(E+1)) ≤ d := by omega
    nlinarith
  rw [max_eq_right (by omega : 1 ≤ d+n)]
  by_cases large : d ≤ E+1
  · rw [max_eq_left (by omega : d-(E+1) ≤ 0)]
    have : loss ≤ r := by omega
    nlinarith
  rw [max_eq_right (by omega : 0 ≤ d-(E+1))]
  by_cases neg : n ≤ 0
  · rw [max_eq_left neg] at lost
    have prod := mul_nonpos_of_nonpos_of_nonneg neg (by omega : 0 ≤ d-E-1)
    nlinarith [mul_nonneg (by omega : 0 ≤ d) e0]
  rw [max_eq_right (by omega : 0 ≤ n)] at lost
  have prod := mul_nonneg (by omega : 0 ≤ E-n) (by omega : 0 ≤ d-E)
  nlinarith [sq_nonneg E]

#print axioms mass_telescoping
#print axioms profile_budget
#print axioms signed_bill
end LeanCH.BR.ExtPairUniform
