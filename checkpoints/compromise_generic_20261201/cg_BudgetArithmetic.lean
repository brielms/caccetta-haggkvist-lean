import checkpoints.compromise_generic_20261201.cg_BudgetTable
import checkpoints.compromise_generic_20261201.cg_MaxRoot

namespace CH.CompromiseGeneric.BudgetTable
open Finset

variable {V : Type*}

/-- Expansion of one contribution into colour, head, parent and joint-budget counts. -/
theorem rate_expand (s : Shape) (a b m : Nat) (w : Row) :
    rate s a b m w =
    (if b = 0 then w.eqA else 0) + (if b = 1 then w.eqR else 0) + (if b = 2 then w.eqN else 0) +
    (if m = 1 then w.eqOut else 0) + (if m = 2 then (w.inCap : ℤ) else 0) +
    (if m = 1 ∧ b = 0 then (if active s a then 2*(w.budget : ℤ)-(w.hit : ℤ) else 0) else 0) +
    (if m = 2 ∧ b ≠ 3 then (if active s a then 3*(w.budget : ℤ) else 0) else 0) := by
  by_cases act : active s a = true <;> by_cases m1 : m = 1 <;> by_cases m2 : m = 2 <;>
    by_cases b0 : b = 0 <;> by_cases b1 : b = 1 <;> by_cases b2 : b = 2 <;>
      by_cases b3 : b = 3 <;> simp_all [rate] <;> ring

/-- A signed combination of the colour and degree equalities and nonnegative multiples
of the three upper bounds is nonpositive on the full population. -/
theorem population_le (s : Shape) (B : Finset V) (col mode : V → Nat) (a : Nat) (w : Row)
    (cards : ∀ i < 3, (B.filter (fun x => col x = i)).card = size s i)
    (out : ((B.filter (fun x => mode x = 1)).card : ℤ) + (if a = 3 then 1 else 0) = s.degree)
    (inc : ((B.filter (fun x => mode x = 2)).card : ℤ) + (if a = 0 then 1 else 0) ≤ s.maxIn)
    (bud : active s a = true →
      3*((B.filter (fun x => mode x = 2 ∧ col x ≠ 3)).card : ℤ) +
      2*((B.filter (fun x => mode x = 1 ∧ col x = 0)).card : ℤ) + 4 ≤ 3*(s.neutrals : ℤ))
    (hit : active s a = true → 1 ≤ ((B.filter (fun x => mode x = 1 ∧ col x = 0)).card : ℤ)) :
    bias s a w + ∑ x ∈ B, rate s a (col x) (mode x) w ≤ 0 := by
  simp_rw [rate_expand,sum_add_distrib,←sum_filter]
  simp only [sum_const,nsmul_eq_mul,cards 0 (by decide),cards 1 (by decide),cards 2 (by decide)]
  have e := congrArg (fun z : ℤ => z*w.eqOut) out
  have i := mul_le_mul_of_nonneg_right inc (show 0 ≤ (w.inCap : ℤ) by positivity)
  by_cases live : active s a = true
  · have b := mul_le_mul_of_nonneg_right (bud live) (show 0 ≤ (w.budget : ℤ) by positivity)
    have h := mul_le_mul_of_nonneg_right (hit live) (show 0 ≤ (w.hit : ℤ) by positivity)
    simp [bias,live,size]
    nlinarith only [i,b,e,h]
  · simp [bias,live,size]
    nlinarith only [i,e]

end CH.CompromiseGeneric.BudgetTable
