import LeanCH.CompromiseSeven

namespace CH.TriangleWeights
open Finset CH.CompromiseSeven

variable {V I : Type*} [Fintype V] [Fintype I]
variable {A : V → V → Prop} [DecidableRel A]

/-- Any set of marked vertices with equal indegrees and equal outdegrees
satisfies this exact identity for arbitrary integer prices on the marks. -/
theorem column_balance (m : I → V) (p q : I → ℤ) {h d : ℕ}
    (parents : ∀ i, (inN A (m i)).card=h) (heads : ∀ i, (outN A (m i)).card=d) :
    (∑ x, ∑ i, ((if A x (m i) then p i else 0)+(if A (m i) x then q i else 0))) =
      (h : ℤ)*(∑ i, p i)+(d : ℤ)*(∑ i, q i) := by
  rw [sum_comm, mul_sum, mul_sum, ←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_add_distrib]
  have left : (∑ x, if A x (m i) then p i else 0)=(h : ℤ)*p i := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    exact congrArg (fun n : ℕ => (n : ℤ)*p i) (parents i)
  have right : (∑ x, if A (m i) x then q i else 0)=(d : ℤ)*q i := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    exact congrArg (fun n : ℕ => (n : ℤ)*q i) (heads i)
  rw [left,right]

/-- A positive column cannot be compensated if every other column has
nonnegative price and the marked rows have nonpositive aggregate price. -/
theorem exclude_by_columns (m : I → V) (p q : I → ℤ) {h d : ℕ}
    (parents : ∀ i, (inN A (m i)).card=h) (heads : ∀ i, (outN A (m i)).card=d)
    (budget : (h : ℤ)*(∑ i, p i)+(d : ℤ)*(∑ i, q i)≤0)
    (ok : ∀ x, 0≤∑ i, ((if A x (m i) then p i else 0)+(if A (m i) x then q i else 0)))
    (hit : ∃ x, 0<∑ i, ((if A x (m i) then p i else 0)+(if A (m i) x then q i else 0))) : False := by
  obtain ⟨x,hx⟩ := hit
  have low := single_le_sum (s:=univ) (fun u _ => ok u) (mem_univ x)
  rw [column_balance m p q parents heads] at low
  omega

end CH.TriangleWeights

/-- info: 'CH.TriangleWeights.exclude_by_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TriangleWeights.exclude_by_columns
