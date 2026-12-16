import checkpoints.direct_capstone.DirectCH.GramTargets
import checkpoints.direct_capstone.DirectCH.LoadCycles
import checkpoints.direct_capstone.DirectCH.PhiVectorSPN

/-! # From transport to the shifted ball, including the margin at the natural shift -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

namespace Transport
variable {V ι : Type} [DecidableEq V] [Fintype ι]
  {D : V → V → Prop} [DecidableRel D] {S : Finset V}
  {v x : V → ι → ℝ} {z : V → ℝ} {p f : V → V} {e : V → Finset V}

variable [Fintype V]

/-- The certificate may be computed after both vector families are known. -/
def Repair (D : V → V → Prop) [DecidableRel D] (S : Finset V) (v x : V → ι → ℝ) :=
  ∃ (p f : V → V) (e : V → Finset V), Safe D S p e ∧
    (∀ a, group S p a ⊂ S) ∧ (∀ i ∈ S, f i ∈ S) ∧ (∀ i ∈ S, i = f i ∨ D i (f i)) ∧
    2 * demand D v S f + (∑ a, total v (group S f a)) ≤
      (∑ a, total v (group S p a)) + gaps D v S - size v S + shift v e S + errorSq v x S f

def Blocked (D : V → V → Prop) (S : Finset V) :=
  ∃ i ∈ S, ∃ j ∈ S, D i j ∧ ∀ k ∈ S, D i k → ∃ y ∈ S, D i y ∧ D k y

theorem test_of_repairs (hf : IsQFree D 3)
    (rule : ∀ U : Finset V, Blocked D U → ∀ (ι : Type) [Fintype ι] (v x : V → ι → ℝ),
      (∀ i j, 0 ≤ prod v v i j) → Repair D U v x) (S : Finset V) :
    Test D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro ι _ v x nn z rows
    by_cases bad : Blocked D S
    · obtain ⟨p,f,e,safe,proper,hit,adj,cap⟩ := rule S bad ι v x nn
      exact combine hf nn safe rows hit adj (fun a => ih _ (proper a)) cap
    unfold Blocked at bad
    push Not at bad
    have pick (i : V) : ∃ j, i ∈ S → j ∈ S ∧ (i = j ∨ D i j) ∧
        ∀ k ∈ S, D i k → ¬D j k := by
      by_cases out : ∃ k ∈ S, D i k
      · by_cases hi : i ∈ S
        · obtain ⟨k,hk,ik⟩ := out
          obtain ⟨j,hj,ij,last⟩ := bad i hi k hk ik
          exact ⟨j,fun _ => ⟨hj,.inr ij,last⟩⟩
        exact ⟨i,fun h => (hi h).elim⟩
      exact ⟨i,fun hi => ⟨hi,.inl rfl,fun k hk a => (out ⟨k,hk,a⟩).elim⟩⟩
    choose f get using pick
    exact uncovered hf nn rows (fun i hi => (get i hi).1)
      (fun i hi => (get i hi).2.1) (fun i hi => (get i hi).2.2) ih

theorem test_of_acyclic (hf : IsQFree D 3) (acyc : OutAcyclic D) (S : Finset V) :
    Test D S := by
  apply test_of_repairs hf _ S
  rintro U ⟨i,_,j,hj,ij,all⟩
  obtain ⟨k,hk,stop⟩ := acyc i (U.filter (D i)) ⟨j,mem_filter.mpr ⟨hj,ij⟩⟩
    (fun _ h => (mem_filter.mp h).2)
  obtain ⟨y,hy,a,b⟩ := all k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  exact (stop y (mem_filter.mpr ⟨hy,a⟩) b).elim

def ball (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (t : ι → ℝ) (i : V) (k : ι) :=
  t k - 3 * ∑ j ∈ outN D i, v j k

omit [DecidableEq V] in
theorem ball_cost (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ)
    (t : ι → ℝ) (i j : V) :
    costs D v (ball D v t) univ i j = ∑ k, v i k * t k := by
  unfold costs prod ball
  rw [← sum_filter]
  change (∑ k, v i k * (t k - 3 * ∑ l ∈ outN D j, v l k)) +
    3 * (∑ l ∈ outN D j, ∑ k, v i k * v l k) = _
  rw [sum_comm (s := outN D j),mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [← mul_sum]; ring

omit [DecidableEq V] in
theorem Test.shift (h : Test D univ) (nn : ∀ i j, 0 ≤ prod v v i j) (t : ι → ℝ) :
    2 * (self D v univ + ∑ k, (∑ i, v i k) * t k) ≤
    4 * total v univ + size (ball D v t) univ - size v univ := by
  have bound := h ι v (ball D v t) nn (fun i => ∑ k, v i k * t k)
    (fun i _ j _ _ => (ball_cost D v t i j).ge)
  rwa [sum_comm (s := (univ : Finset V)) (f := fun i k => v i k * t k),
    show (∑ k, ∑ i, v i k * t k) = ∑ k, (∑ i, v i k) * t k by simp only [sum_mul]] at bound

omit [DecidableEq V] in
theorem Test.slice (h : Test D univ) (nn : ∀ i j, 0 ≤ prod v v i j) :
    (∑ i, ∑ k, (v i k - ball D v (fun t => ∑ j, v j t) i k) ^ 2) ≤
    2 * vectorNormUsq 3 D v := by
  let x := ball D v (fun k => ∑ j, v j k)
  have unit (i j) : costs D v x univ i j = ∑ k, prod v v i k := by
    unfold x
    rw [ball_cost]
    simp only [prod,mul_sum]
    rw [sum_comm]
  have id : (∑ i, prod v x i i) = total v univ - self D v univ + size v univ := by
    unfold total self size
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have a := unit i i
    unfold costs at a
    unfold score
    linarith only [a]
  have eq : vectorNormUsq 3 D v = size x univ - size v univ := by
    simp [vectorNormUsq,size,prod,x,ball,sq]
  have bound := h ι v x nn (fun i => ∑ j, prod v v i j)
    (fun i _ j _ _ => (unit i j).ge)
  change 2 * (self D v univ + total v univ) ≤ _ at bound
  have gap : (∑ i, ∑ k, (v i k - x i k) ^ 2) =
      size v univ - 2 * (∑ i, prod v x i i) + size x univ := by
    simp only [size,prod,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  rw [eq]
  exact gap.trans_le (by linarith only [id,bound])

end Transport

end
end LeanCH.DirectCapstone.LoadCollision
