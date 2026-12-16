import checkpoints.direct_capstone.DirectCH.LoadGroups

/-! # One-step transport with arbitrary vector prices on arrivals -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

namespace Transport
variable {V ι : Type} [DecidableEq V] [Fintype ι]
  {D : V → V → Prop} [DecidableRel D] {S : Finset V}
  {v x : V → ι → ℝ} {z : V → ℝ} {p f : V → V} {e : V → Finset V}

def prod (v x : V → ι → ℝ) (i j : V) : ℝ := ∑ t, v i t * x j t
def size (v : V → ι → ℝ) (S : Finset V) := ∑ i ∈ S, prod v v i i
def total (v : V → ι → ℝ) (S : Finset V) := ∑ i ∈ S, ∑ k ∈ S, prod v v i k

def self (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (S : Finset V) :=
  ∑ i ∈ S, score D (prod v v i) S i

def gaps (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (S : Finset V) :=
  ∑ i ∈ S, gap D (prod v v i) S i

def costs (D : V → V → Prop) [DecidableRel D] (v x : V → ι → ℝ) (S : Finset V)
    (i j : V) := prod v x i j + 3 * ∑ k ∈ S, if D j k then prod v v i k else 0

def Below (D : V → V → Prop) [DecidableRel D] (v x : V → ι → ℝ)
    (S : Finset V) (z : V → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i = j ∨ D i j → z i ≤ costs D v x S i j

/-- The same price vector x j is charged once even if many sources use j. -/
def Test (D : V → V → Prop) [DecidableRel D] (S : Finset V) :=
  ∀ (ι : Type) [Fintype ι] (v x : V → ι → ℝ), (∀ i j, 0 ≤ prod v v i j) →
    ∀ z, Below D v x S z →
    2 * (self D v S + ∑ i ∈ S, z i) ≤ 4 * total v S + size x S - size v S

omit [DecidableEq V] in
theorem prod_symm (v : V → ι → ℝ) (i j : V) : prod v v i j = prod v v j i :=
  sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq V] in
theorem total_sq (v : V → ι → ℝ) (S : Finset V) :
    total v S = ∑ t, (∑ i ∈ S, v i t) ^ 2 := by
  simp only [total,prod,sq,sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => mul_comm _ _

theorem count (hf : IsQFree D 3) (v : V → ι → ℝ) (S : Finset V) :
    2 * self D v S + gaps D v S = 3 * total v S := by
  let r (i j) := prod v v i j
  have rev : self D v S = ∑ i ∈ S, score (fun j k => D k j) (r i) S i := by
    simp only [self,score,sum_add_distrib,← mul_sum,r]
    congr 2
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [prod_symm v j i]
  rw [two_mul]
  conv_lhs => lhs; rhs; rw [rev]
  unfold self gaps total
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : prod v v i i = ∑ j ∈ S, if j = i then prod v v i j else 0 := by simp [hi]
  simp only [score,gap,r,h,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : j = i
  · subst j
    simp [isQFree_irrefl (by decide : 1 ≤ 3) hf i]
    ring
  by_cases a : D i j
  · simp [eq,a,isQFree_asym (by decide : 2 ≤ 3) hf a]
  by_cases b : D j i <;> simp [eq,a,b]

def shift (v : V → ι → ℝ) (e : V → Finset V) (S : Finset V) :=
  ∑ i ∈ S, charge (prod v v i) e i

theorem Test.form (h : Test D S) (hf : IsQFree D 3) (nn : ∀ i j, 0 ≤ prod v v i j)
    (lo : Below D v x S z) :
    2 * ∑ i ∈ S, z i ≤ total v S + size x S + gaps D v S - size v S := by
  linarith only [h ι v x nn z lo, count hf v S]

private theorem part (hf : IsQFree D 3) (nn : ∀ i j, 0 ≤ prod v v i j)
    (safe : Safe D S p e) (rows : Below D v x S z) (a : V)
    (child : Test D (group S p a)) :
    2 * total v (group S p a) ≤ ∑ i ∈ group S p a,
      (2 * (gap D (prod v v i) S i - charge (prod v v i) e i +
       score D (prod v v i) S i - z i) + prod x x i i - prod v v i i) := by
  let P := group S p a
  let u i := z i - (score D (prod v v i) S i - score D (prod v v i) P i +
    (gap D (prod v v i) S i - gap D (prod v v i) P i) - charge (prod v v i) e i)
  have small : Below D v x P u := by
    intro i hi j hj step
    have old := rows i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 step
    have le := safe.compare hf (nn i) hi hj step
    unfold u P costs
    unfold costs at old
    unfold score at le ⊢
    linarith only [old, le]
  have eq := count hf v P
  have aux := child ι v x nn u small
  change 2 * total v P ≤ ∑ i ∈ P, _
  simp only [u, sum_add_distrib, sum_sub_distrib, ← mul_sum] at aux ⊢
  unfold gaps self at eq
  unfold self size at aux
  linarith only [aux,eq]

variable [Fintype V]

theorem sources (hf : IsQFree D 3) (nn : ∀ i j, 0 ≤ prod v v i j)
    (safe : Safe D S p e) (rows : Below D v x S z)
    (children : ∀ a, Test D (group S p a)) :
    2 * (∑ a, total v (group S p a)) ≤
      2 * (gaps D v S - shift v e S + self D v S - ∑ i ∈ S, z i) + size x S - size v S := by
  rw [mul_sum]
  apply (sum_le_sum fun a _ => part hf nn safe rows a (children a)).trans
  have eq := group_total S p (fun i =>
    (2 * (gap D (prod v v i) S i - charge (prod v v i) e i +
      score D (prod v v i) S i - z i) + prod x x i i - prod v v i i))
  unfold mass at eq
  rw [eq]
  simp only [gaps,shift,self,size,sum_sub_distrib,sum_add_distrib,← mul_sum,le_refl]

end Transport

end
end LeanCH.DirectCapstone.LoadCollision
