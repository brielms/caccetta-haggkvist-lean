import checkpoints.direct_capstone.DirectCH.SoleEscape

/-! # One aggregate inequality at a lightest deletion -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Donor
open Endpoint
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {x : V} {w z : V → ℝ}

/-- The last column may be paid out of all unused capacity combined. -/
def Aggregate (D : V → V → Prop) [DecidableRel D] (x : V) : Prop :=
  ∃ z, Child D x z ∧ 0 ≤ ∑ j, slack D z j

def Away (D : V → V → Prop) [DecidableRel D] (x : V) : Prop :=
  ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w x ≤ w i) →
    ∃ i, i ≠ x ∧ w i + 3 * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j

omit [DecidableEq V] in
theorem aggregate_iff_degree :
    Aggregate D x ↔ ∃ z, Child D x z ∧
      1 + 3 * (∑ i, z i * ((outN D i).card : ℝ)) ≤ Fintype.card V := by
  unfold Aggregate
  apply exists_congr
  intro p
  apply and_congr_right
  intro c
  have h := test_slack D p (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,mul_add,
    mul_left_comm (p _) (3 : ℝ),sum_add_distrib,← mul_sum,c.mass] at h
  constructor <;> intro le <;> linarith only [le,h]

omit [DecidableEq V] in
theorem Aggregate.away (r : Aggregate D x) : Away D x := by
  obtain ⟨p,c,total⟩ := r
  intro w nw least
  have cmp : 0 ≤ ∑ j, slack D p j * w j := by
    have base := mul_nonneg total (nw x)
    rw [sum_mul] at base
    refine base.trans (sum_le_sum fun j _ => ?_)
    by_cases eq : j = x
    · subst j
      exact le_rfl
    exact mul_le_mul_of_nonneg_left (least j) (c.pays j eq)
  rw [test_slack,sub_nonneg] at cmp
  by_contra! no
  have le (i) (ne : p i ≠ 0) := no i (show i ≠ x from fun e => ne (e.symm ▸ c.zero))
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, p i ≠ 0 by rw [c.mass]; norm_num)
  have lt : (∑ i, p i * (∑ j, w j)) <
      ∑ i, p i * (w i + 3 * ∑ j ∈ outN D i, w j) := by
    refine sum_lt_sum ?_ ⟨i,hi,mul_lt_mul_of_pos_left (le i ne) ((c.nn i).lt_of_ne ne.symm)⟩
    intro k _
    by_cases h : p k = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (le k h).le (c.nn k)
  rw [← sum_mul,c.mass,one_mul] at lt
  exact lt.not_ge cmp

lemma initial_eval (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :
    ∑ j, initial D i j * w j = (∑ j, w j) - (w i + 3 * ∑ j ∈ outN D i, w j) := by
  simp only [initial,sub_mul,one_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq,mem_univ,ite_true,← mul_sum,outN,sum_filter]
  ring

/-- Exactly the cone of nonnegative weights minimized at x.
The x-column in the dual game tests the constant weight. -/
theorem aggregate_iff_away : Aggregate D x ↔ Away D x := by
  refine ⟨Aggregate.away,fun ok => ?_⟩
  let _ : Nonempty V := ⟨x⟩
  obtain ⟨u,ux,_⟩ := ok (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
  let I := {i : V // i ≠ x}
  let _ : Nonempty I := ⟨⟨u,ux⟩⟩
  let f (i : I) := i.val
  let M (i : I) (j : V) :=
    (if j = x then ∑ k, initial D (f i) k else 0) +
      if j = x then 0 else initial D (f i) j
  have test (a : V → ℝ) (nn : ∀ j, 0 ≤ a j) : ∃ i, 0 ≤ ∑ j, M i j * a j := by
    let w (j : V) := a x + if j = x then 0 else a j
    have low (j : V) : w x ≤ w j := by
      by_cases e : j = x <;> simp [w,e,nn]
    obtain ⟨i,ix,le⟩ := ok w (fun j => (show 0 ≤ w x by simpa [w] using nn x).trans (low j)) low
    refine ⟨⟨i,ix⟩,?_⟩
    rw [← sub_nonneg,← initial_eval] at le
    simp only [M,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,f]
    simpa only [w,mul_add,sum_add_distrib,← sum_mul,mul_ite,mul_zero] using le
  obtain ⟨p,np,one,pay⟩ := (Endpoint.minimax M).mp test
  let z := marginal f p
  have unit : ∑ i, z i = 1 := (marginal_sum f p).trans one
  have col (j : V) : (∑ i, p i * initial D (f i) j) = slack D z j :=
    (marginal_eval f p (fun k => initial D k j)).symm.trans (initial_sum unit D j)
  refine ⟨z,⟨marginal_nonneg _ np,unit,sum_eq_zero fun i _ => ite_eq_right i.property,?_⟩,?_⟩
  · intro j ne
    simpa only [M,ne,ite_false,zero_add,col] using pay j
  have h := pay x
  simp only [M,ite_true,add_zero,mul_sum] at h
  rw [sum_comm] at h
  simpa only [col] using h

end Donor

end
end LeanCH.DirectCapstone.SquareLift
