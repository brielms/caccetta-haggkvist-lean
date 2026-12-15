import checkpoints.direct_capstone.DirectCH.DonorPrices

/-! # Successor prices and adaptive choices at a single deletion -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Donor
open Endpoint
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {x : V} {z t w : V → ℝ}

def lost (D : V → V → Prop) [DecidableRel D] (x i : V) :=
  (outN D x).filter fun j => ¬ D i j

/-- Only prices on the successors of x matter. Both the deletion
price and a single predecessor may be chosen in response to them. -/
def Respond (D : V → V → Prop) [DecidableRel D] (x : V) : Prop :=
  ∀ w : V → ℝ, (∀ j, 0 ≤ w j) → ∃ z, Child D x z ∧ ∃ i, D i x ∧
    3 * need D x z * (∑ j ∈ lost D x i, w j) ≤ ∑ j ∈ outN D x, slack D z j * w j

omit [DecidableEq V] in
theorem Plan.respond (p : Plan D x z t) (c : Child D x z) (h : (inN D x).Nonempty) :
    Respond D x := by
  intro w nw
  obtain ⟨i,hi,least⟩ := exists_min_image (inN D x) (fun i => ∑ j ∈ lost D x i, w j) h
  refine ⟨z,c,i,mem_inN.mp hi,?_⟩
  have nn : 0 ≤ ∑ j ∈ lost D x i, w j := sum_nonneg fun j _ => nw j
  calc
    _ ≤ 3 * (∑ u, t u) * (∑ j ∈ lost D x i, w j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.enough (by norm_num)) nn
    _ ≤ ∑ u, 3 * t u * (∑ j ∈ lost D x u, w j) := by
      rw [mul_sum _ _ (3 : ℝ),sum_mul]
      refine sum_le_sum fun u _ => ?_
      by_cases e : D u x
      · exact mul_le_mul_of_nonneg_left (least u (mem_inN.mpr e))
          (mul_nonneg (by norm_num) (p.nn u))
      simp [p.only_in u e]
    _ = ∑ j ∈ outN D x, 3 * (∑ u, if D u j then 0 else t u) * w j := by
      simp only [lost,sum_filter,mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun u _ => by
        by_cases e : D u j <;> simp [e]
    _ ≤ _ := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (p.escapes j (mem_outN.mp hj)) (nw j)

omit [DecidableEq V] in
theorem Child.need_le (c : Child D x z) : need D x z ≤ 1 := by
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ (inN D x))
    (f := z) (fun i _ _ => c.nn i)
  rw [c.mass] at le
  unfold need
  apply max_le zero_le_one
  rw [slack,c.zero]
  linarith only [le]

def credit (D : V → V → Prop) [DecidableRel D] (x i j : V) : ℝ :=
  if D i x then (if j = x then 2 else 0) -
    3 * (if j ∈ lost D x i then 1 else 0) else 0

def initial (D : V → V → Prop) [DecidableRel D] (i j : V) : ℝ :=
  1 - (if i = j then 1 else 0) - 3 * (if D i j then 1 else 0)

lemma initial_sum {p : V → ℝ} (mass : ∑ i, p i = 1) (D : V → V → Prop)
    [DecidableRel D] (j : V) : (∑ i, p i * initial D i j) = slack D p j := by
  simp only [initial,mul_sub,mul_one,sum_sub_distrib,
    mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mass,slack,inN,sum_filter,mul_sum,mul_comm (p _) (3 : ℝ)]

lemma credit_sum {p : V → ℝ} (D : V → V → Prop) [DecidableRel D] (x j : V) :
    let d := fun i => if D i x then p i else 0
    (∑ i, p i * credit D x i j) = (if j = x then 2 * ∑ i, d i else 0) -
      (if D x j then 3 * (∑ i, if D i j then 0 else d i) else 0) := by
  intro d
  have key (i : V) : p i * credit D x i j =
      (if j = x then 2 * d i else 0) - (if D x j then 3 * (if D i j then 0 else d i) else 0) := by
    by_cases hi : D i x <;> by_cases hj : D x j <;> by_cases hij : D i j <;>
      by_cases eq : j = x <;> simp [credit,lost,mem_outN,hi,hj,hij,eq,d,mul_comm]
  simp_rw [key]
  rw [sum_sub_distrib]
  by_cases h : j = x <;> by_cases e : D x j <;> simp only [h,e,ite_true,ite_false,
    sum_const_zero,← mul_sum] <;> simp_all only [ite_true,ite_false,sum_const_zero,← mul_sum]

/-- At most one unit needs to be sent. The game can offer the
choice of sending one unit, or doing nothing, at each pure action. -/
theorem Respond.reply (hf : IsQFree D 3) (r : Respond D x)
    (nw : ∀ j, 0 ≤ w j) :
    ∃ u z, Child D x z ∧ 0 ≤ ∑ j, (slack D z j + credit D x u j) * w j := by
  obtain ⟨a,c,i,ix,ok⟩ := r w nw
  have xx := isQFree_irrefl (by decide : 1 ≤ 3) hf x
  let cost := ∑ j ∈ lost D x i, w j
  have small : (∑ j ∈ outN D x, slack D a j * w j) ≤
      ∑ j ∈ univ.erase x, slack D a j * w j := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_erase.mpr ⟨fun e => xx (by subst j; exact mem_outN.mp hj),mem_univ j⟩
    exact fun j hj _ => mul_nonneg (c.pays j (mem_erase.mp hj).1) (nw j)
  have base : need D x a * (3 * cost - 2 * w x) ≤ ∑ j, slack D a j * w j := by
    rw [← sum_erase_add _ _ (mem_univ x)]
    have price := mul_le_mul_of_nonneg_right
      (show -slack D a x / 2 ≤ need D x a from le_max_right _ _) (nw x)
    change 3 * need D x a * cost ≤ _ at ok
    linarith only [ok,small,price]
  by_cases h : 2 * w x ≤ 3 * cost
  · refine ⟨x,a,c,?_⟩
    simp only [credit,xx,ite_false,add_zero]
    exact (mul_nonneg (le_max_left _ _) (sub_nonneg.mpr h)).trans base
  refine ⟨i,a,c,?_⟩
  have loss : (∑ j, credit D x i j * w j) = 2 * w x - 3 * cost := by
    simp only [credit,ix,ite_true,sub_mul,ite_mul,zero_mul,mul_assoc,one_mul,
      sum_sub_distrib,sum_ite_eq',mem_univ,← mul_sum,sum_ite_mem,univ_inter,cost]
  simp only [add_mul,sum_add_distrib,loss]
  have le := mul_le_mul_of_nonpos_right c.need_le (sub_nonpos.mpr (le_of_not_ge h))
  linarith only [base,le]

/-- The actual dual has just two pure choices. One survivor supplies the
initial price, and independently one vertex offers to send a unit. -/
theorem Respond.plan (hf : IsQFree D 3) (r : Respond D x) :
    ∃ z t, Child D x z ∧ Plan D x z t := by
  let _ : Nonempty V := ⟨x⟩
  obtain ⟨_,_,u,ux,_⟩ := r (fun _ => 0) (fun _ => le_rfl)
  let I := {i : V // i ≠ x}
  let _ : Nonempty I := ⟨⟨u,fun h => isQFree_irrefl (by decide : 1 ≤ 3) hf x (h ▸ ux)⟩⟩
  let f (a : I × V) : V := a.1.val
  let M (a : I × V) (j : V) := initial D (f a) j + credit D x a.2 j
  have pure (w : V → ℝ) (nw : ∀ j, 0 ≤ w j) : ∃ a, 0 ≤ ∑ j, M a j * w j := by
    obtain ⟨v,z,c,ok⟩ := r.reply hf nw
    let g i := ∑ j, (initial D i j + credit D x v j) * w j
    have avg : 0 ≤ ∑ i, z i * g i := by
      simp only [g,mul_sum,← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul,mul_add,sum_add_distrib,← sum_mul,initial_sum c.mass,c.mass,one_mul]
      exact ok
    obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, z i ≠ 0 by rw [c.mass]; norm_num)
    by_contra! no
    have bad (k : V) (nz : z k ≠ 0) : g k < 0 :=
      no (⟨k,fun e => nz (e.symm ▸ c.zero)⟩,v)
    apply avg.not_gt
    apply sum_neg' _ ⟨i,hi,mul_neg_of_pos_of_neg ((c.nn i).lt_of_ne ne.symm) (bad i ne)⟩
    intro k _
    by_cases h : z k = 0
    · simp [h]
    exact mul_nonpos_of_nonneg_of_nonpos (c.nn k) (bad k h).le
  obtain ⟨p,np,unit,pay⟩ := (Endpoint.minimax M).mp pure
  let z := marginal f p
  let s := marginal Prod.snd p
  let t (i : V) := if D i x then s i else 0
  have mass : ∑ j, z j = 1 := (marginal_sum f p).trans unit
  have nn (i : V) : 0 ≤ t i := by
    unfold t
    split
    · exact marginal_nonneg _ np _
    exact le_rfl
  have bound (j : V) : 0 ≤ slack D z j + ((if j = x then 2 * ∑ i, t i else 0) -
      (if D x j then 3 * (∑ i, if D i j then 0 else t i) else 0)) := by
    have h := pay j
    simp only [M,mul_add,sum_add_distrib] at h
    rw [← marginal_eval f p (fun i => initial D i j),
      ← marginal_eval Prod.snd p (fun i => credit D x i j)] at h
    rw [initial_sum mass,credit_sum] at h
    exact h
  have off (j : V) (ne : j ≠ x) :
      (if D x j then 3 * (∑ i, if D i j then 0 else t i) else 0) ≤ slack D z j := by
    have le := bound j
    rw [ite_eq_right ne,zero_sub,← sub_eq_add_neg] at le
    exact sub_nonneg.mp le
  refine ⟨z,t,⟨fun _ => marginal_nonneg _ np _,mass,?_,?_⟩,
    ⟨nn,fun _ e => ite_eq_right e,?_,?_⟩⟩
  · exact sum_eq_zero fun a _ => ite_eq_right a.1.property
  · intro j ne
    refine le_trans ?_ (off j ne)
    split
    · exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => by split <;> [exact le_rfl; exact nn i])
    exact le_rfl
  · have h := bound x
    rw [ite_eq_left rfl,ite_eq_right (isQFree_irrefl (by decide : 1 ≤ 3) hf x)] at h
    exact max_le (sum_nonneg fun i _ => nn i) (by linarith only [h])
  intro j hj
  have ne : j ≠ x := by rintro rfl; exact isQFree_irrefl (by decide : 1 ≤ 3) hf _ hj
  simpa only [hj,ite_true] using off j ne

theorem respond_iff (hf : IsQFree D 3) (h : (inN D x).Nonempty) :
    Respond D x ↔ ∃ z t, Child D x z ∧ Plan D x z t :=
  ⟨Respond.plan hf,fun ⟨_,_,c,p⟩ => p.respond c h⟩

end Donor

end
end LeanCH.DirectCapstone.SquareLift
