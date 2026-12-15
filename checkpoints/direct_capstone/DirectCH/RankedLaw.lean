import checkpoints.direct_capstone.DirectCH.RankedPivot
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # One linear certificate for all nonnegative vertex weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Ranked
open Endpoint
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {p : V → V → ℕ} {w z : V → ℝ} {y : V → V → V → ℝ}

def base (D : V → V → Prop) [DecidableRel D] (l j : V) : ℝ :=
  (if D j l then 1 else 0) - 2 * (if D l j then 1 else 0)

def mark (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ) (l k i j : V) : ℝ :=
  if j ∈ collect D 3 1 p l k i then 1 else 0

/-- A row of the compact certificate. An action specifies its pivot
and its priority order together. The budget can be divided afresh
for each incoming arc of that pivot. -/
def term (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ) (l : V)
    (b : ℝ) (s : V → V → ℝ) (j : V) :=
  b * base D l j + ∑ k ∈ inN D l, ∑ i, s k i * mark D p l k i j

def entry (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ)
    (z : V → ℝ) (y : V → V → V → ℝ) (l j : V) :=
  term D p l (z l) (y l) j

/-- Each pivot l splits the same budget independently at every k.
The column inequalities are linear in all of the budgets and shares. -/
structure Certificate (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ)
    (z : V → ℝ) (y : V → V → V → ℝ) : Prop where
  nn : ∀ l, 0 ≤ z l
  unit : ∑ l, z l = 1
  pos : ∀ l k i, 0 ≤ y l k i
  cap : ∀ l, ∀ k ∈ inN D l, (∑ i, y l k i) ≤ z l
  pays : ∀ j, 0 ≤ ∑ l, entry D p z y l j

def Robust (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ) : Prop :=
  ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → ∃ l, 0 ≤ balance D p w l

omit [DecidableEq V] in
lemma base_sum (D : V → V → Prop) [DecidableRel D] (l : V) (w : V → ℝ) :
    (∑ j, base D l j * w j) = (∑ j ∈ inN D l, w j) - 2 * ∑ j ∈ outN D l, w j := by
  simp only [base,inN,outN,sum_filter,sub_mul,mul_assoc,ite_mul,one_mul,zero_mul,
    sum_sub_distrib,← mul_sum]

lemma mark_sum (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ) (l k i : V)
    (w : V → ℝ) :
    (∑ j, mark D p l k i j * w j) = ∑ j ∈ collect D 3 1 p l k i, w j := by
  simp [mark,ite_mul]

section
variable {I : Type} [Fintype I] {P : I → V → V → ℕ} {v : I → V}
  {b : I → ℝ} {s : I → V → V → ℝ}

/-- The incidence data P and v are fixed. The winning action can
depend on the vertex prices. A pivot can occur with several orders. -/
def Flexible (D : V → V → Prop) [DecidableRel D] (P : I → V → V → ℕ) (v : I → V) :=
  ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → ∃ a, 0 ≤ balance D (P a) w (v a)

structure Joint (D : V → V → Prop) [DecidableRel D] (P : I → V → V → ℕ) (v : I → V)
    (b : I → ℝ) (s : I → V → V → ℝ) : Prop where
  nn : ∀ a, 0 ≤ b a
  unit : ∑ a, b a = 1
  pos : ∀ a k i, 0 ≤ s a k i
  cap : ∀ a, ∀ k ∈ inN D (v a), (∑ i, s a k i) ≤ b a
  pays : ∀ j, 0 ≤ ∑ a, term D (P a) (v a) (b a) (s a) j

theorem Joint.test (c : Joint D P v b s) : Flexible D P v := by
  intro w nw
  have paid (l : I) (k : V) (hk : k ∈ inN D (v l)) :
      (∑ i, s l k i * ∑ j ∈ collect D 3 1 (P l) (v l) k i, w j) ≤
        b l * reward D 3 1 (P l) w (v l) k := by
    obtain ⟨_,_,hi⟩ := reward_max D 3 1 (P l) w (v l) k
    have nn := (sum_nonneg (s := collect D 3 1 (P l) (v l) k (v l)) (fun j _ => nw j)).trans (hi (v l))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (c.cap l k hk) nn)
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (c.pos l k i)
  have row (l : I) : (∑ j, term D (P l) (v l) (b l) (s l) j * w j) ≤ b l * balance D (P l) w (v l) := by
    unfold term
    simp only [add_mul,sum_mul,mul_assoc,sum_add_distrib,← mul_sum,base_sum]
    rw [sum_comm (s := univ) (t := inN D (v l))]
    have eq (k : V) :
        (∑ j, ∑ i, s l k i * (mark D (P l) (v l) k i j * w j)) =
        ∑ i, s l k i * ∑ j ∈ collect D 3 1 (P l) (v l) k i, w j := by
      rw [sum_comm]
      simp only [← mul_sum,mark_sum]
    simp_rw [eq]
    have total := sum_le_sum (s := inN D (v l)) (paid l)
    rw [← mul_sum] at total
    unfold balance
    linarith only [total]
  have nonneg : 0 ≤ ∑ l, b l * balance D (P l) w (v l) := by
    refine le_trans ?_ (sum_le_sum (s := univ) fun l _ => row l)
    rw [sum_comm]
    exact sum_nonneg fun j _ => by rw [← sum_mul]; exact mul_nonneg (c.pays j) (nw j)
  by_contra! bad
  obtain ⟨l,_,nz⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, b i ≠ 0 by rw [c.unit]; norm_num)
  exact nonneg.not_gt (sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos
    (c.nn i) (bad i).le) ⟨l,mem_univ l,mul_neg_of_pos_of_neg ((c.nn l).lt_of_ne nz.symm) (bad l)⟩)

variable [Nonempty V] [Nonempty I]

theorem flexible_iff (D : V → V → Prop) [DecidableRel D] (P : I → V → V → ℕ) (v : I → V) :
    Flexible D P v ↔ ∃ b s, Joint D P v b s := by
  refine ⟨fun ok => ?_,fun ⟨_,_,c⟩ => c.test⟩
  let M (a : I × (V → V)) (j : V) :=
    base D (v a.1) j + ∑ k ∈ inN D (v a.1), mark D (P a.1) (v a.1) k (a.2 k) j
  have test (w : V → ℝ) (nw : ∀ i, 0 ≤ w i) : ∃ a, 0 ≤ ∑ j, M a j * w j := by
    obtain ⟨l,good⟩ := ok w nw
    choose f best _ using reward_max D 3 1 (P l) w (v l)
    refine ⟨(l,f),?_⟩
    simp only [M,add_mul,sum_add_distrib,sum_mul,base_sum]
    rw [sum_comm (s := univ) (t := inN D (v l))]
    simp_rw [mark_sum,best]
    unfold balance at good
    linarith only [good]
  obtain ⟨a,na,unit,pays⟩ := (Endpoint.minimax M).mp test
  let z (l : I) := ∑ f, a (l,f)
  let y (l : I) (k : V) := marginal (fun f : V → V => f k) (fun f => a (l,f))
  refine ⟨z,y,fun l => sum_nonneg (fun f _ => na _),?_,
    fun l k => marginal_nonneg _ (fun _ => na _),fun l k _ => (marginal_sum _ _).le,?_⟩
  · rw [Fintype.sum_prod_type] at unit
    exact unit
  intro j
  have h := pays j
  rw [Fintype.sum_prod_type] at h
  refine h.trans_eq (sum_congr rfl fun l _ => ?_)
  simp only [M,term,z,y,marginal_eval,mul_add,sum_add_distrib,sum_mul,mul_sum]
  rw [sum_comm (s := univ) (t := inN D (v l))]

end

theorem Certificate.test (c : Certificate D p z y) : Robust D p :=
  Joint.test (P := fun _ : V => p) (v := id) (b := z) (s := y)
    ⟨c.nn,c.unit,c.pos,c.cap,c.pays⟩

variable [Nonempty V]

theorem robust_iff (D : V → V → Prop) [DecidableRel D] (p : V → V → ℕ) :
    Robust D p ↔ ∃ z y, Certificate D p z y := by
  refine ⟨fun ok => ?_,fun ⟨_,_,c⟩ => c.test⟩
  obtain ⟨z,y,c⟩ := (flexible_iff D (fun _ : V => p) id).mp ok
  exact ⟨z,y,c.nn,c.unit,c.pos,c.cap,c.pays⟩

theorem Robust.one (h : Robust D p) (f : UnitLoads.ShiftFirst D 3) : One D := by
  obtain ⟨l,le⟩ := h _ (fun i => (PathPrune.forward_exact f i).1.le)
  exact ⟨p,l,(by norm_num : (-1 : ℝ) < 0).trans_le le⟩

end Ranked

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open SquareLift.Ranked UnitLoads

/-- A compact certificate may be chosen before the vertex weights,
on either orientation. -/
theorem literal_CH3_of_ranked_laws
    (rule : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D 3 → ShortReturnComplete D 3 →
      (∃ p z y, Certificate D p z y) ∨ (∃ p z y, Certificate (revAdj D) p z y)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_pivot_rule
  intro m hm D _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rcases rule m hm D first sat with ⟨p,_,_,c⟩|⟨p,_,_,c⟩
  · exact .inl (c.test.one first)
  exact .inr (c.test.one first.reverse)

end LeanCH.DirectCapstone
