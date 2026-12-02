import LeanCH.CompromiseWeighted

namespace CH.TrianglePayment.Skew
open Finset CH.CompromiseSeven CH.CompromiseWeighted
variable {V : Type*} [Fintype V] {A : V → V → Prop} [DecidableRel A]

def drift (A : V → V → Prop) [DecidableRel A] (p : V → ℝ) (x : V) : ℝ :=
  p x*(inWeight A p x-outWeight A p x)

def score (A : V → V → Prop) [DecidableRel A] (p : V → ℝ) (x : V) : ℝ :=
  outWeight A (drift A p) x-inWeight A (drift A p) x

/-- The weighted mean column score is the exact squared imbalance of the
mark weights. No balance equation or graph-order bound is used. -/
theorem variance (p : V → ℝ) : (∑ x,p x*score A p x)=
    ∑ x,p x*(inWeight A p x-outWeight A p x)^2 := by
  have forward : (∑ x,p x*outWeight A (drift A p) x)=∑ x,drift A p x*inWeight A p x :=
    weighted_double_count A p (drift A p)
  have backward : (∑ x,drift A p x*outWeight A p x)=∑ x,p x*inWeight A (drift A p) x :=
    weighted_double_count A (drift A p) p
  simp only [score,mul_sub,sum_sub_distrib]
  rw [forward,←backward,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _; dsimp [drift]; ring

/-- The same score has zero unweighted total if the ambient degree
difference is constant on marks with positive weight. -/
theorem unweighted (p : V → ℝ) (nn : ∀ x,0≤p x) (c : ℝ)
    (degrees : ∀ x,0<p x → ((inN A x).card:ℝ)-(outN A x).card=c) :
    (∑ x,score A p x)=0 := by
  have forward := weighted_double_count A (fun _ => (1:ℝ)) (drift A p)
  have backward := weighted_double_count A (drift A p) (fun _ => (1:ℝ))
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at forward backward
  change (∑ x,outWeight A (drift A p) x)=(∑ x,drift A p x*((inN A x).card:ℝ)) at forward
  change (∑ x,drift A p x*((outN A x).card:ℝ))=(∑ x,inWeight A (drift A p) x) at backward
  have zero : (∑ x,drift A p x)=0 := by
    have e : (∑ x,p x*outWeight A p x)=∑ x,p x*inWeight A p x := weighted_double_count A p p
    simp only [drift,mul_sub,sum_sub_distrib]; linarith
  have term (x : V) : drift A p x*((inN A x).card:ℝ)-drift A p x*((outN A x).card:ℝ)=drift A p x*c := by
    by_cases hx : 0<p x
    · rw [←mul_sub,degrees x hx]
    · have px := (le_of_not_gt hx).antisymm (nn x); simp [drift,px]
  simp only [score,sum_sub_distrib]
  rw [forward,←backward,←sum_sub_distrib]
  simp only [term,←sum_mul,zero,zero_mul]

/-- Every internally imbalanced mark distribution in an ambient graph with
constant degree difference on its marks needs scores of both signs. The
positive score occurs at a mark with positive weight. -/
theorem opposite_columns (p : V → ℝ) (nn : ∀ x,0≤p x) (c : ℝ)
    (degrees : ∀ x,0<p x → ((inN A x).card:ℝ)-(outN A x).card=c)
    (skew : ∃ x,0<p x ∧ inWeight A p x≠outWeight A p x) :
    (∃ x,0<p x ∧ 0<score A p x) ∧ ∃ y,score A p y<0 := by
  obtain ⟨u,pu,imb⟩ := skew
  have positive : 0<∑ x,p x*score A p x := by
    rw [variance]
    exact (sum_pos_iff_of_nonneg (fun x _ => mul_nonneg (nn x) (sq_nonneg _))).mpr
      ⟨u,mem_univ _,mul_pos pu (sq_pos_of_ne_zero (sub_ne_zero.mpr imb))⟩
  obtain ⟨x,px,sx⟩ : ∃ x,0<p x ∧ 0<score A p x := by
    by_contra! no
    have bound := sum_nonpos (s:=(univ:Finset V)) (f:=fun x => p x*score A p x) (fun x _ => by
      by_cases hx : 0<p x
      · exact mul_nonpos_of_nonneg_of_nonpos (nn x) (no x hx)
      · have px := (le_of_not_gt hx).antisymm (nn x); simp [px])
    linarith
  refine ⟨⟨x,px,sx⟩,?_⟩
  by_contra! nonneg
  have pos := (sum_pos_iff_of_nonneg (s:=(univ:Finset V)) (fun v _ => nonneg v)).mpr ⟨x,mem_univ _,sx⟩
  linarith [unweighted p nn c degrees]

end CH.TrianglePayment.Skew

/-- info: 'CH.TrianglePayment.Skew.opposite_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Skew.opposite_columns
