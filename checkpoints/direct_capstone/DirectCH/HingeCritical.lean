import checkpoints.direct_capstone.DirectCH.HingeValue
import checkpoints.direct_capstone.DirectCH.TailMinimum
import checkpoints.direct_capstone.DirectCH.BiSeymour3Free

/-! # Exact equivalence of the hinge at three and complementary linear inequalities -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


private lemma equal (nw : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1)
    (mass : ∑ i, qhCut D w t i = t) (neg : quadHingeObj 3 D w t = -c)
    (le : ∀ i, 0 < w i →
      nonEdgeLoad D w i + fdnConst 3 * qhSlackB D w t i -
        fdnConst 3 * outLoad D (qhCut D w t) i ≤ quadHingeObj 3 D w t) :
    ∀ i, 0 < w i → price D w t i = c := by
  have nn (i) : 0 ≤ w i * (price D w t i - c) := by
    rcases (nw i).eq_or_lt with z|p
    · rw [← z,zero_mul]
    apply mul_nonneg p.le
    have h := le i p
    rw [show fdnConst 3 = 3 by norm_num [fdnConst]] at h
    unfold price
    linarith only [h,neg]
  have zero : ∑ i, w i * (price D w t i - c) = 0 := by
    simp only [mul_sub,sum_sub_distrib,conserve nw mass,neg,← sum_mul,tot]
    ring
  intro i hi
  have eq := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp zero i (mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hi.ne')

theorem at_minimum (hf : IsQFree D 2) (nw : ∀ i, 0 ≤ w i) (tot : ∑ i, w i = 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (best : ∀ a : V → ℝ, ∀ s : ℝ, (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 →
      0 ≤ s → s ≤ 1 → quadHingeObj 3 D w t ≤ quadHingeObj 3 D a s)
    (bad : quadHingeObj 3 D w t < 0) :
    Obstruction D (qhCut D w t) (qhComp D w t) (-quadHingeObj 3 D w t) := by
  obtain ⟨mass,bound⟩ := quadHinge_min_kkt le_rfl hf nw tot ht ht' best bad
  have tight := equal nw tot mass (neg_neg _).symm bound
  let x := qhCut D w t
  let y := qhComp D w t
  have nx (i) : 0 ≤ x i := qhCut_nonneg D nw t i
  have ny (i) : 0 ≤ y i := qhComp_nonneg D w t i
  have add (i) : x i + y i = w i := qhCut_add_qhComp D w t i
  refine ⟨nx,ny,(sum_congr rfl (fun i _ => add i)).trans tot,neg_pos.mpr bad,?_,?_⟩
  · intro i hi
    have pw : 0 < w i := (add i) ▸ add_pos_of_pos_of_nonneg hi (ny i)
    rw [price_lower hf nw mass,price_upper,tight i pw,lower_tight D w t i hi,mul_zero,add_zero]
    exact ⟨rfl,le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_left ..))⟩
  intro i hi
  have pw : 0 < w i := (add i) ▸ add_pos_of_nonneg_of_pos (nx i) hi
  rw [price_lower hf nw mass,price_upper,tight i pw,upper_tight D w t i hi,mul_zero,add_zero]
  exact ⟨rfl,le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_left ..))⟩

open SquareLift.Tail

private lemma normalize (bad : ¬ QuadHinge 3 D) :
    ∃ a s, (a,s) ∈ domain V ×ˢ Set.Icc (0 : ℝ) 1 ∧ quadHingeObj 3 D a s < 0 := by
  unfold QuadHinge at bad
  push Not at bad
  obtain ⟨a,s,na,ns,sz,neg⟩ := bad
  have viol : quadHingeObj 3 D a s < 0 := sub_neg.mpr neg
  let W := ∑ i, a i
  have pos : 0 < W := by
    by_contra! e
    have zero : s = 0 := le_antisymm (sz.trans e) ns
    have term := sum_nonneg (s := univ) fun i _ =>
      quadHingeTerm_nonneg (τ := s) (o := inLoad D a i) (na i)
    rw [show fdnConst 3 = 3 by norm_num [fdnConst],zero] at neg
    rw [zero] at term
    linarith only [term,neg,nonEdgeQuad_nonneg D na]
  let K := domain V ×ˢ Set.Icc (0 : ℝ) 1
  have mem : (fun i => W⁻¹ * a i,W⁻¹ * s) ∈ K := by
    refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr pos.le) (na i),?_⟩,
      mul_nonneg (inv_nonneg.mpr pos.le) ns,?_⟩
    · rw [← mul_sum]; exact inv_mul_cancel₀ pos.ne'
    rw [inv_mul_eq_div,div_le_one pos]
    exact sz
  refine ⟨_,_,mem,?_⟩
  rw [quadHingeObj_scale 3 D (inv_nonneg.mpr pos.le)]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr pos)) viol

theorem exists_obstruction (hf : IsQFree D 2) (bad : ¬ QuadHinge 3 D) :
    ∃ x y c, Obstruction D x y c := by
  obtain ⟨a,s,mem,loss⟩ := normalize bad
  let K := domain V ×ˢ Set.Icc (0 : ℝ) 1
  have compactK : IsCompact K := (SquareLift.Tail.compact V).prod isCompact_Icc
  have cont : ContinuousOn (fun p : (V → ℝ) × ℝ => quadHingeObj 3 D p.1 p.2) K :=
    (continuousOn_quadHingeObj 3 D).mono fun _ m => m.1.1
  obtain ⟨⟨w,t⟩,inK,minim⟩ := compactK.exists_isMinOn ⟨(a,s),mem⟩ cont
  have cmp : quadHingeObj 3 D w t ≤ quadHingeObj 3 D a s :=
    isMinOn_iff.mp minim (a,s) mem
  refine ⟨qhCut D w t,qhComp D w t,-quadHingeObj 3 D w t,
    at_minimum hf inK.1.1 inK.1.2 inK.2.1 inK.2.2 ?_ (cmp.trans_lt loss)⟩
  intro p r np tp nr sr
  exact isMinOn_iff.mp minim (p,r) ⟨⟨np,tp⟩,nr,sr⟩

/-- No threshold or optimization remains. In a fixed support pattern all
constraints on the two vectors and the common positive value are linear. -/
theorem iff_obstruction (hf : IsQFree D 2) :
    ¬ QuadHinge 3 D ↔ ∃ x y c, Obstruction D x y c := by
  refine ⟨exists_obstruction hf,?_⟩
  rintro ⟨x,y,c,p⟩
  exact p.reject hf

end
end LeanCH.DirectCapstone.HingePair

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_no_hinge_pair
    (exclude : ∀ m : ℕ, 1 ≤ m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ∀ x y c, HingePair.Obstruction D x y c → False) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH_fixedQ_of_quadHinge le_rfl
  intro m hm D _ hf
  by_contra bad
  have hf2 : IsQFree D 2 := fun k hk lk => hf k hk (by omega)
  obtain ⟨x,y,c,p⟩ := HingePair.exists_obstruction hf2 bad
  exact exclude m hm D hf x y c p

end LeanCH.DirectCapstone
