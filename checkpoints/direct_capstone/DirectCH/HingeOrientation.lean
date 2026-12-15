import checkpoints.direct_capstone.DirectCH.HingeReverse

/-! # Choosing the more negative orientation forces a large lower mass -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


open SquareLift.Tail

def Floor (D : V → V → Prop) [DecidableRel D] (c : ℝ) : Prop :=
  ∀ (a : V → ℝ) (s : ℝ), (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 →
    0 ≤ s → s ≤ 1 → -c ≤ quadHingeObj 3 D a s

private theorem best (hf : IsQFree D 2) (bad : ¬QuadHinge 3 D) :
    ∃ x y c, Obstruction D x y c ∧ Floor D c := by
  obtain ⟨a,b,r,P⟩ := exists_obstruction hf bad
  let K := domain V ×ˢ Set.Icc (0 : ℝ) 1
  have mass : ∑ i, a i ≤ 1 :=
    (sum_le_sum fun i _ => le_add_of_nonneg_right (P.ny i)).trans_eq P.mass
  have mem : (a+b,∑ j, a j) ∈ K :=
    ⟨⟨fun i => add_nonneg (P.nx i) (P.ny i),P.mass⟩,sum_nonneg fun i _ => P.nx i,mass⟩
  have compactK : IsCompact K := (SquareLift.Tail.compact V).prod isCompact_Icc
  have cont : ContinuousOn (fun p : (V → ℝ) × ℝ => quadHingeObj 3 D p.1 p.2) K :=
    (continuousOn_quadHingeObj 3 D).mono fun _ m => m.1.1
  obtain ⟨⟨w,t⟩,ok,minim⟩ := compactK.exists_isMinOn ⟨_,mem⟩ cont
  have neg : quadHingeObj 3 D w t < 0 :=
    lt_of_le_of_lt (isMinOn_iff.mp minim _ mem) ((P.negative hf).trans_lt (neg_neg_of_pos P.pos))
  have le : ∀ (f : V → ℝ) (s : ℝ), (∀ i, 0 ≤ f i) → (∑ i, f i) = 1 →
      0 ≤ s → s ≤ 1 → quadHingeObj 3 D w t ≤ quadHingeObj 3 D f s :=
    fun f s nf tot ns hi => isMinOn_iff.mp minim (f,s) ⟨⟨nf,tot⟩,ns,hi⟩
  refine ⟨_,_,_,at_minimum hf ok.1.1 ok.1.2 ok.2.1 ok.2.2 le neg,?_⟩
  unfold Floor
  rw [neg_neg]
  exact le

theorem Floor.homogeneous (F : Floor D c) (nn : ∀ i, 0 ≤ w i)
    (ts : 0 < t) (lt : t ≤ ∑ i, w i) :
    -c * (∑ i, w i)^2 ≤ quadHingeObj 3 D w t := by
  let W := ∑ i, w i
  have pos : 0 < W := ts.trans_le lt
  have eq : ∑ i, W⁻¹ * w i = 1 := by rw [← mul_sum]; exact inv_mul_cancel₀ pos.ne'
  have upper : W⁻¹ * t ≤ 1 := by rw [inv_mul_eq_div,div_le_one pos]; exact lt
  have r := F _ _ (fun i => mul_nonneg (inv_nonneg.mpr pos.le) (nn i)) eq
    (mul_nonneg (inv_nonneg.mpr pos.le) ts.le) upper
  rw [quadHingeObj_scale 3 D (inv_nonneg.mpr pos.le),inv_pow,inv_mul_eq_div,
    le_div_iff₀ (sq_pos_of_pos pos)] at r
  exact r

theorem Obstruction.mass_gap (P : Obstruction D x y c) (hf : IsQFree D 2)
    (F : Floor (revAdj D) c) :
    c ≤ (3 * ∑ i, x i - 1) * ((∑ i, x i) + 1) := by
  have a := F.homogeneous
    (w := (fun i => (1/2) * y i) + (fun i => 2 * x i))
    (fun i => add_nonneg (mul_nonneg (by norm_num) (P.ny i))
      (mul_nonneg (by norm_num) (P.nx i))) P.reverse_bounds.1 P.reverse_bounds.2.le
  rw [P.reverse_value hf] at a
  have mass := P.mass
  rw [sum_add_distrib] at mass
  simp only [Pi.add_apply,sum_add_distrib,← mul_sum,show ∑ i, y i = 1 - ∑ i, x i by
    linarith only [mass]] at a
  apply le_of_mul_le_mul_left _ P.pos
  linarith only [a]

def Heavy (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ x y c, Obstruction D x y c ∧ c < 2 * (3 * ∑ i, x i - 1)

theorem Obstruction.heavy (P : Obstruction D x y c) (hf : IsQFree D 2)
    (F : Floor (revAdj D) c) : Heavy D := by
  have lim := P.mass_gap hf F
  have Y : 0 < ∑ j, y j := by
    by_contra! h
    have z (i) : y i = 0 := le_antisymm ((single_le_sum
      (f := y) (fun j _ => P.ny j) (mem_univ i)).trans h) (P.ny i)
    have xp : ∃ i, 0 < x i := by
      by_contra! h
      have mass := P.mass
      simp only [z,add_zero] at mass
      linarith only [mass,sum_nonpos (s := univ) fun i _ => h i]
    obtain ⟨i,hi⟩ := xp
    have g : 0 ≤ nonEdgeLoad D x i :=
      sum_nonneg fun j _ => by split <;> [exact P.nx j; exact le_rfl]
    have e := (P.left i hi).1
    simp only [lower,inLoad,z,sum_const_zero,mul_zero,nonEdgeLoad] at e g
    simp at e
    linarith only [g,e,P.pos]
  have m := P.mass
  rw [sum_add_distrib] at m
  have pos := pos_of_mul_pos_left (P.pos.trans_le lim)
    (show 0 ≤ (∑ i, x i) + 1 from add_nonneg (sum_nonneg fun i _ => P.nx i) zero_le_one)
  refine ⟨x,y,c,P,?_⟩
  linarith only [lim,mul_pos pos (show 0 < 1 - ∑ i, x i by linarith only [m,Y])]

theorem heavy_iff (hf : IsQFree D 2) : ¬QuadHinge 3 D ↔ Heavy D ∨ Heavy (revAdj D) := by
  constructor
  · intro bad
    obtain ⟨_,_,c,P,F⟩ := best hf bad
    obtain ⟨_,_,r,Q,G⟩ := best (isQFree_revAdj hf) (mt (reversal hf).mp bad)
    rcases le_total r c with a|a
    · exact Or.inl (P.heavy hf (fun f t nn m l u => (neg_le_neg a).trans (G f t nn m l u)))
    exact Or.inr (Q.heavy (isQFree_revAdj hf)
      (fun f t nn m l u => (neg_le_neg a).trans (F f t nn m l u)))
  rintro (⟨_,_,_,p,_⟩|⟨_,_,_,p,_⟩)
  · exact p.reject hf
  exact p.reverse_reject (isQFree_revAdj hf)

end
end LeanCH.DirectCapstone.HingePair
