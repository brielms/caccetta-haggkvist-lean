import checkpoints.fisher_ssnc.Fisher

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual
open Classical
noncomputable section

variable {I : Type*} [Fintype I]

/-- For c = 0 this is weighted Seymour. For c = 1 this is weighted Sullivan. -/
def Law (A : I → I → Prop) (c : ℝ) : Prop :=
  ∀ w : I → ℝ, (∀ v, 0 ≤ w v) → ∃ u,
    (1+c) * weight w (A u) ≤ weight w (Second A u) + c * weight w (fun z => A z u)

theorem law_iff_dual [Nonempty I] (A : I → I → Prop) (c : ℝ) :
    Law A c ↔ ∃ p ∈ simplex, ∀ z, 0 ≤ col (payoffEntry A c) p z := by
  rw [← pointwise_iff_dual]
  constructor
  · intro h w hw
    obtain ⟨u, hu⟩ := h w hw
    exact ⟨u, by rw [row_entry]; linarith only [hu]⟩
  · intro h w hw
    obtain ⟨u, hu⟩ := h w hw
    rw [row_entry] at hu
    exact ⟨u, by linarith only [hu]⟩

variable {F : I → Type*}

/-- Replace vertex i by the graph H i, with all exterior arcs determined by A. -/
def substGraph (A : I → I → Prop) (H : ∀ i, F i → F i → Prop) (x y : Sigma F) : Prop :=
  if h : x.1 = y.1 then H y.1 (h ▸ x.2) y.2 else A x.1 y.1

omit [Fintype I] in
@[simp] theorem subst_same (A : I → I → Prop) (H : ∀ i, F i → F i → Prop) (i : I) (x y : F i) :
    substGraph A H ⟨i,x⟩ ⟨i,y⟩ ↔ H i x y := by simp [substGraph]

omit [Fintype I] in
theorem subst_cross (A : I → I → Prop) (H : ∀ i, F i → F i → Prop)
    {i j : I} (h : i ≠ j) (x : F i) (y : F j) :
    substGraph A H ⟨i,x⟩ ⟨j,y⟩ ↔ A i j := by simp [substGraph, h]

omit [Fintype I] in
private theorem second_same {A : I → I → Prop} (ori : ∀ x y, A x y → ¬ A y x)
    (H : ∀ i, F i → F i → Prop) (i : I) (x y : F i) :
    Second (substGraph A H) ⟨i,x⟩ ⟨i,y⟩ ↔ Second (H i) x y := by
  constructor
  · rintro ⟨hne, hn, ⟨j,t⟩, e, e'⟩
    refine ⟨fun h => hne (congrArg (Sigma.mk i) h), fun h => hn ((subst_same ..).mpr h), ?_⟩
    by_cases h : i = j
    · subst j
      exact ⟨t, (subst_same ..).mp e, (subst_same ..).mp e'⟩
    · exact (ori _ _ ((subst_cross A H h x t).mp e) ((subst_cross A H (Ne.symm h) t y).mp e')).elim
  · rintro ⟨hne, hn, t, e, e'⟩
    exact ⟨by simpa using hne, fun h => hn ((subst_same ..).mp h),
      ⟨i,t⟩, (subst_same ..).mpr e, (subst_same ..).mpr e'⟩

omit [Fintype I] in
private theorem second_cross [∀ i, Nonempty (F i)] {A : I → I → Prop}
    (ori : ∀ x y, A x y → ¬ A y x) (H : ∀ i, F i → F i → Prop) {i j : I}
    (hne : i ≠ j) (x : F i) (y : F j) :
    Second (substGraph A H) ⟨i,x⟩ ⟨j,y⟩ ↔ Second A i j := by
  constructor
  · rintro ⟨_, hn, ⟨k,t⟩, e, e'⟩
    have hij := fun h => hn ((subst_cross A H hne x y).mpr h)
    refine ⟨hne, hij, ?_⟩
    by_cases hi : i = k
    · subst k
      exact (hij ((subst_cross A H hne t y).mp e')).elim
    by_cases hj : k = j
    · subst k
      exact (hij ((subst_cross A H hne x t).mp e)).elim
    exact ⟨k, (subst_cross A H hi x t).mp e, (subst_cross A H hj t y).mp e'⟩
  · rintro ⟨_, hn, k, e, e'⟩
    have hi : i ≠ k := by rintro rfl; exact ori _ _ e e
    have hj : k ≠ j := by rintro rfl; exact ori _ _ e' e'
    let t := Classical.arbitrary (F k)
    exact ⟨fun h => hne (congrArg Sigma.fst h), fun h => hn ((subst_cross A H hne x y).mp h),
      ⟨k,t⟩, (subst_cross A H hi x t).mpr e, (subst_cross A H hj t y).mpr e'⟩

variable [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]

/-- The column slack at (j,z) is the quotient slack plus the conditional internal
slack scaled by the mass of block j. Arbitrary internal orientations are allowed. -/
theorem col_substitution {A : I → I → Prop} (ori : ∀ x y, A x y → ¬ A y x)
    (H : ∀ i, F i → F i → Prop) (p : I → ℝ) (r : ∀ i, F i → ℝ)
    (hr : ∀ i, ∑ x, r i x = 1) (c : ℝ) (j : I) (z : F j) :
    col (payoffEntry (substGraph A H) c) (fun v => p v.1 * r v.1 v.2) ⟨j,z⟩ =
      col (payoffEntry A c) p j + p j * col (payoffEntry (H j) c) (r j) z := by
  have diag : payoffEntry A c j j = 0 := by
    have h : ¬ A j j := fun e => ori _ _ e e
    simp [payoffEntry, Second, bit, h]
  unfold col
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i, (p i * payoffEntry A c i j + if i = j then
        p j * (∑ x, r j x * payoffEntry (H j) c x z) else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases hij : i = j
      · subst i
        simp only [diag, mul_zero, zero_add, ite_true]
        rw [mul_sum]
        simp only [payoffEntry, second_same ori, subst_same, mul_assoc]
      · have entry (x : F i) : payoffEntry (substGraph A H) c ⟨i,x⟩ ⟨j,z⟩ = payoffEntry A c i j := by
          simp only [payoffEntry, second_cross ori H hij, subst_cross A H hij,
            subst_cross A H (Ne.symm hij)]
        simp only [entry, hij, ite_false, add_zero, ← sum_mul, ← mul_sum, hr, mul_one]
    _ = _ := by simp [sum_add_distrib]

/-- Arbitrarily nested nonempty substitutions preserve the pointwise weighted law
at the same coefficient, via the product of the quotient and block measures. -/
theorem law_substitution [Nonempty I] {A : I → I → Prop} (ori : ∀ x y, A x y → ¬ A y x)
    {H : ∀ i, F i → F i → Prop} {c : ℝ} (hA : Law A c) (hH : ∀ i, Law (H i) c) :
    Law (substGraph A H) c := by
  obtain ⟨p, hp, hcol⟩ := (law_iff_dual A c).mp hA
  choose r hr hc using fun i => (law_iff_dual (H i) c).mp (hH i)
  let : Nonempty (Sigma F) := ⟨⟨Classical.arbitrary I, Classical.arbitrary _⟩⟩
  apply (law_iff_dual _ _).mpr
  refine ⟨fun v => p v.1 * r v.1 v.2, ⟨fun v => mul_nonneg (hp.1 _) ((hr _).1 _), ?_⟩, ?_⟩
  · rw [Fintype.sum_sigma]
    simpa only [← mul_sum, (fun i => (hr i).2), mul_one] using hp.2
  · rintro ⟨j,z⟩
    rw [col_substitution ori H p r (fun i => (hr i).2)]
    exact add_nonneg (hcol j) (mul_nonneg (hp.1 j) (hc j z))

/-- A permutation whose cycles have length at least three supplies the base case
for recursive substitutions of directed cycles. -/
theorem law_of_permutation [Nonempty I] (f : Equiv.Perm I) (long : ∀ i, f (f i) ≠ i)
    {c : ℝ} (hc : 0 ≤ c) : Law (fun i j => f i = j) c := by
  intro w _
  obtain ⟨a, _, ha⟩ := exists_min_image (univ : Finset I) w univ_nonempty
  let u := f.symm a
  have hout : weight w (fun z => f u = z) = w a := by simp [weight, bit, u]
  have hsec : ∀ z, Second (fun i j => f i = j) u z ↔ z = f a := by
    intro z
    constructor
    · rintro ⟨_, _, y, rfl, rfl⟩
      simp [u]
    · rintro rfl
      have hne := long u
      have hu : f u = a := f.apply_symm_apply _
      refine ⟨fun h => hne (by rw [hu, h]), ?_, a, hu, rfl⟩
      intro h
      have he : u = a := f.injective h
      exact hne (by rw [hu, ← he, hu, ← he])
  have hs : weight w (Second (fun i j => f i = j) u) = w (f a) := by simp [weight, bit, hsec]
  have hi : weight w (fun z => f z = u) = w (f.symm u) := by
    simp [weight, bit, ← f.eq_symm_apply]
  refine ⟨u, ?_⟩
  rw [hout, hs, hi]
  have h := mul_le_mul_of_nonneg_left (ha (f.symm u) (mem_univ _)) hc
  linarith only [h, ha (f a) (mem_univ _)]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.law_iff_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_iff_dual

/-- info: 'LeanCH.Fisher.col_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.col_substitution

/-- info: 'LeanCH.Fisher.law_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_substitution

/-- info: 'LeanCH.Fisher.law_of_permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_permutation
