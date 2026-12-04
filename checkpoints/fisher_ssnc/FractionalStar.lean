import checkpoints.fisher_ssnc.Fisher

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

/-- Skew updates involving one center b. Each h i prices the arc (i,b). -/
def starPrice (K : I → I → ℝ) (b : I) (h : I → ℝ) (i j : I) : ℝ :=
  K i j + h i * bit (j=b) - bit (i=b) * h j

omit [Fintype I] in
theorem starPrice_skew {K : I → I → ℝ} (sk : ∀ i j, K i j = -K j i) (b : I) (h : I → ℝ)
    (i j : I) : starPrice K b h i j = -starPrice K b h j i := by
  unfold starPrice
  rw [sk i j]
  ring

theorem starPrice_row (K : I → I → ℝ) (b : I) (h p : I → ℝ) (i : I) :
    row (starPrice K b h) p i = row K p i + h i * p b - bit (i=b) * (∑ j, h j * p j) := by
  simp only [row,starPrice,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp [bit,ite_mul]

private theorem skew_quadratic {K : I → I → ℝ} (sk : ∀ i j, K i j = -K j i) (p : I → ℝ) :
    payoff K p p = 0 := by
  have he : payoff K p p = -payoff K p p := by
    conv_lhs => rw [payoff_transpose]
    unfold col payoff row
    simp only [mul_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sk j i]
    ring
  linarith only [he]

/-- Every occupied row of a losing strategy in a skew game has zero payoff. -/
theorem zero_on_losing_support {K : I → I → ℝ} (sk : ∀ i j, K i j = -K j i)
    {p : I → ℝ} (nn : ∀ i, 0 ≤ p i) (ok : ∀ i, 0 ≤ row K p i) (i : I) (hi : 0 < p i) :
    row K p i = 0 := by
  have bound := single_le_sum (s := univ) (fun j _ => mul_nonneg (nn j) (ok j)) (mem_univ i)
  have z := skew_quadratic sk p
  unfold payoff at z
  rw [z] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hi) (ok i)

/-- For positive center mass, replacing the price h i by the shift z i = p b * h i
removes every product of unknowns from the off-center row inequalities. Their
support equalities force the center row by skew symmetry. -/
theorem starPrice_positive_center {K : I → I → ℝ} (sk : ∀ i j, K i j = -K j i)
    (b : I) {p : I → ℝ} (nn : ∀ i, 0 ≤ p i) (pb : 0 < p b) (prices : (I → ℝ) → Prop) :
    (∃ h, prices h ∧ ∀ i, 0 ≤ row (starPrice K b h) p i) ↔
    ∃ z : I → ℝ, prices (fun i => z i / p b) ∧ ∀ i, i ≠ b →
      0 ≤ row K p i + z i ∧ (0 < p i → row K p i + z i = 0) := by
  constructor
  · rintro ⟨h,allowed,ok⟩
    refine ⟨fun i => h i * p b,by simpa [ne_of_gt pb] using allowed,?_⟩
    intro i hi
    have eq := zero_on_losing_support (starPrice_skew sk b h) nn ok i
    simpa [starPrice_row,bit,hi] using And.intro (ok i) eq
  · rintro ⟨z,allowed,off⟩
    let h := fun i => z i / p b
    let K' := starPrice K b h
    have equation (i : I) (hi : i ≠ b) : row K' p i = row K p i + z i := by
      simp [K',h,starPrice_row,bit,hi,ne_of_gt pb]
    have vanish (i : I) (hi : i ≠ b) : p i * row K' p i = 0 := by
      rcases (nn i).eq_or_lt with he | he
      · rw [← he,zero_mul]
      · rw [equation i hi,(off i hi).2 he,mul_zero]
    have total := skew_quadratic (starPrice_skew sk b h) p
    change (∑ i, p i * row K' p i) = 0 at total
    rw [sum_eq_single b (fun i _ hi => vanish i hi) (fun hb => (hb (mem_univ b)).elim)] at total
    have center := (mul_eq_zero.mp total).resolve_left (ne_of_gt pb)
    refine ⟨h,allowed,fun i => ?_⟩
    by_cases hi : i = b
    · subst i; exact center.ge
    · change 0 ≤ row K' p i
      rw [equation i hi]
      exact (off i hi).1

theorem starPrice_zero_center (K : I → I → ℝ) (b : I) (h p : I → ℝ) (pb : p b = 0) :
    (∀ i, 0 ≤ row (starPrice K b h) p i) ↔
      (∀ i, i ≠ b → 0 ≤ row K p i) ∧ (∑ j, h j * p j) ≤ row K p b := by
  constructor
  · intro ok
    exact ⟨fun i hi => by simpa [starPrice_row,bit,hi,pb] using ok i,
      by simpa [starPrice_row,bit,pb] using ok b⟩
  · rintro ⟨off,center⟩ i
    by_cases hi : i = b
    · subst i; simpa [starPrice_row,bit,pb] using center
    · simpa [starPrice_row,bit,pb,hi] using off i hi

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.starPrice_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.starPrice_skew

/-- info: 'LeanCH.Fisher.starPrice_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.starPrice_row

/-- info: 'LeanCH.Fisher.starPrice_positive_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.starPrice_positive_center

/-- info: 'LeanCH.Fisher.starPrice_zero_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.starPrice_zero_center

/-- info: 'LeanCH.Fisher.zero_on_losing_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.zero_on_losing_support
