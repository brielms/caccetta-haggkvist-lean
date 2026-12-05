import checkpoints.fisher_ssnc.GrowthRecurrence

/-! The exact all-q coefficient. The defining polynomial has a unique root
above one. No approximation or finite table enters the coefficient. -/

namespace LeanCH.Fisher.Growth
open Finset Classical
noncomputable section

/-- Equality in the shell certificate for the full radius q-1. -/
def RootEquation (q : ℕ) (d : ℝ) : Prop :=
  2*d^(q/2-1) + (if 2*(q/2) ≤ q-1 then 0 else d-1) = d^(q/2)*d^(q/2-1)

private theorem root_exists {q : ℕ} (hq : 3 ≤ q) :
    ∃ d : ℝ, 1 < d ∧ d ≤ 2 ∧ RootEquation q d := by
  let m := q/2
  have hm : 0 < m := by dsimp [m]; omega
  let δ (d : ℝ) := if 2*m ≤ q-1 then 0 else d-1
  let f (d : ℝ) := (d^m-2)*d^(m-1)-δ d
  have cont : Continuous f := by dsimp [f,δ]; split <;> fun_prop
  have neg : f 1 = -1 := by dsimp [f,δ]; split <;> norm_num
  have pos : 0 ≤ f 2 := by
    by_cases odd : 2*m ≤ q-1
    · have p := le_self_pow₀ (a := (2:ℝ)) (by norm_num) hm.ne'
      simpa [f,δ,odd] using mul_nonneg (sub_nonneg.mpr p) (by positivity : 0 ≤ (2:ℝ)^(m-1))
    · have hm2 : 2 ≤ m := by dsimp [m] at *; omega
      have p := pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) hm2
      have h1 := one_le_pow₀ (a := (2:ℝ)) (n := m-1) (by norm_num)
      norm_num at p
      dsimp [f,δ]
      rw [ite_eq_right odd]
      nlinarith only [p,h1,mul_nonneg (by linarith : 0 ≤ (2:ℝ)^m-3)
        (by positivity : 0 ≤ (2:ℝ)^(m-1))]
  obtain ⟨d,hd,root⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 2) from ⟨by linarith, pos⟩)
  have strict : 1 < d := lt_of_le_of_ne hd.1 (by rintro rfl; linarith)
  refine ⟨d, strict, hd.2, ?_⟩
  change 2*d^(m-1)+δ d = d^m*d^(m-1)
  change (d^m-2)*d^(m-1)-δ d = 0 at root
  linarith only [root]

/-- The parity equation selects one coefficient even if roots below one are present. -/
theorem root_unique {q : ℕ} {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (ex : RootEquation q x) (ey : RootEquation q y) : x = y := by
  let m := q/2
  let g (t : ℝ) := (∑ i ∈ range m, t^i) -
    (if 2*m ≤ q-1 then 0 else 1/t^(m-1))
  have factor (t : ℝ) (ht : 1 < t) (e : RootEquation q t) : (t-1)*g t = 1 := by
    have powPos : 0 < t^(m-1) := pow_pos (by linarith) _
    have geom := mul_geom_sum t m
    change 2*t^(m-1)+(if 2*m ≤ q-1 then 0 else t-1) = t^m*t^(m-1) at e
    dsimp only [g]
    split <;> rename_i parity
    · rw [ite_eq_left parity, add_zero] at e
      have two : (2:ℝ) = t^m := mul_right_cancel₀ powPos.ne' e
      linarith only [geom, two]
    · rw [ite_eq_right parity] at e
      apply (mul_left_inj' powPos.ne').mp
      field_simp
      linear_combination (t^(m-1))*geom - e
  have mono {a b : ℝ} (a1 : 1 < a) (ab : a ≤ b) : g a ≤ g b := by
    dsimp only [g]
    apply sub_le_sub
    · exact sum_le_sum (fun i _ => pow_le_pow_left₀ (by linarith) ab i)
    · split
      · rfl
      · exact one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) ab _)
  have impossible {a b : ℝ} (a1 : 1 < a) (ab : a < b)
      (fa : (a-1)*g a = 1) (fb : (b-1)*g b = 1) : False := by
    have ga : 0 < g a := by
      by_contra! h
      linarith only [fa,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a1.le) h]
    have strict := mul_lt_mul_of_pos_right (sub_lt_sub_right ab 1) ga
    have weak := mul_le_mul_of_nonneg_left (mono a1 ab.le) (by linarith : 0 ≤ b-1)
    linarith only [fa,fb,strict,weak]
  rcases lt_trichotomy x y with lt | eq | gt
  · exact (impossible hx lt (factor x hx ex) (factor y hy ey)).elim
  · exact eq
  · exact (impossible hy gt (factor y hy ey) (factor x hx ex)).elim

/-- The shell ratio for q ≥ 3, with a total definition on naturals. -/
def shellRoot (q : ℕ) : ℝ := if h : 3 ≤ q then (root_exists h).choose else 2

theorem shellRoot_spec {q : ℕ} (hq : 3 ≤ q) :
    1 < shellRoot q ∧ shellRoot q ≤ 2 ∧ RootEquation q (shellRoot q) := by
  simpa only [shellRoot, dite_eq_left hq] using (root_exists hq).choose_spec

/-- Generalized Seymour growth factor for the positive out-ball of radius q-1. -/
def coefficient (q : ℕ) : ℝ := shellRoot q / (shellRoot q-1)

theorem coefficient_scale {q : ℕ} (hq : 3 ≤ q) :
    (shellRoot q-1)*coefficient q = shellRoot q := by
  unfold coefficient
  field_simp [(sub_pos.mpr (shellRoot_spec hq).1).ne']

/-- At odd cutoffs the defining polynomial reduces to d^m = 2. -/
theorem shellRoot_odd (m : ℕ) (hm : 0 < m) : shellRoot (2*m+1)^m = 2 := by
  have spec := shellRoot_spec (q := 2*m+1) (by omega)
  have eq := spec.2.2
  unfold RootEquation at eq
  rw [show (2*m+1)/2 = m by omega, ite_eq_left (show 2*m ≤ 2*m+1-1 by omega), add_zero] at eq
  exact (mul_right_cancel₀ (pow_pos (lt_trans zero_lt_one spec.1) (m-1)).ne' eq).symm

theorem coefficient_three : coefficient 3 = 2 := by
  have d : shellRoot 3 = 2 := by simpa using shellRoot_odd 1 (by decide)
  norm_num [coefficient, d]

private theorem coefficient_of_excess {q : ℕ} (hq : 3 ≤ q) {k : ℝ} (hk : 0 < k)
    (eq : RootEquation q ((1 + k) / k)) : coefficient q = 1+k := by
  have above : 1 < (1+k)/k := (lt_div_iff₀ hk).mpr (by linarith)
  have spec := shellRoot_spec hq
  have d := root_unique spec.1 above spec.2.2 eq
  apply mul_left_cancel₀ (sub_pos.mpr spec.1).ne'
  rw [coefficient_scale hq, d]
  field_simp
  ring

theorem coefficient_four : coefficient 4 = 1 + 2*Real.cos (Real.pi/9) := by
  let c := Real.cos (Real.pi/9)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have triple := Real.cos_three_mul (Real.pi/9)
  rw [show 3*(Real.pi/9) = Real.pi/3 by ring, Real.cos_pi_div_three] at triple
  change 1/2 = 4*c^3-3*c at triple
  apply coefficient_of_excess (by decide) (show 0 < 2*c by positivity)
  norm_num [RootEquation]
  field_simp
  linarith only [triple]

theorem coefficient_five : coefficient 5 = 2 + Real.sqrt 2 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have spec := shellRoot_spec (q := 5) (by decide)
  have eq : shellRoot 5 = Real.sqrt 2 := by
    have above : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    apply root_unique spec.1 above spec.2.2
    norm_num [RootEquation]
  apply mul_left_cancel₀ (sub_pos.mpr spec.1).ne'
  rw [coefficient_scale (by decide : 3 ≤ 5), eq]
  nlinarith only [sq]

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.root_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.root_unique

/-- info: 'LeanCH.Fisher.Growth.shellRoot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.shellRoot_spec

/-- info: 'LeanCH.Fisher.Growth.shellRoot_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.shellRoot_odd

/-- info: 'LeanCH.Fisher.Growth.coefficient_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.coefficient_three

/-- info: 'LeanCH.Fisher.Growth.coefficient_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.coefficient_four

/-- info: 'LeanCH.Fisher.Growth.coefficient_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.coefficient_five
