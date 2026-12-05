import checkpoints.fisher_ssnc.SeymourHomotopy

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

private def mix (s : ℝ) (p d : I → ℝ) (i : I) : ℝ := (1-s)*p i+s*d i

private theorem mix_density {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ 1) {p d : I → ℝ}
    (hp : p ∈ simplex) (hd : d ∈ simplex) : mix s p d ∈ simplex := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (hp.1 i)) (mul_nonneg lo (hd.1 i)),?_⟩
  simp [mix,sum_add_distrib,← mul_sum,hp.2,hd.2]

private theorem col_mix (M : I → I → ℝ) (s : ℝ) (p d : I → ℝ) (z : I) :
    col M (mix s p d) z = (1-s)*col M p z+s*col M d z := by
  unfold col mix
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]

private theorem col_param (A : I → I → Prop) (l h s : ℝ) (p : I → ℝ) (z : I) :
    col (payoffEntry A ((1-s)*l+s*h)) p z =
      (1-s)*col (payoffEntry A l) p z+s*col (payoffEntry A h) p z := by
  simp only [col_entry]
  ring

variable [Nonempty I]

/-- An affine density path certifies an interval if its two endpoint columns
and its mixed Bernstein coefficient are nonnegative. -/
theorem law_of_affine_density {A : I → I → Prop} {l h s : ℝ}
    {p d : I → ℝ} (hp : p ∈ simplex) (hd : d ∈ simplex)
    (lo : 0 ≤ s) (hi : s ≤ 1)
    (left : ∀ z, 0 ≤ col (payoffEntry A l) p z)
    (cross : ∀ z, 0 ≤ col (payoffEntry A l) d z + col (payoffEntry A h) p z)
    (right : ∀ z, 0 ≤ col (payoffEntry A h) d z) : Law A ((1-s)*l+s*h) := by
  apply (law_iff_dual _ _).mpr
  refine ⟨mix s p d,mix_density lo hi hp hd,fun z => ?_⟩
  have a : 0 ≤ 1-s := sub_nonneg.mpr hi
  calc
    0 ≤ (1-s)^2 * col (payoffEntry A l) p z +
        (1-s)*s*(col (payoffEntry A l) d z + col (payoffEntry A h) p z) +
        s^2*col (payoffEntry A h) d z :=
      add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (left z))
        (mul_nonneg (mul_nonneg a lo) (cross z))) (mul_nonneg (sq_nonneg _) (right z))
    _ = _ := by rw [col_mix,col_param,col_param]; ring

/-- A quadratic density path has four column coefficients after multiplying by
the affine payoff. Their nonnegativity certifies every real parameter in the interval. -/
theorem law_of_quadratic_density {A : I → I → Prop} {l h s : ℝ}
    {p d e : I → ℝ} (hp : p ∈ simplex) (hd : d ∈ simplex) (he : e ∈ simplex)
    (lo : 0 ≤ s) (hi : s ≤ 1)
    (left : ∀ z, 0 ≤ col (payoffEntry A l) p z)
    (cross₁ : ∀ z, 0 ≤ 2 * col (payoffEntry A l) d z + col (payoffEntry A h) p z)
    (cross₂ : ∀ z, 0 ≤ col (payoffEntry A l) e z + 2 * col (payoffEntry A h) d z)
    (right : ∀ z, 0 ≤ col (payoffEntry A h) e z) : Law A ((1-s)*l+s*h) := by
  apply (law_iff_dual _ _).mpr
  refine ⟨mix s (mix s p d) (mix s d e),
    mix_density lo hi (mix_density lo hi hp hd) (mix_density lo hi hd he),fun z => ?_⟩
  have a : 0 ≤ 1-s := sub_nonneg.mpr hi
  calc
    0 ≤ (1-s)^3*col (payoffEntry A l) p z +
        (1-s)^2*s*(2*col (payoffEntry A l) d z + col (payoffEntry A h) p z) +
        (1-s)*s^2*(col (payoffEntry A l) e z + 2*col (payoffEntry A h) d z) +
        s^3*col (payoffEntry A h) e z :=
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg (pow_nonneg a _) (left z))
        (mul_nonneg (mul_nonneg (sq_nonneg _) lo) (cross₁ z)))
        (mul_nonneg (mul_nonneg a (sq_nonneg _)) (cross₂ z))) (mul_nonneg (pow_nonneg lo _) (right z))
    _ = _ := by
      simp only [col_mix,col_param]
      ring

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.law_of_affine_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_affine_density

/-- info: 'LeanCH.Fisher.law_of_quadratic_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_quadratic_density
