import checkpoints.direct_capstone.DirectCH.LocalRebates
import checkpoints.direct_capstone.DirectCH.RimPrices

/-! # The price of a fractional cover of the deficient sets -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel.Graded
open Finset
open scoped Classical
noncomputable section

open PathPrune

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r k b d s p : ℕ} {S H : Finset V}

open SquareLift.CycleDiscount

def CoversCuts (D : V → V → Prop) [DecidableRel D] (r : ℕ) (x : V → ℝ) : Prop :=
  ∀ i, ∀ T ⊆ outN D i, (r : ℝ) + T.card ≤
    (outN D i).card + ((reached D i T).card : ℝ) + ∑ j ∈ T, x j

/-- The criterion uses the prices at the current graph. They can be
arbitrary nonnegative reals, with no prescribed set of levels. -/
theorem threshold [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) {x : V → ℝ} (nx : ∀ i, 0 ≤ x i)
    (mx : ∀ i, x i ≤ 1) (pay : CoversCuts D r x) :
    (Fintype.card V : ℝ) + ∑ i, x i < (∑ j, x j) ^ 2 := by
  let w (_ : V) := (1 : ℝ)
  let f (i : V) := ((outN D i).card : ℝ) - r
  have F : Fits D w x f := by
    intro i T sub
    simp only [w,f,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith only [pay i T sub]
  have nw (i) : 0 ≤ w i := zero_le_one
  have ss : (Fintype.card V : ℝ) ≤ 3 * r := by exact_mod_cast size
  have low (i) : 1 + x i + x i ^ 2 ≤ (w i + x i) * score D w i -
      (w i + 2 * x i) * f i + 2 * x i * spare D w x f i + x i ^ 2 := by
    have e : 1 + 3 * f i ≤ score D w i := by
      simp only [w,score,outLoad,sum_const,nsmul_eq_mul,mul_one,card_univ,f]
      linarith only [ss]
    have le : 0 ≤ f i := sub_nonneg.mpr (Nat.cast_le.mpr (deg i))
    change _ ≤ (1 + x i) * _ - (1 + 2 * x i) * _ + _ + _
    linarith only [mul_le_mul_of_nonneg_left e (add_nonneg zero_le_one (nx i)),
      mul_nonneg (nx i) (F.nonneg nw i),le,mul_nonneg (nx i) le]
  have h := sum_le_sum (s := univ) (fun i _ => low i)
  rw [sum_add_distrib, sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have gap : 0 ≤ pairMass x (gaps D) := sum_nonneg fun _ _ => mul_nonneg (nx _) (nx _)
  have m := F.weighted hf nw mx
  by_contra! no
  have z : ∑ j, x j ^ 2 = 0 := by
    have a : 0 ≤ ∑ j, x j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    linarith only [a,h,gap,no,m]
  have zero (i) : x i = 0 := by
    have ub := single_le_sum (s := univ) (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    nlinarith only [z,ub]
  have zx : ∑ j, x j = 0 := sum_eq_zero fun j _ => zero j
  rw [zx] at m h
  have pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  linarith only [pos,h,m,gap,z]

/-- Clip arbitrary proposed discounts at one. Remove fully discounted
vertices from each cut before checking its charge. -/
theorem clip {z : V → ℝ}
    (pay : ∀ i, ∀ T ⊆ outN D i, (∀ j ∈ T, z j < 1) →
      (r : ℝ) + T.card ≤ (outN D i).card + ((reached D i T).card : ℝ) + ∑ j ∈ T, z j) :
    CoversCuts D r (fun j => min (z j) 1) := by
  intro i T sub
  let U := T.filter fun j => z j < 1
  have sm (j) (h : j ∈ U) : z j < 1 := (mem_filter.mp h).2
  have inc : U ⊆ T := filter_subset _ _
  have atU := pay i U (inc.trans sub) sm
  have le : reached D i U ⊆ reached D i T := by
    intro j hj
    obtain ⟨g,k,hk,e⟩ := reach_mem.mp hj
    exact reach_mem.mpr ⟨g,k,inc hk,e⟩
  have eq : (∑ j ∈ T, min (z j) 1) = (∑ j ∈ U, z j) + ((T \ U).card : ℝ) := by
    rw [← sum_sdiff inc,add_comm]
    congr 1
    · exact sum_congr rfl fun j hj => min_eq_left (sm j hj).le
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun j hj => min_eq_right (le_of_not_gt
      (fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩))))]
    simp [U]
  have count : ((T \ U).card : ℝ) + U.card = T.card := by exact_mod_cast card_sdiff_add_card_eq_card inc
  rw [eq]
  linarith only [atU,count,show ((reached D i U).card : ℝ) ≤ (reached D i T).card from
    Nat.cast_le.mpr (card_le_card le)]

theorem defeat [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) {z : V → ℝ} (nz : ∀ j, 0 ≤ z j)
    (total : (∑ i, z i) ^ 2 ≤ Fintype.card V)
    (pay : ∀ i, ∀ T ⊆ outN D i, (∀ j ∈ T, z j < 1) →
      (r : ℝ) + T.card ≤ (outN D i).card + ((reached D i T).card : ℝ) + ∑ j ∈ T, z j) :
    False := by
  have nx (i) : 0 ≤ min (z i) 1 := le_min (nz i) zero_le_one
  have lo := threshold hf deg size nx (fun j => min_le_right _ _) (clip pay)
  have nn := sum_nonneg (s := univ) (fun j _ => nx j)
  have le := sum_le_sum (s := univ) (fun j _ => min_le_left (z j) (1 : ℝ))
  exact lo.not_ge ((pow_le_pow_left₀ nn le 2).trans (total.trans (le_add_of_nonneg_right nn)))

end
end LeanCH.DirectCapstone.Wheel.Graded
