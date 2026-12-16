import checkpoints.direct_capstone.DirectCH.FluxLevel

/-! # Using stationary excess to price the second-neighborhood deficit -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.StationaryFlux
open Finset
open scoped Classical
noncomputable section

open ResidualFlow StationaryLevel
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {p y : V → ℝ} {r : ℕ} {H : Finset V} {b : ℝ}

/-- The mass received from the part of the stationary distribution above b. -/
def excess (D : V → V → Prop) [DecidableRel D] (H : Finset V) (p : V → ℝ) (b : ℝ) :=
  loadOn (revAdj D) H (fun i => p i - b)

omit [DecidableEq V] in
lemma excess_nn (level : H = univ.filter fun i => b < p i) (i : V) :
    0 ≤ excess D H p b i := by
  apply sum_nonneg
  intro j hj
  split
  · exact sub_nonneg.mpr (mem_filter.mp (level ▸ hj : j ∈ univ.filter fun i => b < p i)).2.le
  exact le_rfl

omit [DecidableEq V] in
private lemma excess_bound (level : H = univ.filter fun i => b < p i)
    (st : IsStationary D r p) (i : V) :
    r * (p i - b) ≤ excess D H p b i + b * (((inN D i).card : ℝ) - r) := by
  have le : (∑ j ∈ inN D i, (p j - b)) ≤ excess D H p b i := by
    change _ ≤ ∑ j ∈ H, if D j i then p j - b else 0
    rw [level,inN,sum_filter,sum_filter]
    apply sum_le_sum
    intro j _
    split_ifs <;> linarith
  rw [sum_sub_distrib,st.2.2 i,sum_const,nsmul_eq_mul] at le
  linarith only [le]

/-- Price each source by the excess received at its successors inside H. -/
def charge (D : V → V → Prop) [DecidableRel D] (H : Finset V) (r : ℕ) (y : V → ℝ) :=
  ∑ i ∈ H, ((r : ℝ) - (ResidualFlow.secondOutN D i).card) * loadOn D H y i

/-- No loss from replacing a row by the maximum. The comparison uses only
the second neighborhood and the internal arrival vector. -/
theorem local_of_charge (level : H = univ.filter fun i => b < p i) (pos : 0 < b)
    (st : IsStationary D r p) (eq : y = excess D H p b)
    (nz : 0 < ∑ i ∈ H, loadOn D H y i)
    (pay : b * charge D H r y ≤ r * (∑ i ∈ H, y i ^ 2) -
        ∑ i ∈ H, y i * loadOn D H y i) : LocalPays D p (surplus D r) := by
  have nn (i) : 0 ≤ y i := by rw [eq]; exact excess_nn level i
  apply local_of_price level (fun i _ => nn i) nz
  apply nonneg_of_mul_nonneg_left _ pos
  have square : (∑ i ∈ H, y i ^ 2) =
      ∑ i ∈ H, (p i - b) * loadOn D H y i := by
    rw [← transfer]
    exact sum_congr rfl fun i _ => by rw [sq]; exact congrArg (· * y i) (congrFun eq i)
  have le : r * (∑ i ∈ H, y i ^ 2) ≤
      (∑ i ∈ H, y i * loadOn D H y i) + b * charge D H r y +
        b * ∑ i ∈ H, surplus D r i * loadOn D H y i := by
    rw [square,charge,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have nn' : 0 ≤ loadOn D H y i := sum_nonneg fun j _ => by
      split <;> [exact nn j; exact le_rfl]
    have h := excess_bound level st i
    rw [← eq] at h
    unfold surplus
    linarith only [mul_le_mul_of_nonneg_right h nn']
  linarith only [le,pay]

/-- The quadratic improvement is useful even on levels with a negative
unweighted score. Here B can be the actual largest internal row load. -/
theorem order_of_peeling (free : IsQFree D 3) (reg : IsOutRegular D r)
    (level : H = univ.filter fun i => b < p i) (pos : 0 < b)
    (st : IsStationary D r p) (eq : y = excess D H p b)
    (nz : 0 < ∑ i ∈ H, loadOn D H y i) {B : ℝ} (lo : 0 ≤ B) (hi : B ≤ ∑ i ∈ H, y i)
    (cap : ∀ i ∈ H, loadOn D H y i ≤ B)
    (pay : 4 * b * charge D H r y + 2 * (∑ i ∈ H, y i) ^ 2 ≤
      4 * r * (∑ i ∈ H, y i ^ 2) + ((∑ i ∈ H, y i) - B) ^ 2) :
    3 * r < Fintype.card V := by
  have nn (i) : 0 ≤ y i := by rw [eq]; exact excess_nn level i
  have le := internal_energy free nn lo hi cap
  exact StationaryFlux.order free reg (local_of_charge level pos st eq nz (by linarith only [pay,le]))

/-- On small levels the same estimate as in the proof of the one-fifth
bound can be compared directly against the priced second-neighborhood deficit. -/
theorem order_of_small (free : IsQFree D 3) (reg : IsOutRegular D r)
    (level : H = univ.filter fun i => b < p i) (pos : 0 < b)
    (st : IsStationary D r p) (eq : y = excess D H p b)
    (nz : 0 < ∑ i ∈ H, loadOn D H y i) (sz : 2 * H.card ≤ 3 * r)
    {j : V} (hj : j ∈ H)
    (pay : 4 * b * charge D H r y ≤ loadOn D H y j * ∑ i ∈ H, y i) :
    3 * r < Fintype.card V := by
  have nn (i) : 0 ≤ y i := by rw [eq]; exact excess_nn level i
  obtain ⟨_,_,cap,_,le⟩ := reserve free reg sz nn
  have cmp := (mul_le_mul_of_nonneg_right (cap j hj)
    (sum_nonneg (s := H) fun i _ => nn i)).trans le
  exact StationaryFlux.order free reg (local_of_charge level pos st eq nz (by linarith only [pay,cmp]))

end
end LeanCH.DirectCapstone.StationaryFlux
