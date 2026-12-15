import checkpoints.direct_capstone.DirectCH.ContactZeros
import checkpoints.direct_capstone.DirectCH.Q3ClosureCore

/-! # Exact Poisson potential for all nonneighbors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.GapPotential
open Finset
open scoped Classical
noncomputable section

open UnitLoads.Pressure SeymourCuts TiedNeighborhoods ResidualFlow Q3ClosureCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {α h d : V → ℝ} {c : ℝ}

/-- The row count includes nonneighbors with no two-step path. -/
def drift (D : V → V → Prop) [DecidableRel D] (r : ℕ) (α : V → ℝ) : ℝ :=
  ∑ i, α i * ((r : ℝ) - ((holes D i).card : ℝ))

def Equation (D : V → V → Prop) [DecidableRel D] (r : ℕ) (h : V → ℝ) (c : ℝ) : Prop :=
  ∀ i, h i - (∑ j ∈ outN D i, h j) / r = ((holes D i).card : ℝ) - r + c

theorem drift_eq (hf : IsQFree D 3) (reg : IsOutRegular D r) (st : IsStationary D r α) :
    drift D r α = 2 * (r : ℝ) + 1 - Fintype.card V + ∑ i, α i * ((inN D i).card : ℝ) := by
  have row (i) : α i * ((r : ℝ) - ((holes D i).card : ℝ)) =
      α i * (2 * (r : ℝ) + 1 - Fintype.card V) + α i * ((inN D i).card : ℝ) := by
    have s := SeymourCuts.mass hf (fun _ => 1) i
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,reg i] at s
    rw [← mul_add]
    congr 1
    linarith only [s]
  unfold drift
  simp_rw [row,sum_add_distrib,← sum_mul,st.2.1,one_mul]

theorem drift_floor (hr : 0 < r) (hf : IsQFree D 3) (reg : IsOutRegular D r)
    (st : IsStationary D r α) :
    3 * (r : ℝ) + 1 - Fintype.card V ≤ drift D r α := by
  rw [drift_eq hf reg st]
  linarith only [theoremJ_stationary_inDeg hr reg st]

theorem solution [Nonempty V] (hr : 0 < r) (reg : IsOutRegular D r)
    (sc : IsStronglyConnected D) (st : IsStationary D r α) :
    ∃ h : V → ℝ, (∀ i, 0 ≤ h i) ∧ (∃ i, h i = 0) ∧ Equation D r h (drift D r α) := by
  have centered : ∑ i, α i * (((holes D i).card : ℝ) - r + drift D r α) = 0 := by
    simp only [mul_add,sum_add_distrib,← sum_mul,st.2.1,one_mul]
    unfold drift
    simp only [mul_sub,sum_sub_distrib]
    ring
  exact exists_exact_poisson_potential hr reg sc st centered

def LocalInduction (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ X : Finset V, X.Nonempty → X.card < Fintype.card V →
    ∃ i ∈ X, 3 * (outN D i ∩ X).card + 1 ≤ X.card

theorem no_base (hf : IsQFree D 3) (reg : IsOutRegular D r) (size : Fintype.card V ≤ 3 * r)
    (child : LocalInduction D) {w : V → ℝ} (nn : ∀ i, 0 ≤ w i) (nz : ∃ i, 0 < w i)
    (base : Base D w) : False := by
  have sub : Contact.Below D (fun _ => 1) (active w) univ := by
    intro i hi T ne incl
    have proper : T ⊂ univ := ssubset_iff_of_subset (subset_univ _)|>.mpr
      ⟨i,mem_univ _,fun h => (mem_sdiff.mp (incl h)).2 hi⟩
    obtain ⟨j,hj,le⟩ := child T ne (by simpa using card_lt_card proper)
    refine ⟨j,hj,?_⟩
    rw [show children D T j = outN D j ∩ T by ext; simp [mem_outN,and_comm]]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    rw [add_comm]
    exact_mod_cast le
  obtain ⟨i,_,le⟩ := Contact.small_row_nonnegative hf nn nz base (fun _ => zero_le_one) sub
  simp only [outgoing,sum_const,nsmul_eq_mul,mul_one,reg i,card_univ] at le
  have bound : (Fintype.card V : ℝ) ≤ 3 * r := by exact_mod_cast size
  linarith only [bound,le]

end
end LeanCH.DirectCapstone.GapPotential
