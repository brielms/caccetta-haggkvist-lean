import checkpoints.direct_capstone.DirectCH.GapPotential

/-! # Allocating a potential between incoming arcs and nonneighbors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.GapPotential
open Finset
open scoped Classical
noncomputable section

open UnitLoads.Pressure SeymourCuts TiedNeighborhoods ResidualFlow Q3ClosureCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {α h d : V → ℝ} {c : ℝ}

/-- A unit assigned to d at j pays every nonneighbor of j.
Leaving it in h - d pays every predecessor of j. -/
def Pays (D : V → V → Prop) [DecidableRel D] (r : ℕ) (h d : V → ℝ) (c : ℝ) : Prop :=
  ∀ i, (r : ℝ) * (h i - c) ≤
    (∑ j ∈ outN D i, (h j - d j)) + ∑ j ∈ holes D i, d j

theorem Equation.balance (eq : Equation D r h c) (hr : 0 < r) (reg : IsOutRegular D r)
    (d : V → ℝ) : Pays D r h d c ↔ Base D (fun j => (r : ℝ) - d j) := by
  have row (i) := eq i
  have nz : (r : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hr)
  have ident (i) : (r : ℝ) * (h i - c) =
      ∑ j ∈ outN D i, h j + (r : ℝ) * (((holes D i).card : ℝ) - r) := by
    have e := row i
    field_simp at e
    linarith only [e]
  unfold Pays Base
  apply forall_congr'
  intro i
  rw [ident]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,reg i]
  constructor <;> intro a <;> linarith only [a]

theorem Equation.close (eq : Equation D r h c) (hr : 0 < r)
    (hf : IsQFree D 3) (reg : IsOutRegular D r) (size : Fintype.card V ≤ 3 * r)
    (child : LocalInduction D) (le : ∀ j, d j ≤ r) (nz : ∃ j, d j < r)
    (pay : Pays D r h d c) : False :=
  no_base hf reg size child (fun j => sub_nonneg.mpr (le j))
    (nz.imp fun _ a => sub_pos.mpr a) ((eq.balance hr reg d).mp pay)

theorem Equation.clipped (eq : Equation D r h c) (hr : 0 < r)
    (hf : IsQFree D 3) (reg : IsOutRegular D r) (size : Fintype.card V ≤ 3 * r)
    (child : LocalInduction D) (root : ∃ j, h j = 0) :
    ∃ i, (∑ j ∈ outN D i, max 0 (h j - r)) + (∑ j ∈ holes D i, min (h j) (r : ℝ)) <
      (r : ℝ) * (h i - c) := by
  by_contra! no
  obtain ⟨j,zero⟩ := root
  apply eq.close hr hf reg size child (d := fun i => min (h i) (r : ℝ))
    (fun i => min_le_right ..) ⟨j,lt_of_le_of_lt (min_le_left ..) (by rw [zero]; exact_mod_cast hr)⟩
  intro i
  have id (u : ℝ) : u - min u (r : ℝ) = max 0 (u - r) := by
    rcases le_total u (r : ℝ) with l|l
    · rw [min_eq_left l,sub_self,max_eq_left (sub_nonpos.mpr l)]
    rw [min_eq_right l,max_eq_right (sub_nonneg.mpr l)]
  simpa only [id] using no i

end
end LeanCH.DirectCapstone.GapPotential
