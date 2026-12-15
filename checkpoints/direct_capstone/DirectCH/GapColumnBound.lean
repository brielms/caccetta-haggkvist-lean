import checkpoints.direct_capstone.DirectCH.GapColumnGame
import checkpoints.direct_capstone.DirectCH.NoOtoISeymour

/-! # Testing the Poisson core by a single column chosen after seeing the prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.GapPotential
open Finset
open scoped Classical
noncomputable section

open UnitLoads.Pressure SeymourCuts TiedNeighborhoods ResidualFlow Q3ClosureCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {α h d : V → ℝ} {c : ℝ}

/-- A violation of the column bound. The comparison uses all
nonneighbors and the drift for the uniform outgoing walk. -/
structure Violation (D : V → V → Prop) [DecidableRel D] (r : ℕ)
    (α h p : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  pos : ∀ j, 0 < margin D p j
  floor : 3 * (r : ℝ) + 1 - Fintype.card V ≤ drift D r α
  root : ∃ i, h i = 0
  nonneg : ∀ i, 0 ≤ h i
  eq : Equation D r h (drift D r α)
  failure : ∃ i, (∑ j ∈ outN D i, max 0 (h j - r)) +
    (∑ j ∈ holes D i, min (h j) (r : ℝ)) < (r : ℝ) * (h i - drift D r α)

theorem exists_violation [Nonempty V] (hr : 0 < r) (hf : IsQFree D 3)
    (reg : IsOutRegular D r) (sc : IsStronglyConnected D)
    (size : Fintype.card V ≤ 3 * r) (child : LocalInduction D)
    (st : IsStationary D r α) : ∃ h p, Violation D r α h p := by
  obtain ⟨h,nh,root,eq⟩ := solution hr reg sc st
  obtain ⟨p,np,one,pos⟩ := strict hf reg size child
  exact ⟨h,p,np,one,pos,drift_floor hr hf reg st,root,nh,eq,eq.clipped hr hf reg size child root⟩

end
end LeanCH.DirectCapstone.GapPotential

namespace LeanCH.DirectCapstone
open GapPotential Q3ClosureCore ResidualFlow Finset

/-- On the Poisson core the response can be one vertex picked after
seeing the prices. The potential only has to be handled if the clipped
allocation loses some row. -/
theorem literal_CH3_of_gap_column
    (respond : ∀ (r : ℕ), 0 < r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop) [DecidableRel D],
      Fintype.card V ≤ 3 * r → IsQFree D 3 → IsOutRegular D r → IsStronglyConnected D →
      LocalInduction D → ∀ α, IsStationary D r α →
      ∀ h : V → ℝ, (∀ i, 0 ≤ h i) → (∃ i, h i = 0) → Equation D r h (drift D r α) →
      (∃ i, (∑ j ∈ outN D i, max 0 (h j - r)) +
        (∑ j ∈ SeymourCuts.holes D i, min (h j) (r : ℝ)) < (r : ℝ) * (h i - drift D r α)) →
      ∀ p : V → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∃ j, margin D p j ≤ 0) :
    ∀ (n r : ℕ) (G : CH.Digraph), 0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_poisson_core_3r
  intro r hr V _ _ _ D _ size hf reg sc child α st
  obtain ⟨h,p,bad⟩ := exists_violation hr hf reg sc size child st
  obtain ⟨j,le⟩ := respond r hr V D size hf reg sc child α st h bad.nonneg bad.root bad.eq
    bad.failure p bad.nn bad.total
  exact False.elim ((bad.pos j).not_ge le)

theorem literal_CH3_of_gap_discounts
    (supply : ∀ (r : ℕ), 0 < r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop) [DecidableRel D],
      Fintype.card V ≤ 3 * r → IsQFree D 3 → IsOutRegular D r → IsStronglyConnected D →
      LocalInduction D → ∀ α, IsStationary D r α →
      ∀ h : V → ℝ, (∀ i, 0 ≤ h i) → (∃ i, h i = 0) → Equation D r h (drift D r α) →
      ∃ d : V → ℝ, (∀ j, d j ≤ r) ∧ (∃ j, d j < r) ∧ Pays D r h d (drift D r α)) :
    ∀ (n r : ℕ) (G : CH.Digraph), 0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_poisson_core_3r
  intro r hr V _ _ _ D _ size hf reg sc child α st
  obtain ⟨h,nn,root,eq⟩ := solution hr reg sc st
  obtain ⟨d,le,nz,pay⟩ := supply r hr V D size hf reg sc child α st h nn root eq
  exact False.elim (eq.close hr hf reg size child le nz pay)

end LeanCH.DirectCapstone
