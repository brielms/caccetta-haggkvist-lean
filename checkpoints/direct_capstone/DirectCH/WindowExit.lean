import checkpoints.direct_capstone.DirectCH.WindowFamily

/-! # Lifting a smaller or circular choice of representatives -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Window
open Endpoint UnitLoads PathPrune
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {D : V → V → Prop} [DecidableRel D] {B : I → I → Prop} [DecidableRel B]
    {w : V → ℝ} {c : V → I}

/-- If every row were too large, then every selected row would still
be too large at the block masses. No conditions are needed on other
rows going between blocks. -/
theorem Picks.descend (sel : Picks D B c w) (pw : ∀ i, 0 < w i)
    (bad : ∀ i, (∑ j, w j) < w i + 3 * ∑ j ∈ outN D i, w j) :
    (∀ i, 0 < marginal c w i) ∧
    ∀ i, (∑ j, marginal c w j) <
      marginal c w i + 3 * ∑ j ∈ outN B i, marginal c w j := by
  have mass (i) : marginal c w i = ∑ v ∈ cell c i, w v := by rw [cell,sum_filter]; rfl
  constructor
  · intro i
    obtain ⟨u,ui,_⟩ := sel i
    rw [mass]
    exact sum_pos (fun j _ => pw j) ⟨u,mem_filter.mpr ⟨mem_univ _,ui⟩⟩
  intro i
  obtain ⟨u,_,le⟩ := sel.compare (fun j => (pw j).le) i
  rw [marginal_sum]
  exact (bad u).trans_le le

/-- A reduction is allowed to retain the full number of labels when
the circular theorem settles the resulting graph. -/
def Reduction (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop :=
  ∃ m, 0 < m ∧ ∃ (G : Fin m → Fin m → Prop) (_ : DecidableRel G) (c : V → Fin m),
    IsQFree G 3 ∧ Picks D G c w ∧ (m < Fintype.card V ∨ Narrow G)

theorem Reduction.excludes [Nonempty V] (r : Reduction D (forward D))
    (F : ShiftFirst D 3) : False := by
  obtain ⟨m,hm,G,dec,c,hf,sel,small⟩ := r
  have pw i := (forward_exact F i).1
  have bad (i) : (∑ j, forward D j) <
      forward D i + 3 * ∑ j ∈ outN D i, forward D j := by
    linarith only [(forward_exact F i).2]
  rcases small with lt | h
  · obtain ⟨positive,large⟩ := sel.descend pw bad
    exact F.least m lt ⟨hm,G,dec,hf,marginal c (forward D),positive,
      fun i => by simpa using large i⟩
  obtain ⟨i,le⟩ := sel.narrow hm hf h (fun j => (pw j).le)
  exact (bad i).not_ge le

end Window

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open Finset SquareLift.Window UnitLoads PathPrune TiedNeighborhoods

/-- The block and representative choices are only needed in the
absence of a short cycle in the original graph. -/
theorem literal_CH3_of_circular_blocks {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (size : n ≤ 3 * r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    (blocks : IsQFree (chAdj G n) 3 →
      ∃ m, 0 < m ∧ ∃ (B : Fin m → Fin m → Prop) (_ : DecidableRel B) (c : Fin n → Fin m),
        IsQFree B 3 ∧ Narrow B ∧ Picks (chAdj G n) B c 1) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ hf rows
  obtain ⟨m,hm,B,_,c,free,narrow,sel⟩ := blocks hf
  obtain ⟨i,le⟩ := sel.narrow hm free narrow (fun _ => zero_le_one)
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at le
  have h : n < 1 + 3 * (outN (chAdj G n) i).card := by
    have := rows i
    omega
  exact le.not_gt (by exact_mod_cast h)

/-- The reduction retains the deletion alternative on every remaining
prime graph. A single successful orientation suffices. -/
theorem literal_CH3_of_window_or_lift
    (rule : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D 3 → ShortReturnComplete D 3 → Prime D →
      SquareLift.Donor.Ready D → SquareLift.Donor.Ready (revAdj D) →
      (¬ Reduction D (forward D)) → (¬ Reduction (revAdj D) (forward (revAdj D))) →
      SquareLift.Donor.Lift D ∨ SquareLift.Donor.Lift (revAdj D)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_pivot_rule
  intro m hm D _ F sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have h := rule m hm D F sat F.prime (SquareLift.Donor.ready F)
    (SquareLift.Donor.ready F.reverse) (fun r => r.excludes F)
    (fun r => r.excludes F.reverse)
  exact (h.elim (fun l => l.excludes F) (fun l => l.excludes F.reverse)).elim

end LeanCH.DirectCapstone
