import checkpoints.direct_capstone.DirectCH.HeadPrices

/-! # A numerical cycle test with no discount parameters -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Concessions
open PathPrune PathPrune.Duplex DiagonalRepair SquareRate UnitLoads
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {u w : V → ℝ}

/-- Compute the two rounds of coverage prices. The default zero in
the first round is never used in the two exit theorems below. -/
def automatic (D : V → V → Prop) [DecidableRel D] (u w : V → ℝ) : V → ℝ :=
  if H : ∃ h, Law D u w h then cutback D w H.choose else 0

def charge (D : V → V → Prop) [DecidableRel D] (u w : V → ℝ) : ℝ :=
  let x := automatic D u w
  let s := reserve D u w x
  bill D u w x x s s

theorem automatic_plan (ex : ∃ h, Law D u w h) :
    Plan D u w (automatic D u w) (reserve D u w (automatic D u w)) := by
  rw [automatic,dite_eq_left ex]
  exact cutback_plan ex.choose_spec

theorem regular_law (hf : IsQFree D 3) {r : ℕ} (reg : ∀ i, (outN D i).card = r) :
    ∃ h, Law D 1 1 h := by
  have pw : ∀ i, 0 < (1 : V → ℝ) i := fun i => one_pos
  obtain ⟨h,H⟩ := prices D (arrows D) (gaps D) pw (fun j => (pw j).le)
  refine ⟨h,pw,pw,H,?_⟩
  intro i j ij
  obtain ⟨T,_,jn,b⟩ := (H i).witness j (by rwa [arcs_row])
  have loss := b T Subset.rfl
  rw [show T \ T = ∅ by simp,show SquareRate.cost D (gaps D) 1 i ∅ = 0 by
    simp [SquareRate.cost,targets],sub_zero,SquareRate.cost,reach_eq] at loss
  have ne : (reached D i T).Nonempty := by
    by_contra empty
    have sub : outN D j ⊂ outN D i := by
      refine ⟨?_,fun inc => isQFree_irrefl (by decide) hf j (mem_outN.mp (inc ij))⟩
      intro k jk
      by_contra miss
      have a := mem_outN.mp ij
      have d := mem_outN.mp jk
      exact empty ⟨k,reach_mem.mpr ⟨mem_gaps.mpr ⟨by
        rintro rfl; exact isQFree_asym (by decide) hf a d,
        fun t => miss (mem_outN.mpr t),isQFree_no_tri le_rfl hf a d⟩, j,jn,d⟩⟩
    exact (card_lt_card sub).ne ((reg j).trans (reg i).symm)
  exact pos_of_mul_pos_left ((sum_pos (fun k _ => pw k) ne).trans_le loss)
    (sum_nonneg (fun k _ => (pw k).le))

/-- No numerical threshold or schedule is required as an input
other than the graph, its two orientations and their inverse weights. -/
def Good (D : V → V → Prop) [DecidableRel D] : Prop :=
  charge D (forward D) (forward D) < 2 * (∑ i, forward D i) ∨
  charge D (forward (revAdj D)) (forward D) < 2 * (∑ i, forward D i) + discrepancy D

theorem Good.pass [Nonempty V] (first : ShiftFirst D 3) (good : Good D) : Pass D := by
  have pay {u : V → ℝ} (pos : ∀ i, 0 < u i) {b : ℝ}
      (lt : charge D u (forward D) < 2 * (∑ i, forward D i) + b) :
      Meets D u (forward D) b := by
    have ok := automatic_plan (law_exists first pos (fun j => (forward_exact first j).1))
    exact ⟨_,_,_,_,ok,ok,lt⟩
  rcases good with e|e
  · exact .inl (pay (fun i => (forward_exact first i).1) (by rwa [add_zero]))
  exact .inr (pay (fun i => (forward_exact first.reverse i).1) e)

end Concessions

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open SquareLift.Concessions UnitLoads

/-- A single scalar computed on any spanning r-out-regular subgraph. -/
theorem literal_CH3_of_priced_subgraph {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    (cheap : charge D 1 1 < 2 * n * (1 + 3 * (r : ℝ) - n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ free _
  have hf := isQFree_mono sub free
  have ok := automatic_plan (regular_law hf reg)
  have le := SquareLift.Concessions.count hf (fun i => (reg i).ge) ok ok
  rw [Fintype.card_fin] at le
  exact cheap.not_ge le

theorem literal_CH3_of_automatic_discounts
    (bound : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D 3 → ShortReturnComplete D 3 → Good D ∨ Good (revAdj D)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_discount_rule
  intro n m hm _ D _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact (bound m hm D first sat).imp (Good.pass first) (Good.pass first.reverse)

end LeanCH.DirectCapstone
