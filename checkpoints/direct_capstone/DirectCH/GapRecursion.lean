import checkpoints.direct_capstone.DirectCH.GapPlay
import checkpoints.direct_capstone.DirectCH.RowOrders

/-! # Iterating adaptive omissions on strictly smaller neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.GapPotential
open Finset
open scoped Classical
noncomputable section

open UnitLoads.Pressure SeymourCuts TiedNeighborhoods ResidualFlow Q3ClosureCore

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {r : ℕ} {α h d : V → ℝ} {c : ℝ}

/-- Each move has its own child graphs. A child can use a completely
different collection of profiles. Its vertex set excludes its parent. -/
inductive Plan : {W : Type} → [Fintype W] → [DecidableEq W] →
    (G : W → W → Prop) → [DecidableRel G] → Prop where
  | leaf {W : Type} [Fintype W] [DecidableEq W] {G : W → W → Prop} [DecidableRel G]
      (small : SquareLift.RowRatio.Covered (Fintype.card W)) : Plan G
  | play {W : Type} [Fintype W] [DecidableEq W] {G : W → W → Prop} [DecidableRel G]
      {U : Type} [Fintype U] [Nonempty U] (f : U → W → ℝ)
      (nn : ∀ a i, 0 ≤ f a i) (nz : ∀ a, ∃ i, 0 < f a i)
      (answer : ∀ p : W → ℝ, (∀ i, 0 ≤ p i) → ∃ a, (∑ j, f a j * margin G p j) ≤ 0)
      (child : ∀ a i, 0 < f a i → ∀ T : Finset W, T.Nonempty →
        T ⊆ outN G i \ active (f a) → Plan (fun j k : T => G j.val k.val)) :
      Plan G

theorem Plan.sound (tree : Plan D) : Nonempty V → IsQFree D 3 →
    ∃ i, 3 * (outN D i).card + 1 ≤ Fintype.card V := by
  induction tree with
  | @leaf W _ _ G _ small =>
    intro ne hf
    obtain ⟨a,_,low⟩ := exists_min_image univ (fun x => (outN G x).card) univ_nonempty
    exact ⟨a,SquareLift.RowRatio.small_order hf (fun x => low x (mem_univ _)) small⟩
  | @play W _ _ G _ U _ _ f nn nz answer _ ih =>
    intro ne hf
    refine adaptive hf nn nz ?_ answer
    intro a i hi T nt incl
    exact transfer (ih a i (mem_active.mp hi) T nt incl nt.to_subtype (isQFree_subtype hf (· ∈ T)))

end
end LeanCH.DirectCapstone.GapPotential

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_gap_plan {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    (plan : GapPotential.Plan (chAdj G n)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk t => ch_noCycle_to_isQFree loop bad k hk (t.trans hq)
  obtain ⟨i,small⟩ := plan.sound ⟨⟨0,hn⟩⟩ free
  rw [Fintype.card_fin] at small
  have bound := ch_minOutdeg_to_finset_card deg i
  omega

end LeanCH.DirectCapstone
