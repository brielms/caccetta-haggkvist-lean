import checkpoints.direct_capstone.DirectCH.RankedLaw
import checkpoints.direct_capstone.DirectCH.CH3Capstone
import checkpoints.direct_capstone.DirectCH.TransportPrime

/-! # Weighted Sullivan inequalities on the same vertex and the prime certificate target -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Ranked
open PathPrune SquareRate CH3Capstone UnitLoads

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {p : V → V → ℕ} {z w : V → ℝ} {y : V → V → V → ℝ}

/-- At three, every collected corner is in both exact second neighborhoods. -/
lemma both_second (D : V → V → Prop) [DecidableRel D] (l : V) :
    rowSet (flipSet (band D 3 1)) l ⊆ CH3Capstone.secondOutN D l ∩ CH3Capstone.secondOutN (revAdj D) l := by
  intro j hj
  obtain ⟨gap,a,b⟩ := band_mem.mp (flip_mem.mp (row_mem.mp hj))
  obtain ⟨ne,jl,lj⟩ := mem_gaps.mp gap
  obtain ⟨k, jk, x, kx, xeq⟩ := a
  obtain ⟨i, li, u, iu, ueq⟩ := b
  change x = l at xeq
  change u = j at ueq
  subst x u
  apply mem_inter.mpr
  constructor
  · exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,mem_outN.mpr li,mem_outN.mpr iu⟩,
      fun h => (mem_union.mp h).elim (fun e => lj (mem_outN.mp e))
        (fun e => ne (mem_singleton.mp e))⟩
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨k,mem_outN.mpr kx,mem_outN.mpr jk⟩,
    fun h => (mem_union.mp h).elim (fun e => by have hit := mem_outN.mp e; exact jl hit)
      (fun e => ne (mem_singleton.mp e))⟩

/-- A single probability vector over actions can cover all weights,
even when no one specific order does. -/
def Adaptive (D : V → V → Prop) [DecidableRel D] :=
  ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → ∃ p l, 0 ≤ balance D p w l

theorem Flexible.adaptive {I : Type} [Fintype I] {P : I → V → V → ℕ} {v : I → V}
    (ok : Flexible D P v) : Adaptive D := by
  intro w nw
  obtain ⟨a,le⟩ := ok w nw
  exact ⟨P a,v a,le⟩

theorem Robust.adaptive (r : Robust D p) : Adaptive D :=
  fun w nw => ⟨p,r w nw⟩

theorem Adaptive.weighted (r : Adaptive D) (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i) :
    ∃ l, 2 * (∑ j ∈ outN D l, w j) ≤ (∑ j ∈ inN D l, w j) +
        (∑ j ∈ CH3Capstone.secondOutN D l ∩ CH3Capstone.secondOutN (revAdj D) l, w j) ∧
      w l + 3 * (∑ j ∈ outN D l, w j) ≤ ∑ j, w j := by
  obtain ⟨p,l,win⟩ := r w nw
  have shift := win.trans (pivot_bound hf nw p l)
  have cap := (column_bound hf (t := 1) (positions_mem.mpr (by decide)) nw p l).trans
    (sum_le_sum_of_subset_of_nonneg (both_second D l) (fun j _ _ => nw j))
  unfold balance at win
  exact ⟨l,by linarith only [win,cap],by linarith only [shift]⟩

theorem Robust.weighted (r : Robust D p) (hf : IsQFree D 3) (nw : ∀ i, 0 ≤ w i) :
    ∃ l, 2 * (∑ j ∈ outN D l, w j) ≤ (∑ j ∈ inN D l, w j) +
        (∑ j ∈ CH3Capstone.secondOutN D l ∩ CH3Capstone.secondOutN (revAdj D) l, w j) ∧
      w l + 3 * (∑ j ∈ outN D l, w j) ≤ ∑ j, w j :=
  r.adaptive.weighted hf nw

theorem Certificate.forward_sullivan (c : Certificate D p z y)
    (hf : IsQFree D 3) : ForwardSullivanUnweighted D := by
  intro _
  obtain ⟨l,le,_⟩ := c.test.weighted hf (w := 1) (fun _ => zero_le_one)
  have inc : (∑ j ∈ CH3Capstone.secondOutN D l ∩ CH3Capstone.secondOutN (revAdj D) l, (1 : V → ℝ) j) ≤
      ∑ j ∈ CH3Capstone.secondOutN D l, (1 : V → ℝ) j :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => zero_le_one)
  have hit := le.trans (add_le_add_right inc _)
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one] at hit
  exact ⟨l,by exact_mod_cast hit⟩

/-- A condition on the graph alone. It does not ask where the
common shifted load lies relative to the total weight. -/
def Flat (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∃ c, ∀ i, x i + 3 * (∑ j ∈ outN D i, x j) = c

omit [DecidableEq V] in
theorem first_flat [Nonempty V] (F : ShiftFirst D 3) : Flat D :=
  ⟨forward D, fun i => (forward_exact F i).1, (∑ i, forward D i) + 1, fun i => by
    linarith only [(forward_exact F i).2]⟩

def Certified (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ p z y, Certificate D p z y

end Ranked

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone
open SquareLift.Ranked UnitLoads TiedNeighborhoods

/-- A graph-only sufficient condition, allowing either orientation.
The hypothesis makes no reference to minimality or the shifted inverse. -/
theorem literal_CH3_of_prime_ranked_laws
    (rule : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      Flat D → Flat (revAdj D) → Certified D ∨ Certified (revAdj D)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_ranked_laws
  intro m hm D _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact rule m hm D first.free sat first.prime first.split_heads first.reverse.split_heads
    (first_flat first) (first_flat first.reverse)

/-- The graph player may also choose an order after seeing the price. -/
theorem literal_CH3_of_adaptive_ranked_laws
    (rule : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      Flat D → Flat (revAdj D) → Adaptive D ∨ Adaptive (revAdj D)) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_pivot_rule
  intro m hm D _ f sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have pay {G : Fin m → Fin m → Prop} [DecidableRel G]
      (F : ShiftFirst G 3) (h : Adaptive G) : One G := by
    obtain ⟨p,l,le⟩ := h _ (fun i => (PathPrune.forward_exact F i).1.le)
    exact ⟨p,l,(by norm_num : (-1 : ℝ) < 0).trans_le le⟩
  exact (rule m hm D f.free sat f.prime f.split_heads f.reverse.split_heads
    (first_flat f) (first_flat f.reverse)).imp (pay f) (pay f.reverse)

end LeanCH.DirectCapstone
