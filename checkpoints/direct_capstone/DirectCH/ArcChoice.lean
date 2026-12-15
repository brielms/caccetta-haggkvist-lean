import checkpoints.direct_capstone.DirectCH.ArcCheapest
import checkpoints.direct_capstone.DirectCH.GapRepair
import checkpoints.direct_capstone.DirectCH.TransportPrime
import checkpoints.direct_capstone.DirectCH.CH3Capstone

/-! # Independent head prices on a single prime graph and its reverse -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ArcSavings
open Finset
open scoped Classical
noncomputable section

open Q3ArcHeadClosure

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w γ : V → ℝ} {h : V → V → ℝ}


open PathPrune UnitLoads

theorem of_first [Nonempty V] (F : ShiftFirst D 3) (sat : ShortReturnComplete D 3) :
    ShiftCore D (forward D) := by
  refine ⟨F.free, ?_, fun i => (forward_exact F i).1, ?_, ?_⟩
  · intro i
    ext k
    rw [ResidualFlow.mem_secondOutN]
    simp only [mem_sdiff,mem_univ,mem_insert,mem_union,mem_outN,mem_inN,true_and,not_or]
    constructor
    · rintro ⟨ne,no,j,ij,jk⟩
      exact ⟨ne,no,isQFree_no_tri (le_refl 3) F.free ij jk⟩
    rintro ⟨ne,no,back⟩
    exact ⟨ne,no,CH3Capstone.exists_twoPath_of_shortReturnComplete_nonAdj sat
      ⟨Ne.symm ne,no,back⟩⟩
  · intro i
    linarith only [(forward_exact F i).2]
  intro S ne proper y pos
  obtain ⟨i,_,hi⟩ := (ssubset_iff_of_subset (subset_univ S)).mp proper
  obtain ⟨j,hj⟩ := ne
  let z (k : V) := if k ∈ S then y k else 0
  have nn (k) : 0 ≤ z k := by
    unfold z
    split_ifs with hk
    · exact (pos k hk).le
    exact le_rfl
  have zj : 0 < z j := by simpa [z,hj] using pos j hj
  obtain ⟨x,hx,le⟩ := F.boundary z nn ⟨j,zj⟩ ⟨i,by simp [z,hi]⟩
  have xs : x ∈ S := by
    by_contra no
    simp [z,no] at hx
  have part (U : Finset V) : (∑ k ∈ U, z k) = ∑ k ∈ U ∩ S, y k := by
    unfold z
    rw [← sum_filter (s := U) (p := fun k => k ∈ S) (f := y),filter_mem_eq_inter]
  rw [part,part,univ_inter,show z x = y x from ite_eq_left xs] at le
  exact ⟨x,xs,by simpa using le⟩

theorem rates [Nonempty V] (C : ShiftCore D w) :
    ∃ h, Rates D w h ∧ ∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j := by
  have ex (i : V) : ∃ r, RowRates (fun S => ∑ y ∈ reachGap D i S, w y) w (outN D i) r :=
    exists_rowRates _ (by
      have : reachGap D i ∅ = ∅ := by ext k; simp [mem_reachGap]
      simp [this]) (fun _ _ sub => sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨kg,x,hx,hxk⟩ := mem_reachGap.mp hk
        exact mem_reachGap.mpr ⟨kg,x,sub hx,hxk⟩) (fun k _ _ => (C.hw_pos k).le)) C.hw_pos (outN D i)
  choose h R using ex
  exact ⟨h,R,fun i _ hj => shiftCore_rates_gt_two_thirds C i (R i) hj⟩

/-- A single strict comparison. The full knot test allows every incoming
rate, and the two-choice test needs only the smallest one. -/
def Wins (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) :=
  (∑ j, w j * best D w h j) < ∑ j, w j

theorem win_of_saving (pos : ∀ i, 0 < w i) (R : Rates D w h)
    (ok : (∑ j, w j * initial D w h j) < (∑ j, w j) + ∑ j, w j * saving D w h j) :
    Wins D w h := by
  apply lt_of_le_of_lt (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (cheapest R j) (pos j).le)
  simp only [mul_sub,sum_sub_distrib]
  exact sub_lt_iff_lt_add.mpr ok

end
end LeanCH.DirectCapstone.ArcSavings

namespace LeanCH.DirectCapstone
open Finset ArcSavings UnitLoads PathPrune TiedNeighborhoods

/-- Both directions use the same minimal graph. Only one has to win. -/
theorem literal_CH3_of_arc_choices
    (test : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D 3 → ShortReturnComplete D 3 → Prime D →
      ∀ h g, Rates D (forward D) h → Rates (revAdj D) (forward (revAdj D)) g →
      (∀ i, ∀ j ∈ outN D i, (2 : ℝ) / 3 < h i j) →
      (∀ i, ∀ j ∈ outN (revAdj D) i, (2 : ℝ) / 3 < g i j) →
      Wins D (forward D) h ∨ Wins (revAdj D) (forward (revAdj D)) g) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_discount_rule
  intro n m hm _ D _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have C := of_first first sat
  have B := of_first first.reverse (CH3Capstone.shortReturnComplete_revAdj sat)
  obtain ⟨h,R,lo⟩ := rates C
  obtain ⟨g,S,lb⟩ := rates B
  exact False.elim ((test m hm D first sat first.prime h g R S lo lb).elim
    (core_best C R).not_gt (core_best B S).not_gt)

end LeanCH.DirectCapstone
