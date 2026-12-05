import checkpoints.shen_extension.TopRow
import checkpoints.shen_extension.TopRowFloors6
import checkpoints.shen_extension.TightRule2
import checkpoints.shen_extension.CollarRule

/-!
# Radius floors from the degree-nine reach recurrences

The symbolic floor bounds at cutoffs seven and eight hold at every graph
order. The two numerical corollaries take the exact finite recurrence values
as explicit hypotheses. Cutoff six is treated in `TopRowFloors6`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.TopRowFloors
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion CHRuleCatalog ProjectedQuotaTransfer
open RecursivePrefixBudget FifthStripAll RigidHost
open ShapeClimbAt (library_bankAt)
open ShapeClimbAvoid (Avoids AvoidFloor)
open DotTwoPassShellTransport (layer)
open ThinSuppliers (Thin TightR)

/-! ### `q = 7` -/

theorem sound7 :
    (∀ i, Floor 7 9 i ((TightRule.floorsT 7).getD i 0)) ∧
    (∀ i, AvoidFloor 7 9 (TightRule2.tightP 7) i ((TightRule2.tightT2 7).getD i 0)) ∧
    (∀ i, AvoidFloor 7 9 (TightRule2.looseP 7 (TightRule.floorsT 7)) i
      ((TightRule2.looseT2 7).getD i 0)) := by
  have pf : 0 < projectionFloor := Nat.succ_pos _
  have known : ∀ q' t, t ≤ TightRule.bankDegree 7 → NoHost q' t := fun q' t ht =>
    ShapeClimbMono.lower_hosts_every q' t (by
      have := ht.trans (min_le_right (7 + 1) (projectionFloor - 1))
      omega)
  have cr : TightRule.bankDegree 7 < 7 + 2 := lt_of_le_of_lt (min_le_left ..) (by omega)
  have bank := library_bankAt (r := 7+2) (by omega : 2 ≤ 7) cr (known 7)
  have seeds := ShapeClimbMono.seedAt_sound (q := 7) (K := 7/2+2) cr known
  have floors : ∀ i, Floor 7 (7+2) i ((TightRule.floorsT 7).getD i 0) :=
    (ShapeClimbMono.layersS_sound (by omega) bank seeds (7/2+2) (by omega)).2
  refine ⟨floors, ?_, ?_⟩
  · exact (ShapeClimbAvoid.layersA_sound (ShapeClimbAvoid.noX_sound 7 (7+2)) (by omega) bank
      floors (7/2+2) (by omega)).2
  · exact (ShapeClimbAvoid.layersA_sound (ShapeClimbAvoid.noX_sound 7 (7+2)) (by omega) bank
      floors (7/2+2) (by omega)).2

/-- **The floors at `q = 7`.** -/
theorem floors7_of_values
    (all7 : TightRule.floorsTF 7 = [1, 10, 18, 26, 34, 41, 48])
    (tight7 : TightRule2.tightT2F 7 = [1, 10, 18, 26, 34, 42, 48])
    (loose7 : TightRule2.looseT2F 7 = [1, 10, 18, 27, 35, 42, 49])
    {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 7)
    (reg : ∀ v ∈ V, (outN D V v).card = 9) : TopRow.Floors7 D V := by
  obtain ⟨fa, ft, fl⟩ := sound7
  have ea : TightRule.floorsT 7 = [1, 10, 18, 26, 34, 41, 48] := by
    rw [← TightRule.floorsTF_eq]; exact all7
  have et : TightRule2.tightT2 7 = [1, 10, 18, 26, 34, 42, 48] := by
    rw [← TightRule2.tightT2F_eq]; exact tight7
  have el : TightRule2.looseT2 7 = [1, 10, 18, 27, 35, 42, 49] := by
    rw [← TightRule2.looseT2F_eq]; exact loose7
  have deg : ∀ v ∈ V, 9 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have A : ∀ i v, v ∈ V → ([1, 10, 18, 26, 34, 41, 48] : List ℕ).getD i 0 ≤ (ball D V v i).card :=
    fun i v hv => by have := fa i D V free deg v hv; rwa [ea] at this
  have floorsL : ∀ i, Floor 7 (7+2) i ((TightRule.floorsT 7).getD i 0) := fa
  have looseOf : ∀ v ∈ V, ¬ CollarTwo.Tight D V 7 v → ∀ i,
      ([1, 10, 18, 27, 35, 42, 49] : List ℕ).getD i 0 ≤ (ball D V v i).card := by
    intro v hv nt i
    have := fl i D V free reg v hv (TightRule2.loose_avoids (by norm_num) floorsL D V free reg v hv nt)
    rwa [el] at this
  have tightOf : ∀ v ∈ V, CollarTwo.Tight D V 7 v → ∀ i,
      ([1, 10, 18, 26, 34, 42, 48] : List ℕ).getD i 0 ≤ (ball D V v i).card := by
    intro v hv t i
    have := ft i D V free reg v hv (TightFloors.tight_avoids free (by norm_num) reg hv t)
    rwa [et] at this
  refine ⟨fun v hv => A 2 v hv, fun v hv => A 3 v hv, fun v hv => A 4 v hv, fun v hv => A 5 v hv,
    fun v hv thin => ?_, fun v hv nthin => ?_⟩
  · by_cases t : CollarTwo.Tight D V 7 v
    · have := tightOf v hv t 4
      have := tightOf v hv t 5
      simp only [List.getD_cons_succ, List.getD_cons_zero] at *
      omega
    · have := looseOf v hv t 4
      have := looseOf v hv t 5
      simp only [List.getD_cons_succ, List.getD_cons_zero] at *
      omega
  · have nt : ¬ CollarTwo.Tight D V 7 v := fun t => nthin (by unfold Thin; have := t.1; omega)
    exact looseOf v hv nt 3

/-! ### `q = 8` -/

theorem sound8 : ∀ i, Floor 8 9 i ((CollarRule.floorsC 8).getD i 0) := by
  have pf : 0 < projectionFloor := Nat.succ_pos _
  have known : ∀ q' t, t ≤ CollarRule.bankDegree 8 → NoHost q' t := fun q' t ht =>
    ShapeClimbMono.lower_hosts_every q' t (by
      have := ht.trans (min_le_right 8 (projectionFloor - 1))
      omega)
  have cr : CollarRule.bankDegree 8 < 8 + 1 := lt_of_le_of_lt (min_le_left ..) (Nat.lt_succ_self 8)
  have bank := library_bankAt (r := 8+1) (by omega : 2 ≤ 8) cr (known 8)
  have seeds := ShapeClimbMono.seedAt_sound (q := 8) (K := 8/2+1) cr known
  exact (ShapeClimbX.layersX_sound (CollarRowDips.collarRowX2_sound 8 (8+1)) (by omega) bank seeds
    (8/2+1) (by omega)).2

theorem floors8_of_values
    (all8 : CollarRule.floorsCF 8 = [1, 10, 18, 27, 35, 43, 50])
    {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 8)
    (reg : ∀ v ∈ V, (outN D V v).card = 9) :
    (∀ v ∈ V, 35 ≤ (ball D V v 4).card) ∧ (∀ v ∈ V, 43 ≤ (ball D V v 5).card) := by
  have e : CollarRule.floorsC 8 = [1, 10, 18, 27, 35, 43, 50] := by
    rw [← CollarRule.floorsCF_eq]; exact all8
  have deg : ∀ v ∈ V, 9 ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have := sound8 4 D V free deg v hv; rwa [e] at this
  · have := sound8 5 D V free deg v hv; rwa [e] at this

#print axioms sound7
#print axioms sound8
#print axioms floors7_of_values
#print axioms floors8_of_values

end LeanCH.BR.TopRowFloors
