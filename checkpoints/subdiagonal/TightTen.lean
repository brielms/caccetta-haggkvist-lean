import checkpoints.shen_extension.TightRule2

/-! At cutoff ten and degree twelve, the two types of roots have different
radius-five floors. The tight roots also supply a radius-seven floor for the
two-collar inequality. Each step below checks just the proposed next floor. -/

namespace LeanCH.BR.TightTen
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget
open ShapeClimbFast ShapeClimbAvoid

private def bank : List Comparison := (List.range 8).map fun i => ⟨i + 1, 0, 0⟩

private theorem bank_sound : ∀ b ∈ bank, Valid 10 b ∧ b.degree ≤ 12 ∧ NoHost 10 b.degree := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  have h := List.mem_range.mp hi
  exact ⟨⟨floor_zero, floor_zero⟩, by dsimp; omega,
    ShapeClimbMono.lower_hosts_every 10 (i + 1) (by change i + 1 < 9; omega)⟩

private abbrev Floors (fs : List ℕ) := ∀ i, Floor 10 12 i (fs.getD i 0)
private abbrev AvoidFloors (A : List ℕ → ℕ → Bool) (g : List ℕ) :=
  ∀ i, AvoidFloor 10 12 A i (g.getD i 0)

private theorem append_floor {P : ℕ → ℕ → Prop} {xs : List ℕ} {v : ℕ}
    (prior : ∀ i, P i (xs.getD i 0)) (next : P xs.length v) (zero : ∀ i, P i 0) :
    ∀ i, P i ((xs ++ [v]).getD i 0) := by
  intro i
  rcases lt_trichotomy i xs.length with h | rfl | h
  · rw [List.getD_append _ _ _ _ h]
    exact prior i
  · rw [List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]
    exact next
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    exact zero i

private theorem base : Floors [1, 13] :=
  (ShapeClimbDead3.layers3_sound (q := 10) (r := 12) (by decide) bank_sound 0 (by decide)).2

private theorem add_floor {fs : List ℕ} {k F : ℕ} (old : Floors fs) (len : fs.length = k+2)
    (time : k+2 ≤ 10) (fit : F < fs.getD (k+1) 0 + 12)
    (check : CanRaise3F (tableAt 10 12 bank fs k) 10 12 k fs F bank) :
    Floors (fs ++ [F+1]) := by
  apply append_floor old _ (fun _ => floor_zero)
  rw [len]
  exact ShapeClimbDead3.advance3 old time fit bank_sound
    ((canRaise3F_iff 10 12 k fs F bank (k+2) 26).mp check)

private theorem add_avoid {fs g : List ℕ} {A : List ℕ → ℕ → Bool} {k F : ℕ}
    (fl : Floors fs) (old : AvoidFloors A g) (len : g.length = k+2)
    (time : k+2 ≤ 10) (fit : F < g.getD (k+1) 0 + 12)
    (check : CanRaiseAF (tableAt 10 12 bank fs k) A noX 10 12 k fs g F bank) :
    AvoidFloors A (g ++ [F+1]) := by
  apply append_floor old _ (fun _ => avoidFloor_zero)
  rw [len]
  exact advanceA (noX_sound 10 12) fl old time fit bank_sound
    ((canRaiseAF_iff A noX 10 12 k fs g F bank (k+2) 26).mp check)

private theorem restrict_roots {A : List ℕ → ℕ → Bool} {fs : List ℕ} (fl : Floors fs) :
    AvoidFloors A fs := fun i D V free reg u hu _ =>
  fl i D V free (fun v hv => (reg v hv).ge) u hu

private abbrev fs : List ℕ := [1, 13, 24, 35, 46]
private abbrev tight := TightRule2.tightP 10
private abbrev loose := TightRule2.looseP 10 fs

set_option maxHeartbeats 4000000

private theorem floor2 : Floors [1, 13, 24] :=
  add_floor (k := 0) (F := 23) base rfl (by decide) (by decide) (by decide +kernel)

private theorem floor3 : Floors [1, 13, 24, 35] :=
  add_floor (k := 1) (F := 34) floor2 rfl (by decide) (by decide) (by decide +kernel)

private theorem all_floors : Floors fs :=
  add_floor (k := 2) (F := 45) floor3 rfl (by decide) (by decide) (by decide +kernel)

private theorem loose3 : AvoidFloors loose [1, 13, 24, 36] :=
  add_avoid (k := 1) (F := 35) all_floors (restrict_roots floor2) rfl (by decide) (by decide)
    (by decide +kernel)

private theorem loose4 : AvoidFloors loose [1, 13, 24, 36, 47] :=
  add_avoid (k := 2) (F := 46) all_floors loose3 rfl (by decide) (by decide) (by decide +kernel)

private theorem loose5 : AvoidFloors loose [1, 13, 24, 36, 47, 57] :=
  add_avoid (k := 3) (F := 56) all_floors loose4 rfl (by decide) (by decide) (by decide +kernel)

private theorem tight5 : AvoidFloors tight [1, 13, 24, 35, 46, 57] :=
  add_avoid (k := 3) (F := 56) all_floors (restrict_roots all_floors) rfl (by decide) (by decide)
    (by decide +kernel)

private theorem tight6 : AvoidFloors tight [1, 13, 24, 35, 46, 57, 67] :=
  add_avoid (k := 4) (F := 66) all_floors tight5 rfl (by decide) (by decide) (by decide +kernel)

private theorem tight7 : AvoidFloors tight [1, 13, 24, 35, 46, 57, 67, 75] :=
  add_avoid (k := 5) (F := 74) all_floors tight6 rfl (by decide) (by decide) (by decide +kernel)

/-- At degree twelve, any nonempty graph with no cycle of length at most ten has
at least 113 vertices. In particular this excludes orders 111 and 112. -/
theorem order_gt_112 {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V 10)
    (ne : V.Nonempty) (deg : ∀ v ∈ V, 12 ≤ (outN D V v).card) : 112 < V.card :=
  TightRule2.tight_bound2 (q := 10) (by decide)
    (fun _ _ hf hr _ hu ht => TightFloors.tight_avoids hf (by decide) hr hu ht)
    (TightRule2.loose_avoids (by decide) all_floors) tight7 loose5 (by decide) (by decide) free ne deg

/-- info: 'LeanCH.BR.TightTen.order_gt_112' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_gt_112

end LeanCH.BR.TightTen
