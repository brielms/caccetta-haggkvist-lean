import checkpoints.direct_capstone.DirectCH.ThirdClash

/-! # An exact strict bound at every deletion of a first shifted failure -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

open UnitLoads SquareRate
variable {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]

abbrev Child (k : V) := ↥((univ : Finset V).erase k)

def induced (D : V → V → Prop) (k : V) (i j : Child k) := D i j

instance (D : V → V → Prop) [DecidableRel D] (k : V) :
    DecidableRel (induced D k) := fun i j => inferInstanceAs (Decidable (D i j))

def heads (D : V → V → Prop) [DecidableRel D] (k : V) : Finset (Child k) :=
  univ.filter fun i => D k i

def reduced (D : V → V → Prop) [DecidableRel D] (k i : V) :=
  weights D 3 i - shiftInverse D 3 i k

def deletedMass (D : V → V → Prop) [DecidableRel D] (k : V) :=
  ∑ i : Child k, reduced D k i

private lemma separated (k : V) (f : V → ℝ) :
    (∑ i : Child k, f i) + f k = ∑ i, f i := by
  rw [sum_coe_sort]
  exact sum_erase_add _ _ (mem_univ k)

private lemma positive (F : ShiftFirst D 3) (k i : V) : 0 < reduced D k i := by
  let _ : Nonempty V := ⟨k⟩
  have opp : ∃ j, i ≠ j ∧ j ≠ k := by
    obtain ⟨j,e⟩ := F.has_exit i
    by_cases eq : j = k
    · subst j
      obtain ⟨l,g⟩ := F.has_exit k
      refine ⟨l,?_,?_⟩
      · rintro rfl
        exact isQFree_asym (by decide) F.free e g
      rintro rfl
      exact isQFree_irrefl (by decide) F.free _ g
    refine ⟨j,?_,eq⟩
    rintro rfl
    exact isQFree_irrefl (by decide) F.free _ e
  obtain ⟨j,ne,off⟩ := opp
  have gt : 0 < ∑ l ∈ univ.erase k, shiftInverse D 3 i l :=
    sum_pos' (fun l _ => F.inverse_nonneg i l)
      ⟨j,mem_erase.mpr ⟨off,mem_univ _⟩,F.offdiag_pos ne⟩
  rw [reduced,weights,← sum_erase_add _ _ (mem_univ k),add_sub_cancel_right]
  exact gt

private lemma center_row (F : ShiftFirst D 3) (k i : V) :
    load D (reduced D k) i = (∑ j, reduced D k j) + 1 - (if i = k then 1 else 0) := by
  let _ : Nonempty V := ⟨k⟩
  have r : weights D 3 i + 3 * (∑ j ∈ outN D i, weights D 3 j) -
      (∑ j, weights D 3 j) = 1 := by
    simpa only [weights,Nat.cast_ofNat] using F.row_sum i
  have h := F.column i k
  simp only [Nat.cast_ofNat] at h
  simp only [load,reduced,sum_sub_distrib]
  linarith only [r,h]

theorem deletion_center (F : ShiftFirst D 3) (k : V) :
    Center (induced D k) (heads D k) (heads (revAdj D) k)
      (fun i => reduced D k i) (deletedMass D k) (reduced D k k) := by
  let w := reduced D k
  have total : deletedMass D k + w k = ∑ j, w j := separated k w
  have out (i : V) :
      (∑ j : Child k, if D i j then w j else 0) + (if D i k then w k else 0) =
        ∑ j ∈ outN D i, w j := by
    rw [outN,sum_filter]
    exact separated k (fun j => if D i j then w j else 0)
  obtain ⟨j,e⟩ := F.has_exit k
  have jk : j ≠ k := by rintro rfl; exact isQFree_irrefl (by decide) F.free _ e
  let _ : Nonempty (Child k) := ⟨⟨j,mem_erase.mpr ⟨jk,mem_univ _⟩⟩⟩
  refine ⟨fun i => positive F k i, sum_pos (fun i _ => positive F k i) univ_nonempty,
    positive F k k,rfl,?_,?_⟩
  · have hk : load D w k = (∑ j, w j) + 1 - (if k = k then 1 else 0) := center_row F k k
    rw [load,← total,← out,ite_eq_right (isQFree_irrefl (by decide) F.free k),
      add_zero,ite_eq_left rfl] at hk
    rw [heads,sum_filter]
    change 3 * (∑ j : Child k, if D k j then w j else 0) = _
    linarith only [hk]
  intro i
  have ik : i.val ≠ k := (mem_erase.mp i.property).1
  have hi : load D w i = (∑ j, w j) + 1 - (if i.val = k then 1 else 0) := center_row F k i
  rw [load,← total,← out,ite_eq_right ik] at hi
  have eq : i ∈ heads (revAdj D) k ↔ D i k := by
    rw [heads,mem_filter, and_iff_right (mem_univ i)]
    rfl
  rw [load,outN,sum_filter]
  change w i + 3 * (∑ j : Child k, if D i j then w j else 0) =
    deletedMass D k + 1 + w k - (if i ∈ heads (revAdj D) k then 3 * w k else 0)
  by_cases h : D i k
  · rw [ite_eq_left (eq.mpr h)]
    rw [ite_eq_left h] at hi
    linarith only [hi]
  rw [ite_eq_right (mt eq.mp h)]
  rw [ite_eq_right h] at hi
  linarith only [hi]

theorem deletedMass_reverse (D : V → V → Prop) [DecidableRel D] (k : V) :
    deletedMass (revAdj D) k = deletedMass D k := by
  have aux (G : V → V → Prop) [DecidableRel G] :
      deletedMass G k + reduced G k k = (∑ i, weights G 3 i) - weights (revAdj G) 3 k := by
    rw [deletedMass, separated k (reduced G k)]
    simp only [reduced,sum_sub_distrib,weights,shiftInverse_reverse,Matrix.transpose_apply]
  have a := aux D
  have b := aux (revAdj D)
  rw [weights_total D 3] at b
  have diag : shiftInverse (revAdj D) 3 k k = shiftInverse D 3 k k := by
    rw [shiftInverse_reverse]; rfl
  simp only [reduced,diag] at a b
  change deletedMass (revAdj D) k + (weights (revAdj D) 3 k - shiftInverse D 3 k k) =
    (∑ i, weights D 3 i) - weights D 3 k at b
  linarith only [a,b]

end
end LeanCH.DirectCapstone.VertexExchange
