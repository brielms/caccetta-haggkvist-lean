import checkpoints.direct_capstone.DirectCH.RimDebt

/-! # One shared discount schedule on all subsets of a row -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel.Graded
open Finset
open scoped Classical
noncomputable section

open PathPrune SeymourCuts

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r k b d s p L : ℕ} {S T U H : Finset V}

variable {i j v : V}

variable (C : Context D r k b)

def Valid (D : V → V → Prop) [DecidableRel D] (r : ℕ) (U H : Finset V) : Prop :=
  H ⊆ U ∧ ∀ T ⊆ U, T.Nonempty → r + T.card ≤ (closed D T).card + (T ∩ H).card

private def Full (D : V → V → Prop) [DecidableRel D] (r : ℕ) (U H T : Finset V) : Prop :=
  T ⊆ U ∧ T.Nonempty ∧ r + T.card = (closed D T).card + (T ∩ H).card

private lemma merge (ok : Valid D r U H) (a : Full D r U H S) (b : Full D r U H T)
    (ne : (S ∩ T).Nonempty) : Full D r U H (S ∪ T) := by
  have st := union_subset a.1 b.1
  have une := a.2.1.mono (show S ⊆ S ∪ T from subset_union_left)
  refine ⟨st,une,(ok.2 _ st une).antisymm ?_⟩
  have ub : closed D (S ∪ T) ⊆ closed D S ∪ closed D T := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with i | i
      · exact mem_union_left _ (mem_union_left _ i)
      exact mem_union_right _ (mem_union_left _ i)
    obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
    rcases mem_union.mp hj with h | h
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,h,e⟩))
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨j,h,e⟩))
  have small := card_le_card (inter_subset_inter (closed_mono D (T := S ∩ T)
    (U := S) inter_subset_left) (closed_mono D (T := S ∩ T) (U := T) inter_subset_right))
  rw [inter_self] at small
  have high := card_le_card ub
  have m := card_union_add_card_inter (closed D S) (closed D T)
  have n := card_union_add_card_inter S T
  have q := card_union_add_card_inter (S ∩ H) (T ∩ H)
  rw [show (S ∩ H) ∪ (T ∩ H) = (S ∪ T) ∩ H by ext; simp; tauto,
      show (S ∩ H) ∩ (T ∩ H) = (S ∩ T) ∩ H by ext; simp] at q
  have low := ok.2 _ (inter_subset_left.trans a.1) ne
  have e := a.2.2
  have f := b.2.2
  omega

include C in
/-- Uncross intersecting tight sets. Maximal ones are disjoint,
so the local packing bound pays the entire row at once. -/
theorem Context.parent (i : V) :
    ∃ H, Valid D r (outN D i) H ∧ H.card ≤ 2 * (k * b) := by
  let U := outN D i
  have start : Valid D r U U := by
    refine ⟨Subset.refl _,fun T st ne => ?_⟩
    rw [inter_eq_left.mpr st]
    obtain ⟨j,hj⟩ := ne
    exact Nat.add_le_add_right ((C.rows j).trans (card_le_card (fun a h =>
      mem_union_right T (mem_biUnion.mpr ⟨j,hj,h⟩)))) _
  obtain ⟨H,hH,best⟩ := exists_min_image (univ.filter (Valid D r U)) Finset.card
    ⟨U,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  have ok := (mem_filter.mp hH).2
  let P (S : Finset V) := Full D r U H S ∧ ∀ T, Full D r U H T → S ⊆ T → T.card ≤ S.card
  let A := univ.filter P
  have covered : H ⊆ A.biUnion (fun T => T ∩ H) := by
    intro j hj
    have ex : ¬ Valid D r U (H.erase j) := fun v =>
      (card_erase_lt_of_mem hj).not_ge (best _ (mem_filter.mpr ⟨mem_univ _,v⟩))
    have failed : ¬ ∀ T ⊆ U, T.Nonempty →
        r + T.card ≤ (closed D T).card + (T ∩ H.erase j).card := fun h =>
      ex ⟨(erase_subset _ _).trans ok.1,h⟩
    push Not at failed
    obtain ⟨T,st,ne,bad⟩ := failed
    have le := ok.2 _ st ne
    rw [show T ∩ H.erase j = (T ∩ H).erase j by ext; simp; tauto] at bad
    have mem : j ∈ T ∩ H := by
      by_contra miss
      rw [erase_eq_of_notMem miss] at bad
      omega
    have eq := card_erase_add_one mem
    have tight : Full D r U H T := ⟨st,ne,by omega⟩
    let B := univ.filter fun S => Full D r U H S ∧ j ∈ S
    have neB : B.Nonempty := ⟨T,mem_filter.mpr ⟨mem_univ _,tight,(mem_inter.mp mem).1⟩⟩
    obtain ⟨S,hS,top⟩ := exists_max_image B Finset.card neB
    obtain ⟨full,js⟩ := (mem_filter.mp hS).2
    have h : S ∈ A := mem_filter.mpr ⟨mem_univ _,full,fun W fw sw =>
      top W (mem_filter.mpr ⟨mem_univ _,fw,sw js⟩)⟩
    exact mem_biUnion.mpr ⟨S,h,mem_inter.mpr ⟨js,hj⟩⟩
  have full (T) (h : T ∈ A) : Full D r U H T := (mem_filter.mp h).2.1
  have dis : (A : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT diff
    refine disjoint_left.mpr fun j hj gj => ?_
    have join := merge ok (full S hS) (full T hT) ⟨j,mem_inter.mpr ⟨hj,gj⟩⟩
    have a := (mem_filter.mp hS).2.2 _ join subset_union_left
    have b := (mem_filter.mp hT).2.2 _ join subset_union_right
    exact diff ((eq_of_subset_of_card_le subset_union_left a).trans
      (eq_of_subset_of_card_le subset_union_right b).symm)
  have cap := C.disjoint_cost (A := A) (fun T h => ⟨(full T h).2.1,i,(full T h).1⟩) dis
  refine ⟨H,ok,(card_le_card covered).trans (card_biUnion_le.trans (le_trans ?_ cap))⟩
  refine sum_le_sum fun T h => ?_
  have eq := (full T h).2.2
  unfold need
  omega

end
end LeanCH.DirectCapstone.Wheel.Graded
