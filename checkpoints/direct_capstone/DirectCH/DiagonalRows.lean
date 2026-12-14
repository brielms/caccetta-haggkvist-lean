import checkpoints.direct_capstone.DirectCH.MultiResidualBCCT

/-! # Restoring prescribed directions without decreasing the total row size -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D P H : V → V → Prop} {k i : ℕ}


def restore (P : V → V → Prop) (A : V → Finset V) (x : V) : Finset V :=
  multiRowSet P x ∪ (A x).filter fun y => ¬ P y x

def OrientedRows (A : V → Finset V) : Prop := ∀ x y, y ∈ A x → x ∈ A y → x = y

variable {A : V → Finset V}

lemma restored (base : ClosedExt D k P) (ori : OrientedRows A) :
    ClosedExt D k (fun x y => y ∈ restore P A x) := by
  refine ⟨fun x => mem_union_left _ (mem_multiRowSet.mpr (base.refl x)),
    fun x y h => mem_union_left _ (mem_multiRowSet.mpr (base.contains_reach x y h)), ?_⟩
  intro x y xy yx
  simp only [restore, mem_union, mem_multiRowSet, mem_filter] at xy yx
  rcases xy with a|⟨a,b⟩ <;> rcases yx with c|⟨c,d⟩
  · exact base.oriented x y a c
  · exact (d a).elim
  · exact (b c).elim
  · exact ori x y a c

/-- For every deleted entry the reverse direction was absent and is now present. -/
theorem restore_size (P : V → V → Prop) (ori : OrientedRows A) :
    ∑ x, (A x).card ≤ ∑ x, (restore P A x).card := by
  let L := fun x y => y ∈ A x ∧ y ∉ restore P A x
  let G := fun x y => y ∈ restore P A x ∧ y ∉ A x
  have reverse (x y) : (if L x y then 1 else 0) ≤ (if G y x then 1 else 0) := by
    by_cases h : L x y
    · have p : P y x := by
        by_contra no
        exact h.2 (mem_union_right _ (mem_filter.mpr ⟨h.1,no⟩))
      have g : G y x := by
        refine ⟨mem_union_left _ (mem_multiRowSet.mpr p), fun z => ?_⟩
        have e := ori x y h.1 z
        subst y
        exact h.2 (mem_union_left _ (mem_multiRowSet.mpr p))
      simp [h,g]
    simp [h]
  have cap := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => reverse x y
  rw [sum_comm (f := fun x y => if G y x then 1 else 0)] at cap
  have eq (S T : Finset V) : (∑ y, if y ∈ S ∧ y ∉ T then 1 else 0) = (S \ T).card := by
    rw [← card_filter]
    congr 1
    ext; simp
  simp only [L,G,eq] at cap
  have a := sum_le_sum (s := univ) fun x _ => (show
      (A x).card + (restore P A x \ A x).card ≤
      (restore P A x).card + (A x \ restore P A x).card from by
        have b := card_inter_add_card_sdiff (A x) (restore P A x)
        have c := card_inter_add_card_sdiff (restore P A x) (A x)
        rw [inter_comm] at c
        omega)
  simp only [sum_add_distrib] at a
  omega

def extras (D : V → V → Prop) (k : ℕ) (S T : Finset V) :=
  ∑ j ∈ Icc 1 (k - 1), (closedReachLe D j T \ closedReachLe D j S).card

theorem restore_cost (D P : V → V → Prop) (k : ℕ) (ori : OrientedRows A) :
    (∑ x, psiQ D k (restore P A x)) ≤
      (∑ x, psiQ D k (A x)) + ∑ x, extras D k (A x) (multiRowSet P x) := by
  have row (x : V) (j : ℕ) :
      (closedReachLe D j (restore P A x) \ restore P A x).card + (restore P A x).card ≤
        (closedReachLe D j (A x) \ A x).card +
          (closedReachLe D j (multiRowSet P x) \ closedReachLe D j (A x)).card + (A x).card := by
    have sub : closedReachLe D j (restore P A x) ⊆
        closedReachLe D j (A x) ∪ closedReachLe D j (multiRowSet P x) := by
      intro y hy
      rw [closedReachLe_biUnion_singleton] at hy
      obtain ⟨z,hz,yz⟩ := mem_biUnion.mp hy
      rw [closedReachLe_biUnion_singleton, closedReachLe_biUnion_singleton D j (multiRowSet P x)]
      rcases mem_union.mp hz with m|m
      · exact mem_union_right _ (mem_biUnion.mpr ⟨z,m,yz⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨z,(mem_filter.mp m).1,yz⟩)
    rw [card_sdiff_add_card_eq_card (show restore P A x ⊆ closedReachLe D j _ from subset_union_left),
      add_right_comm _ _ (A x).card,
      card_sdiff_add_card_eq_card (show A x ⊆ closedReachLe D j _ from subset_union_left)]
    have b := card_union_add_card_inter (closedReachLe D j (A x)) (closedReachLe D j (multiRowSet P x))
    have c := card_inter_add_card_sdiff (closedReachLe D j (multiRowSet P x)) (closedReachLe D j (A x))
    rw [inter_comm] at c
    have := card_le_card sub
    omega
  have a := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := Icc 1 (k-1)) fun j _ => row x j
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at a
  have b := Nat.mul_le_mul_left (Icc 1 (k-1)).card (restore_size P ori)
  unfold psiQ extras
  omega

end
end LeanCH.DirectCapstone.DiagonalRepair
