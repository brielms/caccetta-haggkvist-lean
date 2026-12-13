import checkpoints.direct_capstone.DirectCH.ForkCharge

/-! # What an unassigned independent triple must leave uncovered -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

variable {c : ℕ}

omit [Fintype V] in
private lemma count (A B C : Finset V) :
    A.card + B.card + C.card + ((A ∩ B) ∩ C).card =
      ((A ∪ B) ∪ C).card + (A ∩ B).card + (B ∩ C).card + (C ∩ A).card := by
  have m := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right] at m
  have k := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [show A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C by ext; simp] at k
  have h := card_union_add_card_inter A B
  rw [inter_comm C A]
  omega

def blind (D : V → V → Prop) [DecidableRel D] (x y z : V) :=
  pool D x y \ outN D z

lemma extra_rot (D : V → V → Prop) [DecidableRel D] (x y z : V) :
    extra D x y z = extra D y z x := by
  ext; simp only [extra, pool, mem_inter]; tauto

private lemma meet (D : V → V → Prop) [DecidableRel D] (x y z : V) :
    blind D x y z ∩ blind D y z x = extra D x y z := by
  ext i
  simp only [blind, pool, extra, mem_inter, mem_sdiff, holes, mem_filter, mem_univ,
    true_and, mem_outN]
  tauto

private lemma outside (D : V → V → Prop) [DecidableRel D] (x y z : V) :
    blind D x y z ⊆ univ \ (outN D x ∪ outN D y ∪ outN D z) := by
  intro i hi
  obtain ⟨a, b⟩ := mem_sdiff.mp hi
  obtain ⟨l, r⟩ := mem_inter.mp a
  refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
  simp only [holes, mem_filter, mem_univ, true_and, mem_union, mem_outN] at l r b ⊢
  tauto

/-- The three sets of unseen targets overlap precisely at common
nonneighbors. The three outgoing neighborhoods overlap at common
successors, which make the bound stronger. -/
theorem cover (D : V → V → Prop) [DecidableRel D] (x y z : V) :
    (outN D x).card + (outN D y).card + (outN D z).card +
      (core D x y ∩ outN D z).card +
      (blind D x y z).card + (blind D y z x).card + (blind D z x y).card ≤
    Fintype.card V + (core D x y).card + (core D y z).card + (core D z x).card +
      2 * (extra D x y z).card := by
  have a := count (outN D x) (outN D y) (outN D z)
  have b := count (blind D x y z) (blind D y z x) (blind D z x y)
  have e : extra D x y z ∩ blind D z x y = extra D x y z := by
    rw [inter_eq_left]
    intro i hi
    simp only [extra, blind, pool, holes, mem_inter, mem_sdiff, mem_filter, mem_univ,
      true_and, mem_outN] at hi ⊢
    tauto
  rw [meet, e, meet, meet, ← extra_rot D y z x, ← extra_rot D x y z] at b
  let U := outN D x ∪ outN D y ∪ outN D z
  have sub : blind D x y z ∪ blind D y z x ∪ blind D z x y ⊆ univ \ U := by
    have l := outside D y z x
    have r := outside D z x y
    rw [show outN D y ∪ outN D z ∪ outN D x = U by unfold U; ac_rfl] at l
    rw [show outN D z ∪ outN D x ∪ outN D y = U by unfold U; ac_rfl] at r
    exact union_subset (union_subset (outside D x y z) l) r
  have u := card_le_card sub
  have v := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ] at v
  unfold U at u v
  unfold core
  omega

theorem extension {w : V → V → ℕ} {x y z : V} (miss : unpaid D c w x y z = 1) :
    tri D x y z = 1 ∧
    (outN D x).card + (outN D y).card + (outN D z).card + 3 +
      (core D x y ∩ outN D z).card ≤ Fintype.card V + (2 + 3 * c) * (extra D x y z).card +
        w x y + w y z + w z x := by
  unfold unpaid at miss
  split at miss
  · next h =>
      obtain ⟨a, l, m, n⟩ := h
      refine ⟨a, ?_⟩
      unfold price at l m n
      rw [← extra_rot D y z x, ← extra_rot D x y z] at n
      rw [← extra_rot D x y z] at m
      have h := cover D x y z
      unfold blind at h
      rw [Nat.add_mul, Nat.mul_assoc]
      omega
  contradiction

/-- Count ordered independent triples with at least k extensions. -/
def rich (D : V → V → Prop) [DecidableRel D] (k : ℕ) :=
  volume (fun x y z => if tri D x y z = 1 ∧ k ≤ (extra D x y z).card then 1 else 0)

theorem needed (choose : Choice D c) {k : ℕ} {w : V → V → ℕ}
    (tight : ∀ x y z, tri D x y z = 1 → (extra D x y z).card < k →
      Fintype.card V + (2 + 3 * c) * (extra D x y z).card + w x y + w y z + w z x <
        (outN D x).card + (outN D y).card + (outN D z).card + 3 +
          (core D x y ∩ outN D z).card) :
    triples D ≤ rich D k + 3 * remaining D w := by
  apply (allocation (w := w) choose).trans
  apply Nat.add_le_add_right
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  by_cases h : unpaid D c w x y z = 1
  · obtain ⟨eq, bound⟩ := extension h
    have ok : k ≤ (extra D x y z).card :=
      le_of_not_gt fun l => (tight x y z eq l).not_ge bound
    simp only [h, eq, ok, true_and, ↓reduceIte, le_refl]
  have zero : unpaid D c w x y z = 0 := by unfold unpaid at *; split <;> simp_all
  rw [zero]
  exact Nat.zero_le _

lemma basic (choose : Choice D c) {r k : ℕ} (deg : ∀ i, r ≤ (outN D i).card)
    (tight : ∀ a : ℕ, 3 * r + 3 ≤ Fintype.card V + (2 + 3 * c) * a → k ≤ a) :
    triples D ≤ rich D k + 3 * forks D := by
  have eq : remaining D (fun _ _ => 0) = forks D := by simp [remaining, forks]
  rw [← eq]
  apply needed choose
  intro x y z _ small
  have a := deg x
  have b := deg y
  have d := deg z
  have l := tight (extra D x y z).card
  omega

end
end LeanCH.DirectCapstone.Forks
