import checkpoints.direct_capstone.DirectCH.ContactBalance

/-! # Tight sets force modules

Every common parent of T sends to T and can receive from outside
the common parent set only through the second neighborhood of T.
If the latter weighs at most T, balance forces all these incidence
bounds to hold with equality.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

variable {T R X : Finset V}

def allParents (D : V → V → Prop) [DecidableRel D] (T : Finset V) : Finset V :=
  univ.filter fun x => ∀ j ∈ T, D x j

lemma allParents_iff {x : V} : x ∈ allParents D T ↔ ∀ j ∈ T, D x j := by
  simp [allParents]

omit [Fintype V] in
private lemma positive_eq (pos : ∀ i, 0 < w i) (sub : X ⊆ R)
    (le : (∑ i ∈ R, w i) ≤ ∑ i ∈ X, w i) : X = R := by
  refine Subset.antisymm sub fun i hi => ?_
  by_contra no
  have h := sum_le_sum_of_subset_of_nonneg (insert_subset hi sub)
    (f := w) (fun k _ _ => (pos k).le)
  rw [sum_insert no] at h
  linarith only [le, h, pos i]

private lemma flux (bal : ∀ x, outgoing D w x = incoming D w x) (X : Finset V) :
    (∑ i ∈ X, w i * ∑ j ∈ outN D i \ X, w j) =
      ∑ i ∈ X, w i * ∑ j ∈ inN D i \ X, w j := by
  have part (A : Finset V) : (∑ j ∈ A \ X, w j) =
      (∑ j ∈ A, w j) - ∑ j ∈ X ∩ A, w j := by
    rw [eq_sub_iff_add_eq, ← sum_sdiff (s₁ := X ∩ A) (s₂ := A) inter_subset_right]
    rw [show A \ (X ∩ A) = A \ X by ext; simp]
  have cross : (∑ i ∈ X, w i * ∑ j ∈ X ∩ outN D i, w j) =
      ∑ i ∈ X, w i * ∑ j ∈ X ∩ inN D i, w j := by
    simp only [← filter_mem_eq_inter, sum_filter, mem_outN, mem_inN, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [mul_ite, mul_comm]
  simp only [part, mul_sub, sum_sub_distrib, cross]
  exact congrArg (fun u => u - (∑ i ∈ X, w i * ∑ j ∈ X ∩ inN D i, w j))
    (sum_congr rfl fun i _ => congrArg (w i * ·) (bal i))

theorem full_crossings (pos : ∀ i, 0 < w i)
    (bal : ∀ x, outgoing D w x = incoming D w x)
    (out : ∀ x ∈ X, T ⊆ outN D x \ X) (inc : ∀ x ∈ X, inN D x \ X ⊆ R)
    (le : (∑ i ∈ R, w i) ≤ ∑ i ∈ T, w i) (x : V) (hx : x ∈ X) :
    outN D x \ X = T ∧ inN D x \ X = R := by
  have low (i) (hi : i ∈ X) := sum_le_sum_of_subset_of_nonneg (out i hi)
    (f := w) (fun j _ _ => (pos j).le)
  have high (i) (hi : i ∈ X) := sum_le_sum_of_subset_of_nonneg (inc i hi)
    (f := w) (fun j _ _ => (pos j).le)
  have h : (∑ i ∈ X, w i * ((∑ j ∈ outN D i \ X, w j) -
      (∑ j ∈ inN D i \ X, w j))) = 0 := by
    simp only [mul_sub, sum_sub_distrib, flux bal, sub_self]
  have z := (sum_eq_zero_iff_of_nonneg (s := X) fun i hi =>
    mul_nonneg (pos i).le (sub_nonneg.mpr ((high i hi).trans (le.trans (low i hi))))).mp h x hx
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pos x).ne')
  exact ⟨(positive_eq pos (out x hx) (e.trans_le ((high x hx).trans le))).symm,
    positive_eq pos (inc x hx) (le.trans ((low x hx).trans_eq e))⟩

namespace Primitive
variable (P : Primitive D p w)
include P

/-- The second neighborhood covers every exterior parent of the
common parent set. -/
lemma external_parent (T : Finset V) (x) (hx : x ∈ allParents D T) :
    inN D x \ allParents D T ⊆ exits D (T ∪ exits D T) := by
  intro j hj
  obtain ⟨a, b⟩ := mem_sdiff.mp hj
  have jx := mem_inN.mp a
  have avoid : j ∉ T ∪ exits D T := by
    intro h
    rcases mem_union.mp h with t | e
    · exact asym P.left.free jx (allParents_iff.mp hx j t)
    obtain ⟨_, y, hy, yj⟩ := mem_exits.mp e
    exact isQFree_no_tri le_rfl P.left.free jx (allParents_iff.mp hx y hy) yj
  rw [allParents_iff] at b
  push Not at b
  obtain ⟨t, ht, jt⟩ := b
  have off : j ∉ T := fun h => avoid (mem_union_left _ h)
  have tj : ¬D t j := fun e => avoid (mem_union_right _ (mem_exits.mpr ⟨off, t, ht, e⟩))
  obtain ⟨u, tu, uj⟩ := P.left.paths t j (fun eq => off (eq ▸ ht)) tj jt
  have inside : u ∈ T ∪ exits D T := by
    by_cases hu : u ∈ T
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_exits.mpr ⟨hu, t, ht, tu⟩)
  exact mem_exits.mpr ⟨avoid, u, inside, uj⟩

theorem parents_small (ne : T.Nonempty)
    (le : (∑ i ∈ exits D (T ∪ exits D T), w i) ≤ ∑ i ∈ T, w i) :
    (allParents D T).card ≤ 1 := by
  let X := allParents D T
  have out (x) (hx : x ∈ X) : T ⊆ outN D x \ X :=
    fun t ht => mem_sdiff.mpr ⟨mem_outN.mpr (allParents_iff.mp hx t ht),
      fun h => no_self P.left.free t (allParents_iff.mp h t ht)⟩
  have eq := full_crossings P.right.pos P.balanced out (P.external_parent T) le
  by_contra! many
  obtain ⟨a, ha⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) many)
  obtain ⟨t, ht⟩ := ne
  have small : X.card < Fintype.card V := by
    rw [← card_univ]
    exact card_lt_card ⟨subset_univ _, fun h =>
      no_self P.left.free t (allParents_iff.mp (h (mem_univ t)) t ht)⟩
  refine P.left.prime X many small a ha ?_ ?_
  · intro i hi j hj
    have same := (eq i hi).1.trans (eq a ha).1.symm
    simpa only [mem_sdiff, mem_outN, hj, not_false_eq_true, and_true] using
      (show j ∈ outN D i \ X ↔ j ∈ outN D a \ X by rw [same])
  intro i hi j hj
  have same := (eq j hj).2.trans (eq a ha).2.symm
  simpa only [mem_sdiff, mem_inN, hi, not_false_eq_true, and_true] using
    (show i ∈ inN D j \ X ↔ i ∈ inN D a \ X by rw [same])

end Primitive
end
end LeanCH.DirectCapstone.Contact
