import checkpoints.direct_capstone.DirectCH.RimMerge
import checkpoints.direct_capstone.DirectCH.RimParents

/-! # Averaging the covers supplied by the parents of one vertex -/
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

def tally (M : V → Finset V) (j : V) := (univ.filter fun a => j ∈ M a).card

lemma tally_total (M : V → Finset V) : ∑ j, tally M j = ∑ a, (M a).card := by
  simp only [tally,card_filter]
  rw [sum_comm]
  simp

private lemma claim {M : V → Finset V} (ok : ∀ a, Valid D r (outN D a) (M a))
    (lim : need D r T ≤ T.card) (v : V) :
    (inN D v).card * need D r T ≤
      ∑ j ∈ T, (tally M j + (inN D v \ inN D j).card) := by
  have each (a : V) :
      need D r T ≤ (T ∩ M a).card + (T \ outN D a).card := by
    rcases (T ∩ outN D a).eq_empty_or_nonempty with e | ne
    · have h := card_inter_add_card_sdiff T (outN D a)
      rw [e,card_empty] at h
      omega
    have h := (ok a).2 _ inter_subset_right ne
    have le := card_le_card (closed_mono D (show T ∩ outN D a ⊆ T from inter_subset_left))
    have lower := card_le_card (inter_subset_inter
      (show T ∩ outN D a ⊆ T from inter_subset_left) (Subset.refl (M a)))
    have eq := card_inter_add_card_sdiff T (outN D a)
    unfold need
    omega
  have price := sum_le_sum (s := inN D v) fun a _ => each a
  rw [sum_const,smul_eq_mul,sum_add_distrib] at price
  have lo : ∑ a ∈ inN D v, (T ∩ M a).card ≤ ∑ j ∈ T, tally M j := by
    refine le_trans (sum_le_sum_of_subset (f := fun a => (T ∩ M a).card) (subset_univ _)) ?_
    simp only [tally,show ∀ a, T ∩ M a = T.filter fun j => j ∈ M a by
      intro a; ext; simp,card_filter]
    rw [sum_comm]
  have flip : ∑ a ∈ inN D v, (T \ outN D a).card =
      ∑ j ∈ T, (inN D v \ inN D j).card := by
    simp only [show ∀ a, T \ outN D a = T.filter fun j => ¬D a j by
      intro a; ext; simp [mem_outN],
      show ∀ j, inN D v \ inN D j = (inN D v).filter fun a => ¬D a j by
        intro j; ext; simp [mem_inN],card_filter]
    rw [sum_comm]
  rw [sum_add_distrib]
  exact price.trans (Nat.add_le_add lo flip.le)

def baseFee (D : V → V → Prop) [DecidableRel D] (r d : ℕ) (M : V → Finset V) (j : V) :=
  tally M j + 6 * tax D r d j + 2 * d

def high (D : V → V → Prop) [DecidableRel D] (r d : ℕ) (T : Finset V) :=
  T.filter fun j => tax D r d j ≤ T.card

include C

private lemma all_rows {M : V → Finset V} (ok : ∀ a, Valid D r (outN D a) (M a))
    (bad : Shortfall D r T) :
    r * need D r T ≤ (∑ j ∈ T, tally M j) + 2 * (∑ j ∈ T, tax D r (k * b) j) +
      2 * T.card * T.card := by
  obtain ⟨v,hv,low⟩ := exists_min_image T (tax D r (k * b)) (C.support bad).1
  have floor := (C.rows v).trans (card_le_card (show outN D v ⊆ closed D T from
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨v,hv,h⟩)))
  have lim : need D r T ≤ T.card := by unfold need; omega
  have pay := claim ok lim v
  rw [sum_add_distrib] at pay
  have diff := sum_le_sum (s := T) fun j hj => C.diff bad hv hj
  rw [sum_add_distrib,sum_const,smul_eq_mul] at diff
  have e := sum_le_sum (s := T) (fun j hj => low j hj)
  rw [sum_const,smul_eq_mul] at e
  have le : r ≤ (inN D v).card + tax D r (k * b) v := by unfold tax; omega
  have scale := Nat.mul_le_mul_right (need D r T) le
  rw [Nat.add_mul] at scale
  have cheap := (Nat.mul_le_mul_left (tax D r (k * b) v) lim).trans
    ((Nat.mul_comm ..).le.trans e)
  linarith only [pay,diff,scale,cheap]

/-- A single function covers every small set and every set with
fewer than half of its vertices at the high indegree threshold. -/
theorem Context.average :
    ∃ x : V → ℕ, (∑ j, x j) ≤ 10 * Fintype.card V * (k * b) ∧
      ∀ T, Shortfall D r T →
        (T.card ≤ k * b ∨ 2 * (high D r (k * b) T).card ≤ T.card) →
        r * need D r T ≤ ∑ j ∈ T, x j := by
  choose M ok cap using C.parent
  refine ⟨baseFee D r (k * b) M,?_,?_⟩
  · have le := sum_le_sum (s := univ) fun i _ => cap i
    rw [sum_const,smul_eq_mul,card_univ] at le
    simp only [baseFee,sum_add_distrib,tally_total,← mul_sum,sum_const,
      smul_eq_mul,card_univ]
    linarith only [le,C.levy]
  intro T bad split
  have joint := all_rows C ok bad
  simp only [baseFee,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  rcases split with small | few
  · linarith only [joint,Nat.mul_le_mul_left T.card small,
      Nat.zero_le (∑ j ∈ T, tax D r (k * b) j)]
  have sub : high D r (k * b) T ⊆ T := filter_subset _ _
  have num := card_sdiff_add_card_eq_card sub
  have lt : T.card ≤ 2 * (T \ high D r (k * b) T).card := by omega
  have total : (T \ high D r (k * b) T).card * T.card ≤ ∑ j ∈ T, tax D r (k * b) j := by
    have m := sum_le_sum (s := T \ high D r (k * b) T) (fun j hj =>
      (show T.card ≤ tax D r (k * b) j from le_of_not_ge fun h =>
        (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)))
    rw [sum_const,smul_eq_mul] at m
    exact m.trans (sum_le_sum_of_subset sdiff_subset)
  linarith only [joint,total,Nat.mul_le_mul_right T.card lt,Nat.zero_le (T.card * (k * b))]

end
end LeanCH.DirectCapstone.Wheel.Graded
