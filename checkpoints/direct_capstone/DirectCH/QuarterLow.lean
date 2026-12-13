import checkpoints.direct_capstone.DirectCH.QuarterPay
import checkpoints.direct_capstone.DirectCH.CH3SmallR

/-! # Low internal degrees when the missing pairs form a matching -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

open RankOrder
variable {S : Finset V} {x y : V}

def gapsOne (D : V → V → Prop) [DecidableRel D] (S : Finset V) :=
  ∀ x ∈ S, (S ∩ holes D x).card ≤ 1

lemma gapsOne.subset {T : Finset V} (one : gapsOne D S) (sub : T ⊆ S) : gapsOne D T :=
  fun x hx => (card_le_card (inter_subset_inter_right sub)).trans (one x (sub hx))

lemma low (hf : IsQFree D 3) (one : gapsOne D S) (ne : S.Nonempty) :
    ∃ x ∈ S, (outN D x ∩ S).card ≤ 1 := by
  obtain ⟨x, hx, le⟩ := weighted_choice hf (fun _ => zero_le_one) ne
  simp only [exitsIn, gapsIn, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le] at le
  exact ⟨x, hx, by rw [inter_comm]; exact le.trans (one x hx)⟩

/-- The unique internal successor of a vertex of internal degree one
can only send to a vertex missing from its predecessor's neighborhood. -/
lemma follow (hf : IsQFree D 3) (one : gapsOne D S) (hx : x ∈ S)
    (small : (outN D x ∩ S).card ≤ 1) (hy : y ∈ S) (e : D x y) :
    (outN D y ∩ S).card ≤ 1 := by
  apply le_trans _ (one x hx)
  apply card_le_card
  intro z hz
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have yz := mem_outN.mp a
  refine mem_inter.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_, ?_, isQFree_no_tri le_rfl hf e yz⟩⟩
  · rintro rfl
    exact isQFree_asym (by decide) hf e yz
  intro xz
  have same : y = z := card_le_one.mp small y
    (mem_inter.mpr ⟨mem_outN.mpr e, hy⟩) z (mem_inter.mpr ⟨mem_outN.mpr xz, b⟩)
  subst z
  exact isQFree_irrefl (by decide) hf y yz

lemma four_low (hf : IsQFree D 3) (one : gapsOne D S) (ne : S.Nonempty)
    (live : ∀ x ∈ S, 0 < (outN D x ∩ S).card) :
    4 ≤ (S.filter fun x => (outN D x ∩ S).card ≤ 1).card := by
  let T := S.filter fun x => (outN D x ∩ S).card ≤ 1
  obtain ⟨a, ha, la⟩ := low hf one ne
  have pos : T.Nonempty := ⟨a, mem_filter.mpr ⟨ha, la⟩⟩
  change 4 ≤ T.card
  by_contra! lt
  obtain ⟨i, hi, z⟩ := CH3SmallR.exists_sink_of_card_le_three D hf pos (by omega)
  obtain ⟨si, li⟩ := mem_filter.mp hi
  obtain ⟨j, hj⟩ := card_pos.mp (live i si)
  obtain ⟨ij, sj⟩ := mem_inter.mp hj
  have jt : j ∈ T := mem_filter.mpr ⟨sj, follow hf one si li sj (mem_outN.mp ij)⟩
  have : 0 < (outN D i ∩ T).card := card_pos.mpr ⟨j, mem_inter.mpr ⟨ij, jt⟩⟩
  omega

/-- After setting one vertex aside, there is a second vertex of degree
at most one, or two distinct vertices of degree at most two. -/
lemma two_more (hf : IsQFree D 3) (one : gapsOne D S) (size : 2 ≤ S.card)
    (hx : x ∈ S) :
    (∃ y ∈ S.erase x, (outN D y ∩ S).card ≤ 1) ∨
    ∃ y ∈ S.erase x, ∃ z ∈ S.erase x, y ≠ z ∧
      (outN D y ∩ S).card ≤ 2 ∧ (outN D z ∩ S).card ≤ 2 := by
  let T := S.erase x
  have ne : T.Nonempty := card_pos.mp (by unfold T; rw [card_erase_of_mem hx]; omega)
  have thin := one.subset (erase_subset x S)
  obtain ⟨y, hy, ly⟩ := low hf thin ne
  have step (i : V) : (outN D i ∩ S).card ≤ (outN D i ∩ T).card + 1 := by
    apply le_trans _ (card_insert_le x (outN D i ∩ T))
    refine card_le_card fun j hj => ?_
    by_cases eq : j = x
    · exact mem_insert.mpr (.inl eq)
    obtain ⟨a,b⟩ := mem_inter.mp hj
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨a, mem_erase.mpr ⟨eq,b⟩⟩))
  have l := step y
  rcases (outN D y ∩ T).eq_empty_or_nonempty with e | ⟨z, hz⟩
  · rw [e, card_empty] at l
    exact Or.inl ⟨y, hy, l⟩
  obtain ⟨a,b⟩ := mem_inter.mp hz
  have yz := mem_outN.mp a
  have lt := follow hf thin hy ly b yz
  have m := step z
  unfold T at l m
  exact Or.inr ⟨y, hy, z, b, fun eq => isQFree_irrefl (by decide) hf z (eq ▸ yz),
    by omega, by omega⟩

end
end LeanCH.DirectCapstone.Forks
