import checkpoints.direct_capstone.DirectCH.WheelRegion

/-! # Charging a dense deficient set to several disjoint rims -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Wheel.Graded
open Finset
open scoped Classical
noncomputable section

open PathPrune

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r k b d s p : ℕ} {S H : Finset V}

def Inside (D : V → V → Prop) [DecidableRel D] (S : Finset V) (F : Finset (Finset V)) : Prop :=
  (∀ U ∈ F, HasRim D U ∧ U ⊆ S) ∧ (F : Set (Finset V)).PairwiseDisjoint id

omit [DecidableEq V] in
theorem Inside.lt {F : Finset (Finset V)} (inF : Inside D S F) (no : ¬ Packed D k) :
    F.card < k := lt_of_not_ge fun z => no ⟨F,z,fun U h => (inF.1 U h).1,inF.2⟩

omit [DecidableEq V] in
lemma rim_member {T : Finset V} (h : HasRim D T) : T.Nonempty := by
  obtain ⟨_,_,_,_,x,_⟩ := h
  exact ⟨x.val,x.property⟩

/-- Restrict just the heads of arcs. The center still sees all of S,
and every rim on this graph lies inside S. -/
private lemma local_sparse (no : ¬ Packed D k) (colors : Fintype.card V * k < 2 ^ b)
    {i : V} (sub : S ⊆ outN D i) (rim : HasRim D S) :
    ∃ F, Inside D S F ∧ ∃ j ∈ S, (outN D j ∩ S).card ≤ 2 * b * F.card := by
  have ne : (univ.filter (Inside D S)).Nonempty :=
    ⟨{S},mem_filter.mpr ⟨mem_univ _,by simp [Inside,rim]⟩⟩
  obtain ⟨F,mem,best⟩ := exists_max_image _ Finset.card ne
  have win := (mem_filter.mp mem).2
  have pos : 1 ≤ F.card := by
    simpa using best {S} (mem_filter.mpr ⟨mem_univ _,by simp [Inside,rim]⟩)
  let E (x y : V) := D x y ∧ y ∈ S
  let _ : DecidableRel E := fun x y => inferInstanceAs (Decidable (D x y ∧ y ∈ S))
  have row (x) : outN E x = outN D x ∩ S := by ext y; simp [mem_outN,E]
  have deny : ¬ Packed E (F.card + 1) := by
    rintro ⟨A,large,R,dis⟩
    have ok : Inside D S A := by
      refine ⟨?_,dis⟩
      intro T ht
      obtain ⟨j,sj,l,pl,z,walk⟩ := R T ht
      rw [row] at sj
      refine ⟨⟨j,sj.trans inter_subset_left,l,pl,z,?_⟩,sj.trans inter_subset_right⟩
      exact hasWalk_mono (fun (x y : T) (e : E x.val y.val) => e.1) walk
    exact (best A (mem_filter.mpr ⟨mem_univ _,ok⟩)).not_gt large
  have test := color_test (Nat.succ_pos F.card)
    ((Nat.mul_le_mul_left (Fintype.card V) (show F.card + 1 ≤ k from win.lt no)).trans_lt colors)
  have st : S ⊆ outN E i := by rw [row]; exact subset_inter sub (Subset.refl _)
  obtain ⟨j,hj,small⟩ := sparse (Nat.succ_pos _) test deny i S st (rim_member rim)
  rw [row,inter_assoc,inter_self] at small
  refine ⟨F,win,j,hj,small.trans ?_⟩
  rw [mul_right_comm (2 : ℕ) b]
  exact Nat.mul_le_mul_right b (by omega)

/-- Size units in a deficient set are paid by a local packing, at a
rate depending on the actual shortage of the row. -/
theorem convert (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (no : ¬ Packed D k) (colors : Fintype.card V * k < 2 ^ b)
    {i : V} (sub : S ⊆ outN D i)
    (bad : (outN D i).card + (reached D i S).card < r + S.card) :
    ∃ F, Inside D S F ∧
      r + S.card ≤ (outN D i).card + (reached D i S).card + 2 * b * F.card := by
  have use : Shortfall D r S := ⟨i,sub,bad⟩
  obtain ⟨F,ok,j,hj,small⟩ := local_sparse no colors sub (use.rim hf deg)
  have m := leave_mass hf (fun _ => zero_le_one) sub hj
  simp only [sum_const, nsmul_eq_mul, mul_one] at m
  have e : (outN D j).card + S.card ≤ (outN D j ∩ S).card + (outN D i).card +
      (reached D i S).card := by exact_mod_cast m
  refine ⟨F,ok,?_⟩
  have := deg j
  omega

private lemma join {F A : Finset (Finset V)} (one : Inside D H F) (two : Inside D S A)
    (dis : Disjoint S H) :
    Inside D (H ∪ S) (F ∪ A) ∧ (F ∪ A).card = F.card + A.card := by
  have both (U) (a : U ∈ F) (W) (b : W ∈ A) : Disjoint U W :=
    dis.symm.mono (one.1 U a).2 (two.1 W b).2
  refine ⟨⟨?_,?_⟩,card_union_of_disjoint (disjoint_left.mpr ?_)⟩
  · intro U h
    rcases mem_union.mp h with a | b
    · exact ⟨(one.1 U a).1,(one.1 U a).2.trans subset_union_left⟩
    · exact ⟨(two.1 U b).1,(two.1 U b).2.trans subset_union_right⟩
  · intro U h W g diff
    rcases mem_union.mp h with a | a <;> rcases mem_union.mp g with b | b
    · exact one.2 a b diff
    · exact both U a W b
    · exact (both W b U a).symm
    exact two.2 a b diff
  intro U a b
  obtain ⟨x,hx⟩ := rim_member (one.1 U a).1
  exact disjoint_left.mp (both U a U b) hx hx

/-- Away from a set of size at most 2 p b k every remaining row
shortage is at most a 1/p fraction of the size of the cut. -/
theorem dense_cover (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (no : ¬ Packed D k) (colors : Fintype.card V * k < 2 ^ b) (p : ℕ) :
    ∃ H : Finset V, H.card ≤ p * (2 * b) * k ∧
      ∀ i, ∀ T ⊆ outN D i, Disjoint T H →
        p * (r + T.card) ≤ p * ((outN D i).card + (reached D i T).card) + T.card := by
  let P (U : Finset V) := ∃ F, Inside D U F ∧ U.card ≤ p * (2 * b) * F.card
  have start : (univ.filter P).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,∅,by simp [Inside]⟩⟩
  obtain ⟨U,hU,best⟩ := exists_max_image _ Finset.card start
  obtain ⟨F,inF,cost⟩ := (mem_filter.mp hU).2
  refine ⟨U,cost.trans (Nat.mul_le_mul_left _ (inF.lt no).le),?_⟩
  intro i T sub dis
  by_contra! h
  have bad : (outN D i).card + (reached D i T).card < r + T.card := by
    by_contra! le
    have := Nat.mul_le_mul_left p le
    omega
  obtain ⟨A,inA,cut⟩ := convert hf deg no colors sub bad
  have le := Nat.mul_le_mul_left p cut
  rw [Nat.mul_add p ((outN D i).card + _),← Nat.mul_assoc] at le
  have pay : T.card ≤ p * (2*b) * A.card := by omega
  obtain ⟨inFA,eq⟩ := join inF inA dis
  have lower : (U ∪ T).card ≤ p * (2 * b) * (F ∪ A).card := by
    rw [card_union_of_disjoint dis.symm,eq,Nat.mul_add]
    exact Nat.add_le_add cost pay
  have top := best _ (mem_filter.mpr ⟨mem_univ _,F ∪ A,inFA,lower⟩)
  rw [card_union_of_disjoint dis.symm] at top
  have := deg i
  omega

end
end LeanCH.DirectCapstone.Wheel.Graded
