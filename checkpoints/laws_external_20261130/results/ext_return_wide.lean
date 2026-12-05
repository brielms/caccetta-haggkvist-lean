import checkpoints.laws_external_20261130.results.ext_return_shield
import checkpoints.laws_external_20261130.results.ext_internal_dip

namespace LeanCH.BR.ExtReturnWide
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture

private theorem local_degree_four {D : CH.Digraph} {V A B N : Finset ℕ} {q r e : ℕ}
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (av : A ⊆ V) (bv : B ⊆ V) (dis : Disjoint A B)
    (small : A.card ≤ 2 * r) (lo : 5 ≤ B.card) (hi : B.card ≤ r + 1)
    (allowance : 1 ≤ e ∨ B.card ≤ q)
    (core : ∀ v ∈ A, outN D V v ⊆ A ∪ B)
    (row : ∀ v ∈ B, outN D V v ⊆ (A ∪ B) ∪ N) : r ≤ N.card+e := by
  classical
  by_contra! short
  obtain ⟨S,sb,sc,one,costAll⟩ := ExtWideSegment.cheap_segment (by omega : 1 ≤ q)
    (free.mono_set bv) (by omega : B.card ≤ 2*q) 5 lo
  let U := A ∪ S
  have split (v : ℕ) (x : ℕ) (ax : x ∈ A ∪ B) (vx : D v x=true) :
      x ∈ outN D U v ∪ outN D (B \ S) v := by
    rcases mem_union.mp ax with a | b
    · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ a,vx⟩)
    by_cases s : x ∈ S
    · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ s,vx⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨b,s⟩,vx⟩)
  have high : ∀ v ∈ A, 4 ≤ (outN D U v).card := by
    intro v va
    have incl : outN D V v ⊆ outN D U v ∪ outN D (B \ S) v :=
      fun x hx => split v x (core v va hx) (mem_outN.mp hx).2
    have total := (card_le_card incl).trans (card_union_le _ _)
    have bound : (outN D (B \ S) v).card ≤ (B \ S).card :=
      card_le_card (fun _ hx => (mem_outN.mp hx).1)
    have cut := card_sdiff_add_card_eq_card sb
    have dv := deg v (av va)
    omega
  have low : ∀ v ∈ S, 1 ≤ (outN D U v).card := by
    intro v vs
    have incl : outN D V v ⊆ (outN D U v ∪ outN D (B \ S) v) ∪ N := by
      intro x hx
      rcases mem_union.mp (row v (sb vs) hx) with old | fresh
      · exact mem_union_left _ (split v x old (mem_outN.mp hx).2)
      · exact mem_union_right _ fresh
    have total := (card_le_card incl).trans (card_union_le _ _)
    have add := card_union_le (outN D U v) (outN D (B \ S) v)
    have loss := one v vs
    have dv := deg v (bv (sb vs))
    have single := Finset.single_le_sum (f := fun x => (outN D (B \ S) x).card)
      (fun _ _ => Nat.zero_le _) vs
    omega
  have pos : ∀ v ∈ U, 1 ≤ (outN D U v).card := by
    intro v vu
    rcases mem_union.mp vu with va | vs
    · exact (by decide : 1 ≤ 4).trans (high v va)
    · exact low v vs
  have sn : S.Nonempty := card_pos.mp (by omega)
  have ch := ExtCapstoneDegree.capstone_degree (d := 4) (q := q) (by decide) (by omega) (by omega)
  have lb := BRsGen.deficiency_bound_of_size (d := 4) (n := q*4+1)
    (fun F H hf hm hn => ch F H hn hm hf) (free.mono_set (union_subset av (sb.trans bv)))
    pos (sn.mono subset_union_right)
  have zero : (∑ v ∈ A, (4-(outN D U v).card))=0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (high v hv))
  have cost : (∑ v ∈ S, (4-(outN D U v).card)) ≤ 5*3 := by
    calc
      _ ≤ ∑ _v ∈ S, 3 := sum_le_sum (fun v hv => by have := low v hv; omega)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),sc]
  change q*4+1 ≤ (A ∪ S).card+(∑ v ∈ A ∪ S, (4-(outN D U v).card)) at lb
  rw [card_union_of_disjoint (dis.mono_right sb),sum_union (dis.mono_right sb),zero,sc] at lb
  omega

/-- A second wide shell after a returned excursion. Earlier shells in the
restarted segment may have any widths if together they have at most 2r vertices. -/
theorem returned_floor_of_loss {D : CH.Digraph} {V : Finset ℕ} {u q r a k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k1 : 1 ≤ k) (budget : a + 2 + k+1 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r)
    (wide : (bfs D V u (a + 2)).card = q + 1) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (segment : (∑ i ∈ Icc 1 (k - 1), (bfs D V u (a + 2 + i)).card) ≤ 2 * r)
    (lo : 5 ≤ (bfs D V u (a + 2 + k)).card) (hi : (bfs D V u (a + 2 + k)).card ≤ r + 1)
    (allowance : 1 ≤ e ∨ (bfs D V u (a + 2 + k)).card ≤ q) :
    r ≤ (bfs D V u (a+2+k+1)).card+e := by
  classical
  let P := fun i => bfs D V u (a+2+i)
  let A := (Icc 1 (k-1)).biUnion P
  have av : A ⊆ V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu _ xi
  have inside {i x} (one : 1 ≤ i) (ik : i < k) (xi : x ∈ P i) : x ∈ A :=
    mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨one,by omega⟩,xi⟩
  have dis : Disjoint A (P k) := by
    apply disjoint_left.mpr
    intro x xa xk
    obtain ⟨i,im,xi⟩ := mem_biUnion.mp xa
    have := (mem_Icc.mp im).2
    exact disjoint_left.mp (bfs_disj (a+2+i) (a+2+k) (by omega)) xi xk
  have heads := ExtReturnShield.suffix_heads free hu deg r10 rq budget early wide narrow
  apply local_degree_four (A := A) (B := P k) free deg r10 rq av (bfs_sub hu _) dis
    ((card_biUnion_le).trans segment) lo hi allowance
  · intro v va x hx
    obtain ⟨i,im,vl⟩ := mem_biUnion.mp va
    obtain ⟨i1,ih⟩ := mem_Icc.mp im
    obtain ⟨j,j1,jh,xj⟩ := heads i i1 (by omega) v vl x hx
    by_cases eq : j=k
    · exact mem_union_right _ (eq ▸ xj)
    · exact mem_union_left _ (inside j1 (by omega) xj)
  · intro v vk x hx
    obtain ⟨j,j1,jh,xj⟩ := heads k k1 le_rfl v vk x hx
    by_cases next : j=k+1
    · subst j; exact mem_union_right _ xj
    by_cases eq : j=k
    · exact mem_union_left _ (mem_union_right _ (eq ▸ xj))
    · exact mem_union_left _ (mem_union_left _ (inside j1 (by omega) xj))

theorem returned_wide_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k1 : 1 ≤ k) (budget : a + 2 + k+1 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r)
    (wide : (bfs D V u (a + 2)).card = q + 1) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (segment : (∑ i ∈ Icc 1 (k - 1), (bfs D V u (a + 2 + i)).card) ≤ 2 * r)
    (lo : 5 ≤ (bfs D V u (a + 2 + k)).card) (hi : (bfs D V u (a + 2 + k)).card ≤ r + 1) :
    r ≤ (bfs D V u (a+2+k+1)).card+1 :=
  returned_floor_of_loss free hu deg r10 rq k1 budget early wide narrow segment lo hi (Or.inl le_rfl)

#print axioms returned_floor_of_loss
#print axioms returned_wide_floor
end LeanCH.BR.ExtReturnWide
