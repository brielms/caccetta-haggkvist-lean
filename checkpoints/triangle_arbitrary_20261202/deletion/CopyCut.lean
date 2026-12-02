import checkpoints.triangle_arbitrary_20261202.deletion.CopiedHeads

import checkpoints.shen_extension.SupplierFat54

namespace LeanCH.BR.TriangleDeletion
open Finset BRq2 BRq3 BR45

/-- Count arcs with tail in the first set and head in the second. -/
private def cut (D : CH.Digraph) (P Q : Finset ℕ) :=
  ∑ x ∈ P, (outN D Q x).card

private theorem cut_columns (D : CH.Digraph) (P Q : Finset ℕ) :
    cut D P Q = ∑ y ∈ Q, (inN D P y).card := by
  simp only [cut, outN, inN, card_filter]
  exact sum_comm

/-- If every surviving row loses at most k more heads than it gains, the
indegrees of the removed and copied vertices obey this cut inequality.
It uses no regularity, cycle cutoff, or prescribed order. -/
theorem copy_cut {D : CH.Digraph} {W S T : Finset ℕ} {k : ℕ} (sub : S ⊆ W)
    (bound : ∀ x ∈ W \ S, (outN D S x).card ≤ k + (outN D T x).card) :
    (∑ y ∈ S, (inN D W y).card) + (∑ x ∈ S, (outN D T x).card) ≤
      (W.card - S.card)*k + (∑ y ∈ T, (inN D W y).card) + ∑ x ∈ S, (outN D S x).card := by
  have split (Q : Finset ℕ) : cut D (W \ S) Q + cut D S Q = cut D W Q :=
    sum_sdiff sub
  have rows := sum_le_sum bound
  rw [sum_add_distrib] at rows
  simp only [sum_const, nsmul_eq_mul, card_sdiff_of_subset sub] at rows
  change cut D (W \ S) S ≤ (W.card-S.card)*k + cut D (W \ S) T at rows
  rw [← cut_columns, ← cut_columns]
  change cut D W S + cut D S T ≤ _ + cut D W T + cut D S S
  have hs := split S
  have ht := split T
  omega

/-- At order q*r, reducing to q*(r-1) by removing S and copying T
costs at least one internal arc per removed vertex, plus the arcs from S
to T, if removed indegrees are at least r and copied indegrees at most r. -/
theorem internal_cost {D : CH.Digraph} {W S T : Finset ℕ} {q r : ℕ}
    (order : W.card = q*r) (size : S.card = q+T.card) (sub : S ⊆ W)
    (high : ∀ y ∈ S, r ≤ (inN D W y).card)
    (low : ∀ y ∈ T, (inN D W y).card ≤ r)
    (bound : ∀ x ∈ W \ S, (outN D S x).card ≤ 1 + (outN D T x).card) :
    S.card + (∑ x ∈ S, (outN D T x).card) ≤ ∑ x ∈ S, (outN D S x).card := by
  have a := sum_le_sum high
  have b := sum_le_sum low
  simp only [sum_const, nsmul_eq_mul] at a b
  change S.card*r ≤ ∑ y ∈ S, (inN D W y).card at a
  change (∑ y ∈ T, (inN D W y).card) ≤ T.card*r at b
  have total := copy_cut sub bound
  rw [mul_one] at total
  have limited := card_le_card sub
  have delta : S.card*r = W.card+T.card*r := by rw [size, order, add_mul]
  omega

/-- A mixed triple in an anticomplete rectangle can be removed with at most
one lost head per surviving row only if its total indegree is at most n−2. -/
theorem mixed_triple_loss {D : CH.Digraph} {W : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (diag : ∀ x ∈ ({a,b,c} : Finset ℕ), D x x = false)
    (pairs : D a b = false ∨ D b a = false)
    (ac₁ : D a c = false) (ac₂ : D c a = false)
    (bc₁ : D b c = false) (bc₂ : D c b = false)
    (high : W.card ≤ (∑ y ∈ ({a,b,c} : Finset ℕ), (inN D W y).card) + 1) :
    ∃ x ∈ W \ {a,b,c}, 2 ≤ (outN D {a,b,c} x).card := by
  classical
  let S : Finset ℕ := {a,b,c}
  have sub : S ⊆ W := by
    intro u hu
    simp only [S, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have size : S.card = 3 := by simp [S, ab, ac, bc]
  by_contra! none
  have cap : ∀ x ∈ W \ S, (outN D S x).card ≤ 1+(outN D ∅ x).card := by
    intro x hx
    have h : (outN D S x).card < 2 := none x hx
    omega
  have cost := copy_cut sub cap
  simp only [sum_empty, mul_one] at cost
  change W.card ≤ (∑ y ∈ S, (inN D W y).card) + 1 at high
  have aa := diag a (by simp)
  have bb := diag b (by simp)
  have cc := diag c (by simp)
  have few : (∑ x ∈ S, (outN D S x).card) ≤ 1 := by
    rcases pairs with h|h
    · cases ba : D b a <;> simp [S, outN, card_filter, -sum_boole, ab, ac, bc, aa, bb, cc, ac₁, ac₂, bc₁, bc₂, h, ba]
    · cases ba : D a b <;> simp [S, outN, card_filter, -sum_boole, ab, ac, bc, aa, bb, cc, ac₁, ac₂, bc₁, bc₂, h, ba]
  have room := card_le_card sub
  omega

/-- Replace the row of a sink b inside S with the row of one of its external
heads z. Each head of z in S occupies a place that cannot be a parent of b. -/
private theorem sink_row_capacity {D : CH.Digraph} {W S : Finset ℕ} {b z : ℕ}
    (safe : QFree D W 3) (sub : S ⊆ W) (hb : b ∈ S) (hz : z ∈ W)
    (bz : D b z = true) (sink : ∀ u ∈ S, ¬D b u = true) :
    cut D S S + (outN D S z).card ≤ cut D (S.erase b) (S.erase b) + (S.erase b).card := by
  let R := S.erase b
  have noheads : outN D R b = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    exact sink u (mem_erase.mp (mem_outN.mp hu).1).2 (mem_outN.mp hu).2
  have sc : cut D S S = (inN D S b).card + cut D S R := by
    rw [cut_columns,cut_columns]
    exact (add_sum_erase S _ hb).symm
  have inner : cut D S R = cut D R R := by
    have h := add_sum_erase S (fun x => (outN D R x).card) hb
    rw [noheads, card_empty, Nat.zero_add] at h
    exact h.symm
  have noBack : ¬D z b = true := fun zb =>
    safe b 2 (by decide) (by decide) (.step hz bz (.step (sub hb) zb (.refl b)))
  have dis : Disjoint (inN D S b) (outN D S z) := by
    apply disjoint_left.mpr
    intro u par hit
    exact safe b 3 (by decide) le_rfl (.step hz bz (.step (sub (mem_outN.mp hit).1)
      (mem_outN.mp hit).2 (.step (sub hb) (mem_inN.mp par).2 (.refl b))))
  have incl : inN D S b ∪ outN D S z ⊆ R := by
    intro u hu
    rcases mem_union.mp hu with par|hit
    · exact mem_erase.mpr ⟨fun e => by subst u; exact sink b hb (mem_inN.mp par).2,(mem_inN.mp par).1⟩
    · exact mem_erase.mpr ⟨fun e => by subst u; exact noBack (mem_outN.mp hit).2,(mem_outN.mp hit).1⟩
  have bound := card_le_card incl
  rw [card_union_of_disjoint dis] at bound
  rw [sc, inner]
  change _ ≤ cut D R R + R.card
  omega

/-- Every three-set that can be removed at a cost of at most one head per
surviving row has total indegree strictly below the order. The degree may
vary by vertex and the only lower bound on it is one. -/
theorem removable_triple_income {D : CH.Digraph} {W S : Finset ℕ} (safe : QFree D W 3)
    (sub : S ⊆ W) (three : S.card = 3)
    (live : ∀ u ∈ S, (outN D W u).Nonempty)
    (cap : ∀ x ∈ W \ S, (outN D S x).card ≤ 1) :
    (∑ y ∈ S, (inN D W y).card) < W.card := by
  obtain ⟨b,hb,sink⟩ := exists_sink (safe.mono_set sub) (card_pos.mp (by omega)) three.le
  obtain ⟨z,hz⟩ := live b hb
  have zw := (mem_outN.mp hz).1
  have bz := (mem_outN.mp hz).2
  have zo : z ∈ W \ S := mem_sdiff.mpr ⟨zw,fun hs => sink z hs bz⟩
  have inner := sink_row_capacity safe sub hb zw bz sink
  have two := card_erase_of_mem hb
  rw [three] at two
  have arcs := SupplierFat54.arc_count (safe.mono_set (erase_subset b S |>.trans sub)) (by decide)
  rw [two] at arcs
  change 2*cut D (S.erase b) (S.erase b)+2 ≤ 2*2 at arcs
  have outer := sum_le_sum (s := (W\S).erase z) (fun x hx => cap x (mem_erase.mp hx).2)
  simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem zo] at outer
  change cut D ((W\S).erase z) S ≤ (W\S).card-1 at outer
  have zs : (outN D S z).card + cut D ((W\S).erase z) S = cut D (W\S) S :=
    add_sum_erase _ (fun x => (outN D S x).card) zo
  have split : cut D (W\S) S + cut D S S = cut D W S := sum_sdiff sub
  have ord := card_sdiff_add_card_eq_card sub
  have room := card_pos.mpr (show (W\S).Nonempty from ⟨z,zo⟩)
  rw [←cut_columns]
  omega

theorem low_indegree_in_removable_triple {D : CH.Digraph} {W S : Finset ℕ} {r : ℕ}
    (safe : QFree D W 3) (order : W.card ≤ 3*r) (sub : S ⊆ W) (three : S.card = 3)
    (live : ∀ u ∈ S, (outN D W u).Nonempty)
    (cap : ∀ x ∈ W \ S, (outN D S x).card ≤ 1) :
    ∃ y ∈ S, (inN D W y).card < r := by
  have income := removable_triple_income safe sub three live cap
  by_contra! high
  have total := sum_le_sum high
  simp only [sum_const, smul_eq_mul, three] at total
  change 3*r ≤ ∑ y ∈ S, (inN D W y).card at total
  omega

end LeanCH.BR.TriangleDeletion

/-- info: 'LeanCH.BR.TriangleDeletion.internal_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.internal_cost
/-- info: 'LeanCH.BR.TriangleDeletion.mixed_triple_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.mixed_triple_loss

/-- info: 'LeanCH.BR.TriangleDeletion.removable_triple_income' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.removable_triple_income
