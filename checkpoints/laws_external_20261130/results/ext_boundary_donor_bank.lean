import checkpoints.laws_external_20261130.results.ext_reverse_donor_bank

namespace LeanCH.BR.ExtBoundaryBank
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6

/-- A small acyclic shell has a source-closed slice of any size up to its
donor count. The slice lies in the reverse closure of the donors. -/
theorem source_bank {D : CH.Digraph} {V W N G : Finset ℕ} {q p : ℕ}
    (free : QFree D V q) (q2 : 2 ≤ q) (wv : W ⊆ V) (nv : N ⊆ V) (small : W.card ≤ q)
    (gw : G ⊆ W) (pg : p ≤ G.card) (fan : ∀ x ∈ G, ∀ z ∈ N, D x z = true)
    (time : W.card + 3 ≤ q + G.card) :
    ∃ H ⊆ W, H.card=p ∧ (∀ v ∈ W, v ∉ H → ∀ x ∈ H, D v x ≠ true) ∧
      ∀ x ∈ H, ∀ z ∈ N, ∃ l ≤ q-1, Walk D V x z l := by
  classical
  obtain ⟨B,bw,gb,reach,loss⟩ := ExtReverseDonor.reverse_bank (G := G) (N := N)
    (t := 1) (R := q-2) (s := 0) wv gw
    (fun x xg z zn => ⟨1,le_rfl,.step (nv zn) (fan x xg z zn) (.refl _)⟩)
    (by simp only [Nat.zero_add,Nat.mul_one]; omega)
  have bq := (card_le_card bw).trans small
  have pb := pg.trans (card_le_card gb)
  obtain ⟨S,sb,sc,_,spill⟩ := ExtWideSegment.cheap_segment (by omega : 1 ≤ q)
    (free.mono_set (bw.trans wv)) (by omega) (B.card-p) (Nat.sub_le _ _)
  let H := B\S
  have hb : H ⊆ B := sdiff_subset
  refine ⟨H,hb.trans bw,by change (B \ S).card=p; rw [card_sdiff_of_subset sb,sc]; omega,?_,?_⟩
  · intro v vw vh x xh edge
    have caught : x ∈ outN D H v := mem_outN.mpr ⟨xh,edge⟩
    by_cases vb : v ∈ B
    · have vs : v ∈ S := by
        by_contra no
        exact vh (mem_sdiff.mpr ⟨vb,no⟩)
      have row := single_le_sum (f := fun y => (outN D (B\S) y).card) (fun _ _ => Nat.zero_le _) vs
      have one := card_pos.mpr (show (outN D (B\S) v).Nonempty from ⟨x,caught⟩)
      omega
    · have zero := loss v vw vb
      have one := card_pos.mpr (show (outN D B v).Nonempty from ⟨x,mem_outN.mpr ⟨hb xh,edge⟩⟩)
      omega
  intro x xh z zn
  obtain ⟨l,lt,path⟩ := reach x (hb xh) z zn
  exact ⟨l,by omega,path⟩

/-- A full-donor slice in the last prefix shell can be deleted. Earlier
rows lose at most p heads, retained rows in that shell lose none, and a
return from the next shell would close a walk within q steps. -/
theorem donor_floor {D : CH.Digraph} {V G : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (k1 : 1 ≤ k) (kq : k + 2 ≤ q) (small : (bfs D V u k).card ≤ q)
    (gw : G ⊆ bfs D V u k) (pg : p ≤ G.card)
    (fan : ∀ x ∈ G, ∀ z ∈ bfs D V u (k + 1), D x z = true)
    (time : (bfs D V u k).card + 3 ≤ q + G.card) (pd : p + d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  obtain ⟨H,hw,hc,src,access⟩ := source_bank free (by omega) (bfs_sub hu _) (bfs_sub hu _)
    small gw pg fan time
  apply ExtOneRiseGap.retained_boundary_floor (H := H) free hu degree kq _ d1 h1
    (fun _ xh => mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨k1,le_rfl⟩,hw xh⟩) hc _ ns hs fit ch bill
  · intro j j1 jk v vm vh
    have := card_le_card (show outN D H v ⊆ H from fun _ xm => (mem_outN.mp xm).1)
    omega
  · intro j low hi v vm vh x xh edge
    rcases (show j=k ∨ j=k+1 by omega) with rfl | rfl
    · exact src v vm vh x xh edge
    obtain ⟨l,le,w⟩ := access x xh v vm
    exact free x _ (by omega) (by omega) (w.snoc (bfs_sub hu _ (hw xh)) edge)

#print axioms source_bank
#print axioms donor_floor
end LeanCH.BR.ExtBoundaryBank
