import LeanCH.BR.BRDeficiencyCompletion
import checkpoints.laws_external_20261130.results.ext_row_induction

namespace LeanCH.BR.TriangleDeletion
open Finset BRq2 BRq3 BRsGen ExtRowInduction

/-- A lower-degree theorem charges the loss from deleting a set to the
surviving rows. It suffices to have minimum degree in the original graph.
The deleted set is small enough for every surviving row to retain an edge. -/
theorem deletion_cost {D : CH.Digraph} {W S : Finset ℕ} {q r m : ℕ}
    (free : QFree D W q) (nonempty : W.Nonempty)
    (floor : ∀ u ∈ W, r ≤ (outN D W u).card)
    (sub : S ⊆ W) (small : S.card < r) (lower : m ≤ r) (proved : CHdegAt q m) :
    q*m + 1 ≤ W.card-S.card +
      ∑ u ∈ W \ S, ((outN D S u).card - (r-m)) := by
  classical
  have split (u : ℕ) : (outN D (W \ S) u).card + (outN D S u).card = (outN D W u).card := by
    have left : outN D (W \ S) u = (outN D W u) \ S := by
      ext x
      simp only [mem_outN,mem_sdiff]
      tauto
    have right : outN D S u = (outN D W u) ∩ S := by
      ext x
      simp only [mem_outN,mem_inter]
      exact ⟨fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    rw [left,right,card_sdiff_add_card_inter]
  have keeps (u : ℕ) (hu : u ∈ W) : 1 ≤ (outN D (W \ S) u).card := by
    have := split u
    have := floor u hu
    have heads : outN D S u ⊆ S := fun _ hv => (mem_outN.mp hv).1
    have := card_le_card heads
    omega
  obtain ⟨w,hw⟩ := nonempty
  obtain ⟨z,hz⟩ := card_pos.mp (keeps w hw)
  have ne : (W \ S).Nonempty := ⟨z,(mem_outN.mp hz).1⟩
  have bound := deficiency_bound_of_size (d := m) (n := q*m+1)
    (fun F U fr deg live => proved F U live deg fr)
    (free.mono_set (show W \ S ⊆ W from sdiff_subset))
    (fun v hv => keeps v (mem_sdiff.mp hv).1) ne
  have prices (v : ℕ) (hv : v ∈ W \ S) :
      m - (outN D (W \ S) v).card ≤ (outN D S v).card - (r-m) := by
    have := split v
    have := floor v (mem_sdiff.mp hv).1
    omega
  have summed := sum_le_sum prices
  have count := card_sdiff_add_card_eq_card sub
  omega

/-- At triangle order 3r, after deleting four vertices the survivors lose at
least two units beyond their allowance of one head per row. -/
theorem four_vertices {D : CH.Digraph} {W S : Finset ℕ} {r : ℕ}
    (free : QFree D W 3) (ne : W.Nonempty) (degree : ∀ u ∈ W, r ≤ (outN D W u).card)
    (sub : S ⊆ W) (four : S.card = 4) (order : W.card = 3*r) (five : 5 ≤ r)
    (prior : CHdegAt 3 (r-1)) : 2 ≤ ∑ u ∈ W \ S, ((outN D S u).card - 1) := by
  have h := deletion_cost free ne degree sub (by omega) (by omega : r-1 ≤ r) prior
  rw [show r-(r-1) = 1 by omega] at h
  omega

end LeanCH.BR.TriangleDeletion

/-- info: 'LeanCH.BR.TriangleDeletion.deletion_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.deletion_cost
