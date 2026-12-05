import checkpoints.laws_external_20261130.results.ext_l2_return_cover
import checkpoints.laws_external_20261130.results.ext_marked_puncture

namespace LeanCH.BR.ExtL2DeficitOrder
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- With no landing information the whole punctured ball is still closed
up to its next shell. This is the position-independent target test. -/
theorem puncture_deficit {D : CH.Digraph} {V : Finset ℕ} {u q r k m : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : k + 1 ≤ q)
    (deg : ∀ x ∈ V, r ≤ (outN D V x).card) (ch : ExtRowInduction.CHdegAt q m)
    (ne : (puncture D V u k).Nonempty) (area : (puncture D V u k).card ≤ q * m) :
    r < (bfs D V u (k+1)).card+m := by
  by_contra! shy
  let P := puncture D V u k
  have sub : P ⊆ V := by
    intro x hx
    obtain ⟨j,_,jm⟩ := mem_biUnion.mp hx
    exact bfs_sub hu j jm
  have gt := ExtL2ReturnCover.cover_order (B := P) (C := ∅) (H := ∅) (N := bfs D V u (k+1))
    free sub ch (fun x hx => deg x (sub hx))
    (by
      intro x hx y hy
      have endpt := puncture_step free hu time (mem_sdiff.mp hx).1 hy
      rw [puncture_succ] at endpt
      simpa [P] using endpt)
    (by simpa [P] using ne) (by simpa [Nat.add_comm] using shy)
  exact (not_lt_of_ge area) (by simpa [P] using gt)

#print axioms puncture_deficit

/-- Scalar part of TARGET-A, with its actual terminal cumulative excess
and an induction degree strictly below r whenever r is positive. -/
theorem terminal_area {D : CH.Digraph} {V : Finset ℕ} {u q r k E : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : k + 1 ≤ q) (rq : r ≤ q)
    (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (ch : ExtRowInduction.CHdegAt q (min (r - 1) (1 + (E - (q - r)))))
    (ne : (puncture D V u k).Nonempty)
    (total : (puncture D V u k).card = k * r+E)
    (area : k * r + E ≤ q * (min (r - 1) (1 + (E - (q - r))))) :
    min r (q-E) ≤ (bfs D V u (k+1)).card := by
  have cap := puncture_deficit free hu time deg ch ne (total.trans_le area)
  omega

#print axioms terminal_area
end LeanCH.BR.ExtL2DeficitOrder
