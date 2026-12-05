import checkpoints.laws_external_20261130.results.ext_diagonal_incoming
import checkpoints.laws_external_20261130.results.ext_completed_inball
import checkpoints.laws_external_20261130.results.ext_wide_segment

namespace LeanCH.BR.ExtRecenteredFloor
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-- The two-ball certificate for an actual failed successor. Center both
balls at a vertex of the last usable flat layer p, anywhere inside the
retained prefix. Widths after p are unrestricted apart from the displayed
size tests. All graph hypotheses are raw BFS hypotheses. -/
theorem recentered_next_floor_of_budget {D : CH.Digraph} {V : Finset ℕ} {u q r k p d h e a b : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (p1 : 1 ≤ p) (pk : p ≤ k)
    (flat : ∀ i, 1 ≤ i → i ≤ p → (bfs D V u i).card = r)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q)
    (d2 : 2 ≤ d) (dq : d ≤ q) (win : 2 * d - 5 ≤ q) (budget : a + b ≤ q) (radius : a ≤ q - d + 2)
    (cut : (puncture D V u k).card + h + h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) <
      (1 + ∑ j ∈ Icc 1 (min (p - 1) b), min (if r < q then r else r - 1) (Nat.choose b j)) + d * a) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  by_contra! short
  obtain ⟨W,uw,wv,_,pos,cost⟩ := ExtWideSegment.failure_retained_budget_of_budget
    free hu deg kq nq hpos hsize width safe (by omega : 1 ≤ d) short
  have kept : ∀ i, 1 ≤ i → i ≤ p → bfs D V u i ⊆ W := by
    intro i i1 ip x hx
    exact uw (mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨i1,by omega⟩,hx⟩)
  obtain ⟨z,zp⟩ := card_pos.mp (show 0 < (bfs D V u p).card by rw [flat p p1 le_rfl]; omega)
  have pair := ExtCompletedInball.completed_inball_cut (free.mono_set wv) pos
    (kept p p1 le_rfl zp) d2 dq win budget radius
  by_cases above : r < q
  · simp only [above, ↓reduceIte] at cut
    have lower := ExtFlatIncoming.retained_flat_incoming free hu wv above p1 (by omega)
      zp deg flat kept b
    omega
  · simp only [above, ↓reduceIte] at cut
    have lower := ExtDiagonalIncoming.diagonal_flat_incoming free hu wv r3 rq p1 (by omega)
      zp deg flat kept b
    omega

theorem recentered_next_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k p d h e a b : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (p1 : 1 ≤ p) (pk : p ≤ k)
    (flat : ∀ i, 1 ≤ i → i ≤ p → (bfs D V u i).card = r)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (e1 : 1 ≤ e)
    (d2 : 2 ≤ d) (dq : d ≤ q) (win : 2 * d - 5 ≤ q) (budget : a + b ≤ q) (radius : a ≤ q - d + 2)
    (cut : (puncture D V u k).card + h + h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) <
      (1 + ∑ j ∈ Icc 1 (min (p - 1) b), min (if r < q then r else r - 1) (Nat.choose b j)) + d * a) :
    r ≤ (bfs D V u (k+2)).card+e :=
  recentered_next_floor_of_budget free hu deg r3 rq p1 pk flat kq nq hpos hsize width (Or.inl e1) d2 dq win budget radius cut

#print axioms recentered_next_floor
end LeanCH.BR.ExtRecenteredFloor
