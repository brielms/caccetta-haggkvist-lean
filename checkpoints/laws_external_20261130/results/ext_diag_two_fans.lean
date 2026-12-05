import checkpoints.laws_external_20261130.results.ext_cycle_excursion
import checkpoints.laws_external_20261130.results.ext_wide_top_core

namespace LeanCH.BR.ExtDiagonalTwoFans
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6

/-- A two-unit rise after a flat prefix can repay at most one unit.
At a dip, at least r rows of the wide layer see the entire next shell. -/
theorem two_excess_fans {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (range : 14 ≤ q ∨ r = 12)
    (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card = r + 2) (dip : (bfs D V u (k + 1)).card < r) :
    (bfs D V u (k+1)).card+1=r ∧ ∃ G ⊆ bfs D V u k, r ≤ G.card ∧
      ∀ x ∈ G, ∀ z ∈ bfs D V u (k+1), D x z=true := by
  have proper : (Tl D V (bfs D V u) k).card < (bfs D V u k).card := by
    rcases range with h | h
    · apply ExtWideTopCore.two_excess_proper (t := 3) free hu deg r10 rq k2 half flat top <;> omega
    · apply ExtWideTopCore.two_excess_proper (t := 2) free hu deg r10 rq k2 half flat top <;> omega
  obtain ⟨one,G,gy,many,fan⟩ := ExtCycleExcursion.proper_core_fans free hu deg
    (by omega) dip (by omega) proper
  have ys : Yc D V (bfs D V u) k ⊆ bfs D V u k := sdiff_subset
  have cap := card_le_card ys
  exact ⟨one,G,gy.trans ys,by omega,fan⟩

#print axioms two_excess_fans
end LeanCH.BR.ExtDiagonalTwoFans
