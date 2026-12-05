import checkpoints.laws_external_20261130.results.ext_layer_tail_bounds
import checkpoints.laws_external_20261130.results.ext_strict_core_donors

namespace LeanCH.BR.ExtCycleExcursion
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6

/-- A dip after a shell with a nonempty clean core repays at most the
excess above slack, even when earlier shells have arbitrary widths. -/
theorem proper_core_pays {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (short : (bfs D V u (k + 1)).card < r)
    (proper : (Tl D V (bfs D V u) k).card < (bfs D V u k).card) :
    q+r+(Tl D V (bfs D V u) k).card ≤ (bfs D V u k).card+(bfs D V u (k+1)).card := by
  by_cases one : (bfs D V u (k+1)).card+1=r
  · have bound := ExtLayerTailBounds.core_order_at_shortage free hu deg
      (ExtRowInduction.base_one (q := q)) one.le proper
    omega
  have bound := ExtLayerTailBounds.core_order_at_shortage free hu deg
    (ExtRowInduction.base_two (by omega : 1 ≤ q))
    (by omega : (bfs D V u (k+1)).card+2 ≤ r) proper
  omega

/-- Below order 2q+1, a dip leaves exactly r-1 successors and many
full rows to that shell. The lower bound keeps the actual clean order. -/
theorem proper_core_fans {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (q2 : 2 ≤ q) (short : (bfs D V u (k + 1)).card < r) (small : (bfs D V u k).card ≤ 2 * q)
    (proper : (Tl D V (bfs D V u) k).card < (bfs D V u k).card) :
    (bfs D V u (k+1)).card+1=r ∧ ∃ G ⊆ Yc D V (bfs D V u) k,
      2*q+2 ≤ (Yc D V (bfs D V u) k).card+G.card ∧
      ∀ x ∈ G, ∀ z ∈ bfs D V u (k+1), D x z=true := by
  classical
  let Y := Yc D V (bfs D V u) k
  let N := bfs D V u (k+1)
  have ys : Y ⊆ bfs D V u k := sdiff_subset
  have yv := ys.trans (bfs_sub hu k)
  have size : Y.card+(Tl D V (bfs D V u) k).card=(bfs D V u k).card :=
    card_sdiff_add_card_eq_card Tl_sub
  have one : N.card+1=r := by
    by_contra ne
    have shy : (bfs D V u (k+1)).card+2 ≤ r := by change N.card+2 ≤ r; change N.card < r at short; omega
    have bound := ExtLayerTailBounds.core_order_at_shortage free hu deg (ExtRowInduction.base_two (by omega : 1 ≤ q)) shy proper
    omega
  have bill (x : ℕ) (xy : x ∈ Y) :
      r ≤ (outN D Y x).card+(outN D N x).card := by
    have split : outN D V x ⊆ outN D Y x ∪ outN D N x := by
      intro z zv
      rcases mem_union.mp (Yc_closed xy zv) with zy | zn
      · exact mem_union_left _ (mem_outN.mpr ⟨zy,(mem_outN.mp zv).2⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨zn,(mem_outN.mp zv).2⟩)
    exact (deg x (yv xy)).trans ((card_le_card split).trans (card_union_le _ _))
  have sub (x : ℕ) : outN D N x ⊆ N := fun _ hz => (mem_outN.mp hz).1
  have pos (x : ℕ) (xy : x ∈ Y) : 1 ≤ (outN D Y x).card := by
    have := bill x xy
    have := card_le_card (sub x)
    omega
  let G := Y.filter fun x => (outN D Y x).card=1
  have many := ExtStrictCoreDonors.strict_core_donors (by omega) (free.mono_set yv)
    (card_pos.mp (by omega : 0 < Y.card)) pos ((card_le_card ys).trans small)
  refine ⟨one,G,filter_subset _ _,many,?_⟩
  intro x xg z zn
  obtain ⟨xy,od⟩ := mem_filter.mp xg
  have := bill x xy
  have all : N = outN D N x := (eq_of_subset_of_card_le (sub x) (by omega)).symm
  exact (mem_outN.mp (all.le (show z ∈ N from zn))).2

#print axioms proper_core_pays
#print axioms proper_core_fans
end LeanCH.BR.ExtCycleExcursion
