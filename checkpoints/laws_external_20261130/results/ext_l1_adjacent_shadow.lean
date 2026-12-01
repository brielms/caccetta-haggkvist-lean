import checkpoints.laws_external_20261130.results.ext_l1_terminal_ancestors
import checkpoints.laws_external_20261130.results.ext_diagonal_carrier
import checkpoints.laws_external_20261130.results.ext_cycle_excursion

namespace LeanCH.BR.ExtL1AdjacentShadow
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6 ExtWideTopCore

/-- All current-shell vertices that can reach an actual row returning to H
without leaving their shell. -/
noncomputable def shadow (D : CH.Digraph) (V B H : Finset ℕ) : Finset ℕ := by
  classical exact (B.filter (fun v => (outN D V v ∩ H).Nonempty)).biUnion (ancestors D B)

/-- Even if a shell is entirely tail closure, the part covered by returns to
the previous clean core charges every distinct raw row separately. -/
theorem shadow_charge {D : CH.Digraph} {V : Finset ℕ} {u q r X j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (rq : r ≤ q) (room : 2*X+5 ≤ q) (width : (bfs D V u (j+1)).card ≤ r+X)
    (pair : (Yc D V (bfs D V u) j).card+(bfs D V u (j+1)).card ≤ 2*r+X) :
    let B := bfs D V u (j+1)
    let H := Yc D V (bfs D V u) j
    (shadow D V B H).card ≤ (B.filter (fun v => 0 < (outN D V v ∩ H).card)).card*(B.card+2-r) := by
  classical
  let B := bfs D V u (j+1)
  let H := Yc D V (bfs D V u) j
  let S := B.filter (fun v => (outN D V v ∩ H).Nonempty)
  have price (v : ℕ) (vm : v ∈ S) : (ancestors D B v).card ≤ B.card+2-r := by
    obtain ⟨vb,hit⟩ := mem_filter.mp vm
    have cap := ExtL1TerminalAncestors.adjacent_cone free hu deg rq room width pair vb hit
    change (ancestors D B v).card+r ≤ B.card+2 at cap
    omega
  have bill := (card_biUnion_le (s := S) (t := ancestors D B)).trans (sum_le_sum price)
  change (S.biUnion (ancestors D B)).card ≤ (B.filter (fun v => 0 < (outN D V v ∩ H).card)).card*(B.card+2-r)
  simpa [S,card_pos] using bill

/-- If two consecutive widths total at most 2r and the second is narrow,
it sends no edge into the preceding clean core. -/
theorem narrow_no_return {D : CH.Digraph} {V : Finset ℕ} {u q r j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (q2 : 2 ≤ q) (rq : r ≤ q) (narrow : (bfs D V u (j+1)).card < r)
    (pair : (bfs D V u j).card + (bfs D V u (j+1)).card ≤ 2*r) :
    ∀ v ∈ bfs D V u (j+1), ¬(outN D V v ∩ Yc D V (bfs D V u) j).Nonempty := by
  classical
  let L := bfs D V u
  let Y := Yc D V L j
  have yc : Y ⊆ L j := sdiff_subset
  intro v vm
  rintro ⟨x,xm⟩
  obtain ⟨xo,xy⟩ := mem_inter.mp xm
  have parts := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := j))
  change Y.card+(Tl D V L j).card=(L j).card at parts
  have ne := card_pos.mpr (show Y.Nonempty from ⟨x,xy⟩)
  have w := card_le_card yc
  change (L j).card+(L (j+1)).card ≤ 2*r at pair
  obtain ⟨unit,G,gy,ng,fan⟩ := ExtCycleExcursion.proper_core_fans free hu deg q2 narrow
    (by change (L j).card ≤ 2*q; omega) (by change (Tl D V L j).card < (L j).card; omega)
  change (L (j+1)).card+1=r at unit
  change 2*q+2 ≤ Y.card+G.card at ng
  have eq : G=Y := eq_of_subset_of_card_le gy (by omega)
  have xv := fan x (eq.symm ▸ xy) v vm
  exact free v 2 (by decide) q2 (.step (mem_outN.mp xo).1 (mem_outN.mp xo).2
    (.step (bfs_sub hu (j+1) vm) xv (.refl v)))

/-- At terminal excess zero and degree at least six, at most two current
vertices can reach any adjacent clean return through the current shell. -/
theorem zero_shadow {D : CH.Digraph} {V : Finset ℕ} {u q r j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ y ∈ V, r ≤ (outN D V y).card)
    (r6 : 6 ≤ r) (rq : r ≤ q) (j1 : 1 ≤ j) (width : (bfs D V u (j+1)).card ≤ r)
    (pair : (bfs D V u j).card+(bfs D V u (j+1)).card ≤ 2*r) :
    (shadow D V (bfs D V u (j+1)) (Yc D V (bfs D V u) j)).card ≤ 2 := by
  classical
  let L := bfs D V u
  let A := Yc D V L j
  let B := L (j+1)
  let S := B.filter (fun v => (outN D V v ∩ A).Nonempty)
  change (S.biUnion (ancestors D B)).card ≤ 2
  by_cases empty : S=∅
  · simp [empty]
  obtain ⟨b,bm⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨bb,hit⟩ := mem_filter.mp bm
  have flat : (bfs D V u (j+1)).card=r := by
    by_contra miss
    exact narrow_no_return free hu deg (by omega) rq (by omega) pair b bb hit
  have previous := ExtDiagonalCarrier.bfs_returns free hu deg r6 rq j1 (by omega) flat
  have subset : S ⊆ {b} := by
    intro z zm
    obtain ⟨bz,y,ym⟩ := mem_filter.mp zm
    obtain ⟨x,xm⟩ := hit
    exact mem_singleton.mpr (previous.2 z bz b bb y (mem_inter.mp ym).2 x (mem_inter.mp xm).2
      (mem_outN.mp (mem_inter.mp ym).1).2 (mem_outN.mp (mem_inter.mp xm).1).2)
  have eq : S={b} := Subset.antisymm subset (singleton_subset_iff.mpr bm)
  rw [eq,singleton_biUnion]
  have ys := card_le_card (show A ⊆ L j from sdiff_subset)
  have cap := ExtL1TerminalAncestors.adjacent_cone (X := 0) free hu deg rq (by omega)
    (by omega) (by change A.card+(L (j+1)).card ≤ 2*r+0; change (L j).card+(L (j+1)).card ≤ 2*r at pair; omega)
    bb hit
  change (ancestors D B b).card+r ≤ B.card+2 at cap
  change B.card=r at flat
  omega

/-- Every member of the tail closure outside the shadow reaches a raw row
with no head in the previous clean core. -/
theorem raw_outside_shadow {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {j x : ℕ}
    (xt : x ∈ Tl D V L (j+1)) (outside : x ∉ shadow D V (L (j+1)) (Yc D V L j)) :
    ∃ v ∈ L (j+1), ∃ n, Walk D (L (j+1)) x v n ∧ ¬outN D V v ⊆ L (j+1) ∪ L (j+2) ∧
      Disjoint (outN D V v) (Yc D V L j) := by
  classical
  obtain ⟨xb,v,vb,n,walk,raw⟩ := mem_Tl.mp xt
  refine ⟨v,vb,n,walk,raw,disjoint_left.mpr ?_⟩
  intro y yo yc
  apply outside
  apply mem_biUnion.mpr
  exact ⟨v,mem_filter.mpr ⟨vb,y,mem_inter.mpr ⟨yo,yc⟩⟩,mem_filter.mpr ⟨xb,n,walk⟩⟩

#print axioms shadow_charge
#print axioms narrow_no_return
#print axioms zero_shadow
#print axioms raw_outside_shadow
end LeanCH.BR.ExtL1AdjacentShadow
