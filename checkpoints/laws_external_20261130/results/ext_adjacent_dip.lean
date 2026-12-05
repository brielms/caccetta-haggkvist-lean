import checkpoints.laws_external_20261130.results.ext_wide_top_core
import checkpoints.laws_external_20261130.results.ext_return_shield

namespace LeanCH.BR.ExtAdjacentDip
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6 ExtWideTopCore

/-- A strict dip immediately after a single extra vertex forces diagonal
equality and complete adjacency from the wide layer to the dip. -/
theorem adjacent_dip_fan {D : CH.Digraph} {V : Finset ℕ} {u q r w : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (w2 : 2 ≤ w) (half : w ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < w → (bfs D V u i).card = r)
    (wide : (bfs D V u w).card = r + 1) (dip : (bfs D V u (w + 1)).card + 1 ≤ r) :
    q=r ∧ (bfs D V u (w+1)).card+1=r ∧
      ∀ v ∈ bfs D V u w, ∀ z ∈ bfs D V u (w+1), D v z=true := by
  classical
  let L := bfs D V u
  obtain ⟨proper,floor⟩ := wide_top_half_floor free hu deg r10 rq w2 half flat wide
  have order := ExtLayerTailBounds.core_order_at_shortage free hu deg
    (ExtRowInduction.base_one (q := q)) dip proper
  have eq : q=r := by omega
  refine ⟨eq,by omega,?_⟩
  have empty : Tl D V L w=∅ := card_eq_zero.mp (by dsimp [L]; omega)
  have heads : ∀ v ∈ L w, outN D V v ⊆ L w ∪ L (w+1) := by
    intro v vm
    by_contra notClean
    have bad : v ∈ Tl D V L w := mem_Tl.mpr ⟨vm,v,vm,0,.refl _,notClean⟩
    rw [empty] at bad
    exact notMem_empty _ bad
  have sub : L w ∪ L (w+1) ⊆ V := union_subset (bfs_sub hu _) (bfs_sub hu _)
  obtain ⟨fan,_⟩ := ExtLawSF2Diag.nw_local (bfs_disj w (w+1) (by omega))
    (free.mono_set sub) (by omega) (wide.trans (by omega)) dip (by
      intro v vm
      apply (deg v (bfs_sub hu _ vm)).trans (card_le_card ?_)
      exact fun x hx => mem_outN.mpr ⟨heads v vm hx,(mem_outN.mp hx).2⟩)
  exact fun v vm z zm => (mem_outN.mp (fan v vm zm)).2

/-- Restart at an adjacent (+1,-1) pair after a flat prefix of arbitrary
length. Every subsequent flat run ending with a layer of width at most r
has successor at least r. This includes the dip itself as the final layer. -/
theorem adjacent_dip_suffix_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a h : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (half : a + 2 ≤ (r + 1) / 2) (h1 : 1 ≤ h)
    (range : a + 2 + h+2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i < a + 2 → (bfs D V u i).card = r)
    (wide : (bfs D V u (a + 2)).card = r + 1) (dip : (bfs D V u (a + 3)).card + 1 ≤ r)
    (afterDip : ∀ i, 2 ≤ i → i < h → (bfs D V u (a + 2 + i)).card = r)
    (top : (bfs D V u (a + 2 + h)).card ≤ r) : r ≤ (bfs D V u (a+2+h+1)).card := by
  classical
  let L := bfs D V u
  obtain ⟨qr,exactDip,fan⟩ := adjacent_dip_fan free hu deg r10 rq (by omega) half flat wide dip
  change (bfs D V u (a+3)).card+1=r at exactDip
  have down (i : ℕ) (i1 : 1 ≤ i) (w : ℕ) (wm : w ∈ L (a+2))
      (z : ℕ) (zm : z ∈ L (a+2+i)) : Walk D V w z i := by
    induction i generalizing z with
    | zero => omega
    | succ i ih =>
      by_cases zero : i=0
      · subst i
        exact .step (bfs_sub hu _ zm) (fan w wm z zm) (.refl _)
      obtain ⟨y,ym,yz⟩ := ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ a+2+i) zm
      exact (ih (by omega) y ym).snoc (bfs_sub hu _ zm) yz
  have heads (i : ℕ) (i1 : 1 ≤ i) (ih : i ≤ h) (v : ℕ) (vm : v ∈ L (a+2+i))
      (x : ℕ) (xo : x ∈ outN D V v) : ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ x ∈ L (a+2+j) := by
    obtain ⟨j,jmax,xj⟩ := bfs_step free hu (a+2+i) (by omega) (by omega) v vm x xo
    have old : a+2<j := by
      by_contra! low
      by_cases zero : j=0
      · subst j
        rw [bfs_zero,mem_singleton] at xj
        subst x
        exact free u _ (by omega) (by omega) ((bfs_depth _ v vm).snoc hu (mem_outN.mp xo).2)
      by_cases eq : j=a+2
      · subst j
        exact free x _ (by omega) (by omega)
          ((down i i1 x xj v vm).snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)
      obtain ⟨w,wm,n,nt,xw⟩ := flat_prefix_exit free hu deg (by omega) rq (by omega)
        flat (by omega) (by omega) xj
      exact free x _ (by omega) (by omega)
        ((xw.append (down i i1 w wm v vm)).snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)
    exact ⟨j-(a+2),by omega,by omega,by rwa [show a+2+(j-(a+2))=j by omega]⟩
  have ne : (L (a+3)).Nonempty := card_pos.mp (by change 0<(bfs D V u (a+3)).card; omega)
  by_cases one : h=1
  · subst h
    obtain ⟨v,vm,sink⟩ := exists_sink (free.mono_set (bfs_sub hu (a+3))) ne
      (show (L (a+3)).card ≤ q by change (bfs D V u (a+3)).card ≤ q; omega)
    apply (deg v (bfs_sub hu _ vm)).trans (card_le_card ?_)
    intro x xo
    obtain ⟨j,j1,jmax,xj⟩ := heads 1 le_rfl le_rfl v vm x xo
    rcases (show j=1 ∨ j=2 by omega) with rfl | rfl
    · exact (sink x xj (mem_outN.mp xo).2).elim
    · exact xj
  obtain ⟨g,gm⟩ := card_pos.mp (show 0<(bfs D V u (a+2)).card by omega)
  exact ExtReturnShield.restart_floor free hu deg (by omega) rq (by omega) (by omega)
    gm ne dip (fan g gm) (fun i i1 => down i i1 g gm) heads afterDip top

#print axioms adjacent_dip_fan
#print axioms adjacent_dip_suffix_floor
end LeanCH.BR.ExtAdjacentDip
