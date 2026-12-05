import checkpoints.r10_20261128.claude_Deep1m
import checkpoints.laws_external_20261130.results.ext_layer_tail_bounds
import checkpoints.laws_external_20261130.results.ext_recentered_floor

namespace LeanCH.BR.ExtInteriorCentre
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6 ClaudeLawS17

/-- Lower bound from the backward DP at an arbitrary retained shell. -/
def incoming (q r : ℕ) (w : ℕ → ℕ) (p b : ℕ) : ℕ :=
  1 + ∑ j ∈ Icc 1 (min (p-1) b), (w (p-j) - ClaudeDeep.nbL3 q r (w p-1)
    (fun m => w (p-m)) (fun m => ExtLayerTailBounds.layerBound q r w (p-m)) (b-j) j)

theorem retained_incoming {D : CH.Digraph} {V W : Finset ℕ} {u q r p z : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (wv : W ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (p1 : 1 ≤ p) (pq : p + 1 ≤ q)
    (zp : z ∈ bfs D V u p) (kept : ∀ i, 1 ≤ i → i ≤ p → bfs D V u i ⊆ W) (b : ℕ) :
    incoming q r (fun i => (bfs D V u i).card) p b ≤ (inBall D W z b).card := by
  classical
  let L := bfs D V u
  let w := fun i => (L i).card
  let J := Icc 1 (min (p-1) b)
  let F := fun j => farSet D W z (L (p-j)) b
  let R := fun j => L (p-j) \ F j
  let Y := fun j => Yc D V L (p-j)
  let β := fun j => ExtLayerTailBounds.layerBound q r w (p-j)
  let gain := fun j => w (p-j) - ClaudeDeep.nbL3 q r (w p-1) (fun m => w (p-m)) β (b-j) j
  have idx {j : ℕ} (hj : j ∈ J) : 1 ≤ j ∧ j ≤ p-1 ∧ j ≤ b := by
    obtain ⟨a,h⟩ := mem_Icc.mp hj
    exact ⟨a,(le_min_iff.mp h).1,(le_min_iff.mp h).2⟩
  have counted : ∀ j ∈ J, gain j ≤ (R j).card := by
    intro j hj
    obtain ⟨_,jp,jb⟩ := idx hj
    have tail := ExtLayerTailBounds.deep_tail_vector (k := p-1) (M := j)
      free hu deg r3 rq (by omega) jp
    have close {m : ℕ} (v : ℕ) (vm : v ∈ Y m) : outN D V v ⊆ Y m ∪ L (p-m+1) :=
      Yc_closed vm
    have dp := (ClaudeDeep.far_dp3 (D := D) (V := W) (L := L) (Y := Y) (s := z)
      (r := r) (c := w p-1) (i := p) (K := j) (w := fun m => w (p-m)) (β := β)
      (free.mono_set wv) (by omega) (by omega)
      (fun t => ClaudeLawS18.top_plain (D := D) (V := W) zp t)
      (fun m _ _ => sdiff_subset.trans (kept (p-m) (by omega) (by omega)))
      (fun m _ _ v vm x hx => close v vm (mem_outN.mpr ⟨wv (mem_outN.mp hx).1,(mem_outN.mp hx).2⟩))
      (fun m _ _ v vm => (deg v (bfs_sub hu _ (sdiff_subset vm))).trans (card_le_card (by
        intro x hx
        obtain vy | vn := mem_union.mp (close v vm hx)
        · exact mem_outN.mpr ⟨kept _ (by omega) (by omega) (sdiff_subset vy),(mem_outN.mp hx).2⟩
        · exact mem_outN.mpr ⟨kept _ (by omega) (by omega) vn,(mem_outN.mp hx).2⟩)))
      (fun _ _ _ => sdiff_subset) (fun _ _ _ => le_rfl)
      (fun m m1 mj => by
        have h := tail m m1 mj
        rw [show p-1+1=p by omega] at h
        change ((L (p-m)) \ ((L (p-m)) \ Tl D V L (p-m))).card ≤ _
        rwa [_root_.sdiff_sdiff_eq_self Tl_sub])
      (b-j) j le_rfl).2
    rw [show j+(b-j)=b by omega] at dp
    change (F j).card ≤ _ at dp
    have part : (R j).card + (F j).card = (L (p-j)).card :=
      card_sdiff_add_card_eq_card (farSet_sub (D := D) (V := W) (s := z) (t := b))
    dsimp only [w] at dp
    dsimp only [gain,w]
    omega
  have sumBound : ∑ j ∈ J, gain j ≤ (J.biUnion R).card := by
    rw [card_biUnion (fun i hi j hj ij => (bfs_disj (D := D) (V := V) (u := u) (p-i) (p-j) (by
      have := idx hi; have := idx hj; omega)).mono sdiff_subset sdiff_subset)]
    exact sum_le_sum counted
  have zw := kept _ p1 le_rfl zp
  have fresh : z ∉ J.biUnion R := by
    intro hz
    obtain ⟨j,hj,zj⟩ := mem_biUnion.mp hz
    have := idx hj
    exact disjoint_left.mp (bfs_disj _ p (by omega : p-j ≠ p)) (mem_sdiff.mp zj).1 zp
  have incl : insert z (J.biUnion R) ⊆ inBall D W z b := by
    intro x hx
    rcases mem_insert.mp hx with rfl | old
    · exact mem_filter.mpr ⟨zw,decide_eq_true (mem_ball.mpr ⟨zw,0,by omega,.refl _⟩)⟩
    obtain ⟨j,hj,memR⟩ := mem_biUnion.mp old
    obtain ⟨xl,near⟩ := mem_sdiff.mp memR
    have ab := idx hj
    have reach : ReachLe D W x z b := by
      by_contra hn
      exact near (mem_farSet.mpr ⟨xl,hn⟩)
    obtain ⟨n,nb,w⟩ := reach
    exact mem_filter.mpr ⟨kept _ (by omega) (by omega) xl,
      decide_eq_true (mem_ball.mpr ⟨zw,n,nb,w⟩)⟩
  have cards := card_le_card incl
  rw [card_insert_of_notMem fresh] at cards
  change 1 + ∑ j ∈ J, gain j ≤ _
  omega


/-- Sufficient width test at any nonempty shell in the retained lower prefix.
Both balls share its center. All tail bounds in the bill are width functions. -/
theorem interior_next_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k p d h e a b : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (p1 : 1 ≤ p) (pk : p ≤ k) (center : (bfs D V u p).Nonempty)
    (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hp : 1 ≤ h) (hn : h ≤ (bfs D V u (k + 1)).card) (width : (bfs D V u (k + 1)).card + d ≤ r + h)
    (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q)
    (d2 : 2 ≤ d) (dq : d ≤ q) (win : 2 * d - 5 ≤ q) (sum : a + b ≤ q) (rad : a ≤ q - d + 2)
    (cut : (puncture D V u k).card + h + h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q)
      < incoming q r (fun i => (bfs D V u i).card) p b + d * a) :
    r ≤ (bfs D V u (k+2)).card+e := by
  by_contra! short
  obtain ⟨W,uw,wv,_,pos,cost⟩ := ExtWideSegment.failure_retained_budget_of_budget
    free hu deg kq nq hp hn width safe (by omega : 1 ≤ d) short
  have kept : ∀ i, 1 ≤ i → i ≤ p → bfs D V u i ⊆ W := by
    intro i i1 ip v hv
    exact uw (mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨i1,by omega⟩,hv⟩)
  obtain ⟨z,zp⟩ := center
  have left := retained_incoming free hu deg wv r3 rq p1 (by omega) zp kept b
  have right := ExtCompletedInball.completed_inball_cut (free.mono_set wv) pos
    (kept p p1 le_rfl zp) d2 dq win sum rad
  omega

#print axioms interior_next_floor

/-- Use the same width caps independently on any shell, including shells
above a chosen center. If the cap leaves a nonempty core, the missing
forward degree must fit inside that core. -/
theorem shell_shortage_cut {D : CH.Digraph} {V : Finset ℕ} {u q r i d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (i1 : 1 ≤ i) (iq : i + 2 ≤ q)
    (dc : d ∈ ExtTailVector.certifiedDegrees q r) (order : (bfs D V u i).card ≤ q * d)
    (proper : ExtLayerTailBounds.layerBound q r (fun l => (bfs D V u l).card) i <
      (bfs D V u i).card) : r < (bfs D V u (i+1)).card+d := by
  by_contra! short
  obtain ⟨mem,win⟩ := mem_filter.mp dc
  obtain ⟨lo,hi⟩ := mem_Icc.mp mem
  have ch : ExtRowInduction.CHdegAt q d := by
    by_cases one : d=1
    · simpa [one] using (ExtRowInduction.base_one (q := q))
    exact ExtCapstoneDegree.capstone_degree (by omega) (by omega) (win.resolve_left one)
  have cap := ExtLayerTailBounds.deep_tail_vector (k := i) (M := 1)
    free hu deg r3 rq iq i1 1 le_rfl le_rfl
  rw [show i+1-1=i by omega] at cap
  have lb := ExtLayerTailBounds.core_order_at_shortage free hu deg ch short (cap.trans_lt proper)
  omega

#print axioms shell_shortage_cut
end LeanCH.BR.ExtInteriorCentre


