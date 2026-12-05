import checkpoints.laws_external_20261130.results.ext_lawS_f2_diag_return
import checkpoints.laws_external_20261130.results.ext_floor_depth

namespace LeanCH.BR.ExtWideAfterReturn
open Finset BRq2 BRq3 ExtTightDipAndWindow
open DotTwoPassShellTransport (layer)
open ShapeClimbRoot

/-- A q+1 top following a unit excess and a return to zero. The last
two layers have total order 2q, so cannot both retain two heads. -/
theorem wide_after_zero {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (r5 : 5 ≤ r) (rq : r ≤ q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (s1 : (bfs D V u 1).card = r) (s2 : (bfs D V u 2).card = q + 1)
    (s3 : (bfs D V u 3).card + 1 = r) (s4 : (bfs D V u 4).card  ≤  q + 1) :
    ∃ z ∈ bfs D V u 4, (outN D V z \ bfs D V u 5).card ≤ 1 ∧ r ≤ (bfs D V u 5).card+1 := by
  classical
  let L := bfs D V u
  change (L 1).card=r at s1
  change (L 2).card=q+1 at s2
  change (L 3).card+1=r at s3
  change (L 4).card ≤ q+1 at s4
  have sub (i : ℕ) : L i ⊆ V := bfs_sub hu i
  have whereHead {i v x : ℕ} (i1 : 1 ≤ i) (iq : i+1 ≤ q) (vi : v ∈ L i) (vx : x ∈ outN D V v) :
      ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ x ∈ L j := by
    obtain ⟨j,jl,xj⟩ := bfs_step free hu i i1 iq v vi x vx
    by_cases j0 : j=0
    · subst j
      have xu : x=u := by simpa [L,bfs_zero] using xj
      subst x
      exact (free u (i+1) (by omega) iq ((bfs_depth i v vi).snoc hu (mem_outN.mp vx).2)).elim
    exact ⟨j,by omega,jl,xj⟩
  have first (a : ℕ) (ha : a ∈ L 1) : outN D V a ⊆ L 1 ∪ L 2 := by
    intro x hx
    obtain ⟨j,h1,h2,jx⟩ := whereHead (by decide) (by omega : 1+1 ≤ q) ha hx
    rcases (by omega : j=1 ∨ j=2) with rfl | rfl
    · exact mem_union_left _ jx
    · exact mem_union_right _ jx
  have dA (a : ℕ) (ha : a ∈ L 1) : r ≤ (outN D (L 1∪L 2) a).card := by
    apply (deg a (sub 1 ha)).trans
    exact card_le_card (fun x hx => mem_outN.mpr ⟨first a ha hx,(mem_outN.mp hx).2⟩)
  have dB (b : ℕ) (hb : b ∈ L 2) : (outN D (L 1∪L 2) b).Nonempty := by
    by_contra hn
    have hcut : outN D V b ⊆ L 3 := by
      intro x hx
      obtain ⟨j,h1,h2,jx⟩ := whereHead (by decide) (by omega : 2+1 ≤ q) hb hx
      rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl | rfl | rfl
      · exact (hn ⟨x,mem_outN.mpr ⟨mem_union_left _ jx,(mem_outN.mp hx).2⟩⟩).elim
      · exact (hn ⟨x,mem_outN.mpr ⟨mem_union_right _ jx,(mem_outN.mp hx).2⟩⟩).elim
      · exact jx
    have := (deg b (sub 2 hb)).trans (card_le_card hcut)
    omega
  have stable := ExtLawSF2Diag.stab_local (bfs_disj 1 2 (by decide))
    (free.mono_set (union_subset (sub 1) (sub 2))) r5 rq s1 s2 dA dB
  have keepB (b : ℕ) (hb : b ∈ L 2) : r ≤ (outN D (L 2∪L 3) b).card := by
    apply (deg b (sub 2 hb)).trans
    apply card_le_card
    intro x hx
    obtain ⟨j,h1,h2,jx⟩ := whereHead (by decide) (by omega : 2+1 ≤ q) hb hx
    refine mem_outN.mpr ⟨?_,(mem_outN.mp hx).2⟩
    rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl | rfl | rfl
    · exact (stable b hb x jx (mem_outN.mp hx).2).elim
    · exact mem_union_left _ jx
    · exact mem_union_right _ jx
  obtain ⟨fan,_⟩ := ExtTightDipAndWindow.nw_local (bfs_disj 2 3 (by decide))
    (free.mono_set (union_subset (sub 2) (sub 3))) (by omega) s2 s3.le keepB
  have nextHead (a : ℕ) (ha : a ∈ L 1) : ∃ b ∈ L 2, D a b=true := by
    by_contra! no
    have heads : outN D V a ⊆ (L 1).erase a := by
      intro x hx
      have xm := (mem_union.mp (first a ha hx)).resolve_right (fun h => no x h (mem_outN.mp hx).2)
      exact mem_erase.mpr ⟨fun eq => loopfree free (by omega) (sub 1 ha) (eq ▸ (mem_outN.mp hx).2),xm⟩
    have c := (deg a (sub 1 ha)).trans (card_le_card heads)
    rw [card_erase_of_mem ha,s1] at c
    omega
  have reach {v p : ℕ} (early : v ∈ L 1 ∪ L 2) (hp : p ∈ L 3) :
      ∃ m, m ≤ 2 ∧ Walk D V v p m := by
    rcases mem_union.mp early with h | h
    · obtain ⟨b,hb,ab⟩ := nextHead v h
      exact ⟨2,by decide,.step (sub 2 hb) ab (.step (sub 3 hp) (mem_outN.mp (fan b hb hp)).2 (.refl p))⟩
    · exact ⟨1,by decide,.step (sub 3 hp) (mem_outN.mp (fan v h hp)).2 (.refl p)⟩
  have parent {z : ℕ} (hz : z ∈ L 4) : ∃ p ∈ L 3, D p z=true := by
    obtain ⟨p,walk,zv,pz⟩ := (bfs_depth 4 z hz).unsnoc
    have wp : Walk D V u p 3 := walk
    have pv : p ∈ V := wp.end_mem_or.elim (fun e => e ▸ hu) id
    have zb := hz
    change z ∈ bfs D V u 4 at zb
    rw [bfs_pos (by decide)] at zb
    refine ⟨p,?_,pz⟩
    change p ∈ bfs D V u 3
    rw [bfs_pos (by decide)]
    apply mem_layer.mpr
    refine ⟨mem_ball.mpr ⟨pv,3,le_rfl,wp⟩,?_⟩
    intro short
    obtain ⟨_,i,hi,w⟩ := mem_ball.mp short
    exact (mem_layer.mp zb).2 (mem_ball.mpr ⟨zv,i+1,by omega,w.snoc zv pz⟩)
  let W := L 3 ∪ L 4
  have noEarly {z x : ℕ} (hz : z ∈ W) (hx : x ∈ outN D V z) (xe : x ∈ L 1 ∪ L 2) : False := by
    rcases mem_union.mp hz with hp | hn
    · obtain ⟨m,hm,w⟩ := reach xe hp
      exact free x (m+1) (by omega) (by omega) (w.snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
    · obtain ⟨p,hp,pz⟩ := parent hn
      obtain ⟨m,hm,w⟩ := reach xe hp
      exact free x (m+1+1) (by omega) (by omega)
        ((w.snoc (sub 4 hn) pz).snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
  have pRows {p : ℕ} (hp : p ∈ L 3) : r ≤ (outN D W p).card := by
    apply (deg p (sub 3 hp)).trans
    apply card_le_card
    intro x hx
    obtain ⟨j,h1,h2,jx⟩ := whereHead (by decide) (by omega : 3+1 ≤ q) hp hx
    refine mem_outN.mpr ⟨?_,(mem_outN.mp hx).2⟩
    rcases (by omega : j=1 ∨ j=2 ∨ j=3 ∨ j=4) with rfl | rfl | rfl | rfl
    · exact (noEarly (mem_union_left _ hp) hx (mem_union_left _ jx)).elim
    · exact (noEarly (mem_union_left _ hp) hx (mem_union_right _ jx)).elim
    · exact mem_union_left _ jx
    · exact mem_union_right _ jx
  have nearRows {z : ℕ} (hz : z ∈ L 4) : outN D V z \ L 5 ⊆ outN D W z := by
    intro x xm
    obtain ⟨hx,x5⟩ := mem_sdiff.mp xm
    obtain ⟨j,h1,h2,jx⟩ := whereHead (by decide) (by omega : 4+1 ≤ q) hz hx
    refine mem_outN.mpr ⟨?_,(mem_outN.mp hx).2⟩
    rcases (by omega : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) with rfl | rfl | rfl | rfl | rfl
    · exact (noEarly (mem_union_right _ hz) hx (mem_union_left _ jx)).elim
    · exact (noEarly (mem_union_right _ hz) hx (mem_union_right _ jx)).elim
    · exact mem_union_left _ jx
    · exact mem_union_right _ jx
    · exact (x5 jx).elim
  have ne : W.Nonempty := (card_pos.mp (by omega : 0<(L 3).card)).mono subset_union_left
  by_contra! no
  have two : ∀ z ∈ W, 2 ≤ (outN D W z).card := by
    intro z zm
    rcases mem_union.mp zm with zp | zn
    · have := pRows zp; omega
    · have quota := deg z (sub 4 zn)
      have split := card_le_card_sdiff_add_card (s := outN D V z) (t := L 5)
      have lost := card_le_card (nearRows zn)
      by_contra! low
      have few : (outN D V z \ L 5).card ≤ 1 := by omega
      have bad := no z zn few
      change (L 5).card+1 < r at bad
      omega
  have lb := corB (by omega : 1 ≤ q) (free.mono_set (union_subset (sub 3) (sub 4))) two ne
  have ub := card_union_le (L 3) (L 4)
  change 2*q+1 ≤ (L 3∪L 4).card at lb
  omega

#print axioms wide_after_zero
end LeanCH.BR.ExtWideAfterReturn
