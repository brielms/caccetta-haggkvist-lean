import checkpoints.shen_extension.LayerThirdCircle

namespace LeanCH.BR.LayerBoundaryDistance
open Finset BRq2 BRq3 BR45

/-- From a vertex on a (q+1)-cycle, a b-step walk into a preceding
layer forces r ≤ 2b+2+its excess. The statement retains the actual
width, including the saving when a returning source has been erased. -/
theorem necessary {D : CH.Digraph} {V W Z : Finset ℕ} {q r b z w : ℕ}
    (free : QFree D V q) (ws : W ⊆ V) (zs : Z ⊆ V) (wq : W.card ≤ q)
    (width : Z.card = q + 1) (zmin : ∀ v ∈ Z, 1 ≤ (outN D Z v).card)
    (degree : ∀ v ∈ W, r ≤ (outN D V v).card)
    (keep : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (zz : z ∈ Z) (ww : w ∈ W) (walk : Walk D V z w b) (time : b + 2 ≤ q) :
    r ≤ b ∨ r-b ≤ W.card-(r-(b+2)) := by
  classical
  by_cases small : r ≤ b
  · exact Or.inl small
  right
  have reg := dt_reg (by omega : 1 ≤ q) (ball_q_one q (by omega)) (free.mono_set zs) zmin (by simpa using width)
  have topCap {x m} (path : Walk D V z x m) (mt : m+1 ≤ q) : (outN D Z x).card ≤ m+1 := by
    refine LayerThirdCircle.starts (D:=fun a b => D b a) (T:=outN D Z x) free.reverse zs width
      outN_subset (fun v vm => (reg.2 v vm).ge) zz (by omega) mt ?_
    intro y yh
    obtain ⟨yz,xy⟩ := mem_outN.mp yh
    exact ⟨m+1,by omega,le_rfl,(path.snoc (zs yz) xy).reverse_of_mem (zs zz)⟩
  let A := insert w (outN D W w)
  have av : A ⊆ W := insert_subset ww outN_subset
  have lower : r-b ≤ A.card := by
    have row : outN D V w ⊆ outN D W w ∪ outN D Z w := fun x h => (mem_union.mp (keep w ww h)).elim
      (fun xw => mem_union_left _ (mem_outN.mpr ⟨xw,(mem_outN.mp h).2⟩))
      (fun xz => mem_union_right _ (mem_outN.mpr ⟨xz,(mem_outN.mp h).2⟩))
    have high := (degree w ww).trans ((card_le_card row).trans (card_union_le ..))
    have cap := topCap walk (by omega)
    have skip : w ∉ outN D W w := fun hit => loopfree free (by omega) (ws ww) (mem_outN.mp hit).2
    change _ ≤ (insert w (outN D W w)).card
    rw [card_insert_of_notMem skip]; omega
  have localCap (x) (xa : x ∈ A) : (outN D Z x).card ≤ b+2 := by
    rcases mem_insert.mp xa with eq | arc
    · subst x
      exact (topCap walk (by omega)).trans (by omega)
    · exact topCap (walk.snoc (ws (mem_outN.mp arc).1) (mem_outN.mp arc).2) time
  obtain ⟨C,cw,size,closed⟩ := exists_closed_subset_of_card (free.mono_set ws) wq (min_le_left W.card (r-(b+2)))
  have outside : A ⊆ W \ C := by
    intro x xa
    refine mem_sdiff.mpr ⟨av xa,?_⟩
    intro xc
    have row : outN D V x ⊆ (C.erase x) ∪ outN D Z x := by
      intro y yh
      have edge := (mem_outN.mp yh).2
      rcases mem_union.mp (keep x (av xa) yh) with yw | yz
      · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => loopfree free (by omega) (ws (av xa)) (eq ▸ edge),
          closed x xc y yw edge⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨yz,edge⟩)
    have bound := (degree x (av xa)).trans ((card_le_card row).trans (card_union_le ..))
    have er := card_erase_add_one xc
    have cap := localCap x xa
    omega
  have final := lower.trans (card_le_card outside)
  have split := card_sdiff_add_card_eq_card cw
  omega

/-- The same obstruction iterates. At time b+i the reached part of W
has a sink. All its W heads are new, and its top heads lie among at
most b+i+1 labels on the boundary cycle. -/
theorem clock {D : CH.Digraph} {V W Z : Finset ℕ} {q r b z w h : ℕ}
    (free : QFree D V q) (ws : W ⊆ V) (zs : Z ⊆ V) (wq : W.card ≤ q)
    (width : Z.card = q + 1) (zmin : ∀ v ∈ Z, 1 ≤ (outN D Z v).card)
    (degree : ∀ v ∈ W, r ≤ (outN D V v).card)
    (keep : ∀ v ∈ W, outN D V v ⊆ W ∪ Z)
    (zz : z ∈ Z) (ww : w ∈ W) (walk : Walk D V z w b) (qpos : 1 ≤ q) (time : b + h ≤ q) :
    1 + ∑ i ∈ range h, (r-(b+i+1)) ≤ W.card := by
  classical
  let A := fun i => W ∩ ball D V z (b+i)
  have reg := dt_reg (by omega : 1 ≤ q) (ball_q_one q (by omega)) (free.mono_set zs) zmin (by simpa using width)
  have live (i) : (A i).Nonempty := ⟨w,mem_inter.mpr ⟨ww,mem_ball.mpr ⟨ws ww,b,by omega,walk⟩⟩⟩
  have rise (i) (it : i<h) : (A i).card + (r-(b+i+1)) ≤ (A (i+1)).card := by
    have av : A i ⊆ W := inter_subset_left
    obtain ⟨x,xm,sink⟩ := exists_sink ((free.mono_set ws).mono_set av) (live i) ((card_le_card av).trans wq)
    have high : (outN D Z x).card ≤ b+i+1 := by
      refine LayerThirdCircle.starts (D:=fun a b => D b a) (T:=outN D Z x) free.reverse zs width outN_subset
        (fun v vh => (reg.2 v vh).ge) zz (by omega) (by omega) ?_
      intro y yh
      obtain ⟨_,n,nt,path⟩ := mem_ball.mp (mem_inter.mp xm).2
      obtain ⟨yz,xy⟩ := mem_outN.mp yh
      exact ⟨n+1,by omega,by omega,(path.snoc (zs yz) xy).reverse_of_mem (zs zz)⟩
    have inc : outN D V x ⊆ (A (i+1) \ A i) ∪ outN D Z x := by
      intro y yh
      have edge := (mem_outN.mp yh).2
      rcases mem_union.mp (keep x (av xm) yh) with yw | yz
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨yw,ball_step (mem_inter.mp xm).2 (ws yw) edge⟩,
          fun ya => sink y ya edge⟩)
      · exact mem_union_right _ (mem_outN.mpr ⟨yz,edge⟩)
    have count := (degree x (av xm)).trans ((card_le_card inc).trans (card_union_le ..))
    have grow : A i ⊆ A (i+1) := inter_subset_inter Subset.rfl (ball_mono_radius (by omega))
    have split := card_sdiff_add_card_eq_card grow
    have mono := card_le_card grow
    omega
  have steps (i) (ih : i ≤ h) : 1 + ∑ j ∈ range i, (r-(b+j+1)) ≤ (A i).card := by
    induction i with
    | zero => simpa using card_pos.mpr (live 0)
    | succ i rec =>
      have last := rise i (by omega)
      have prev := rec (by omega)
      rw [sum_range_succ]; omega
  exact (steps h le_rfl).trans (card_le_card inter_subset_left)

end LeanCH.BR.LayerBoundaryDistance

#print axioms LeanCH.BR.LayerBoundaryDistance.necessary
#print axioms LeanCH.BR.LayerBoundaryDistance.clock
