import checkpoints.laws_external_20261130.results.ext_near_cycle

namespace LeanCH.BR.ExtQPlusTwo
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6

/-- Losing one head per early row still forces access to C within three steps. -/
theorem escape_three {D : CH.Digraph} {V A C : Finset ℕ} {q r y : ℕ}
    (free : QFree D V q) (r4 : 4 ≤ r) (rq : r ≤ q) (sub : A ∪ C ⊆ V)
    (small : A.card ≤ 2 * r) (deg : ∀ v ∈ A, r - 1 ≤ (outN D (A ∪ C) v).card)
    (ya : y ∈ A) : ∃ c ∈ C, ∃ n ≤ 3, Walk D V y c n := by
  classical
  by_contra! miss
  let B := A ∪ C
  have keep {x n} (road : Walk D V y x n) (n2 : n ≤ 2) : outN D B x ⊆ A := by
    intro z hz
    obtain za | zc := mem_union.mp (mem_outN.mp hz).1
    · exact za
    · exact (miss z zc (n+1) (by omega) (road.snoc (sub (mem_outN.mp hz).1) (mem_outN.mp hz).2)).elim
  obtain ⟨S,sy,sc⟩ := exists_subset_card_eq (deg y ya)
  have sa := sy.trans (keep (.refl y) (by decide))
  have av : A ⊆ V := subset_union_left.trans sub
  obtain ⟨v,vs,sink⟩ := exists_sink (free.mono_set (sa.trans av))
    (card_pos.mp (by omega : 0<S.card)) (by omega : S.card ≤ q)
  have yr := sy vs
  have road : Walk D V y v 1 := .step (av (sa vs)) (mem_outN.mp yr).2 (.refl _)
  let T := outN D B v
  have ta : T ⊆ A := keep road (by decide)
  have separate : Disjoint S T := disjoint_left.mpr (fun _ xs xt => sink _ xs (mem_outN.mp xt).2)
  have fresh : y ∉ S∪T := by
    intro hy
    rcases mem_union.mp hy with ys | yt
    · exact free y 1 (by decide) (by omega) (.step (av ya) (mem_outN.mp (sy ys)).2 (.refl _))
    · exact free y 2 (by decide) (by omega) (road.snoc (av ya) (mem_outN.mp yt).2)
  let H := insert y (S∪T)
  have ha : H ⊆ A := insert_subset ya (union_subset sa ta)
  have tc : r-1 ≤ T.card := deg v (sa vs)
  have Hcard : H.card ≥ 2*r-1 := by
    dsimp [H]; rw [card_insert_of_notMem fresh,card_union_of_disjoint separate,sc]; omega
  have rem := card_sdiff_add_card_eq_card ha
  have short {x} (hx : x ∈ H) : ∃ n ≤ 2, Walk D V y x n := by
    rcases mem_insert.mp hx with rfl | old
    · exact ⟨0,by decide,.refl _⟩
    rcases mem_union.mp old with xs | xt
    · exact ⟨1,by decide,.step (av (sa xs)) (mem_outN.mp (sy xs)).2 (.refl _)⟩
    · exact ⟨2,by decide,road.snoc (av (ta xt)) (mem_outN.mp xt).2⟩
  have lb := corB (by omega : 1 ≤ q) (free.mono_set (ha.trans av)) (fun x hx => by
    obtain ⟨n,n2,walk⟩ := short hx
    have cover : outN D B x ⊆ outN D H x ∪ (A \ H) := by
      intro z hz
      by_cases zh : z ∈ H
      · exact mem_union_left _ (mem_outN.mpr ⟨zh,(mem_outN.mp hz).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨keep walk n2 hz,zh⟩)
    change 2 ≤ (outN D H x).card
    have cnt := (card_le_card cover).trans (card_union_le _ _)
    have := deg x (ha hx)
    change r-1 ≤ (outN D B x).card at this
    omega) (show H.Nonempty from ⟨y,mem_insert_self _ _⟩)
  have := card_le_card ha
  omega

private theorem donor {D : CH.Digraph} {V C N : Finset ℕ} {r y : ℕ}
    (deg : r ≤ (outN D V y).card) (keep : outN D V y ⊆ C ∪ N)
    (one : (outN D C y).card = 1) (narrow : N.card + 1 ≤ r) :
    ∀ z ∈ N, D y z=true := by
  classical
  intro z zn
  by_contra miss
  have cover : outN D V y ⊆ outN D C y ∪ N.erase z := by
    intro x hx
    rcases mem_union.mp (keep hx) with xc | xn
    · exact mem_union_left _ (mem_outN.mpr ⟨xc,(mem_outN.mp hx).2⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨fun eq => miss (eq ▸ (mem_outN.mp hx).2),xn⟩)
  have cnt := (card_le_card cover).trans (card_union_le _ _)
  rw [card_erase_of_mem zn] at cnt
  have nz := card_pos.mpr (show N.Nonempty from ⟨z,zn⟩)
  omega

/-- An early source with complete access to the first shifted shell seeds
its BFS chains. Six-step access from every older vertex excludes back heads. -/
private theorem restart_access {D : CH.Digraph} {V : Finset ℕ} {u q r a k g : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (kr : k + 1 ≤ r)
    (range : a + 2 + k+1 ≤ q) (length : k + 6 ≤ q) (gw : g ∈ bfs D V u (a + 2))
    (ne : (bfs D V u (a + 3)).Nonempty) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (seed : ∀ z ∈ bfs D V u (a + 3), D g z = true)
    (access : ∀ x ∈ puncture D V u (a + 2), ∀ z ∈ bfs D V u (a + 3),
      ∃ n ≤ 6, Walk D V x z n)
    (flat : ∀ i, 2 ≤ i → i < k → (bfs D V u (a + 2 + i)).card = r)
    (top : (bfs D V u (a + 2 + k)).card ≤ r) : r ≤ (bfs D V u (a+2+k+1)).card := by
  have path : ∀ i, 1 ≤ i → ∀ v ∈ bfs D V u (a+2+i),
      ∃ z ∈ bfs D V u (a+3), Walk D V z v (i-1) := by
    intro i i1; induction i with
    | zero => omega
    | succ i ih =>
      intro v hv
      by_cases iz : i=0
      · subst i; exact ⟨v,hv,.refl _⟩
      obtain ⟨parent,pv,arc⟩ := ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ a+2+i) hv
      obtain ⟨z,zn,road⟩ := ih (by omega) parent pv
      exact ⟨z,zn,by simpa only [show i-1+1=i by omega,Nat.add_sub_cancel] using (road.snoc (bfs_sub hu _ hv) arc)⟩
  apply restart_floor free hu deg r3 rq k2 kr gw ne narrow seed _ _ flat top
  · intro i hi v hv
    obtain ⟨z,zn,road⟩ := path i hi v hv
    have w : Walk D V g v ((i-1)+1) := .step (bfs_sub hu _ zn) (seed z zn) road
    rwa [show i-1+1=i by omega] at w
  · intro i i1 ik v hv x hx
    obtain ⟨j,upper,xj⟩ := bfs_step free hu (a+2+i) (by omega) (by omega) v hv x hx
    have high : a+2<j := by
      by_contra! low
      by_cases zero : j=0
      · subst j; rw [bfs_zero,mem_singleton] at xj; subst x
        exact free u _ (by omega) (by omega) ((bfs_depth _ v hv).snoc hu (mem_outN.mp hx).2)
      obtain ⟨z,zn,road⟩ := path i i1 v hv
      obtain ⟨n,n6,w⟩ := access x (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,low⟩,xj⟩) z zn
      exact free x _ (by omega) (by omega) ((w.append road).snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
    exact ⟨j-(a+2),by omega,by omega,by rwa [show a+2+(j-(a+2))=j by omega]⟩

#print axioms escape_three

/-- Restart after a q+2 shell over a positive prefix of order at most 2r.
Every later shell may have back arcs inside the restarted suffix. -/
theorem returned_suffix_plus_two {D : CH.Digraph} {V : Finset ℕ} {u q r a k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r12 : 12 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (kr : k + 1 ≤ r)
    (range : a + 2 + k+1 ≤ q) (length : k + 6 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r) (wide : (bfs D V u (a + 2)).card = q + 2)
    (ne : (bfs D V u (a + 3)).Nonempty) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (flat : ∀ i, 2 ≤ i → i < k → (bfs D V u (a + 2 + i)).card = r)
    (top : (bfs D V u (a + 2 + k)).card ≤ r) : r ≤ (bfs D V u (a+2+k+1)).card := by
  classical
  let L := bfs D V u
  let A := puncture D V u (a+1)
  let W := L (a+2)
  let N := L (a+3)
  let T := Tl D V L (a+2)
  let C := Yc D V L (a+2)
  have av : A ⊆ V := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i hi
  have cw : C ⊆ W := sdiff_subset
  have wv : W ⊆ V := bfs_sub hu _
  have cv := cw.trans wv
  have nv : N ⊆ V := bfs_sub hu _
  have proper : T.card < W.card := proper_at_four free hu deg (by omega) rq (by omega)
    (by omega) (by omega)
  have lb := ExtLayerTailBounds.core_order_at_shortage free hu deg
    (ExtRowInduction.base_one (q := q)) narrow proper
  change q*1+T.card<W.card at lb
  change W.card=q+2 at wide
  have tc : T.card ≤ 1 := by omega
  have split : C.card+T.card=W.card := card_sdiff_add_card_eq_card Tl_sub
  have closed : ∀ c ∈ C, outN D V c ⊆ C∪N := fun _ hc => Yc_closed hc
  have pos : ∀ c ∈ C, 1 ≤ (outN D C c).card := by
    intro c hc
    have cover : outN D V c ⊆ outN D C c ∪ N := by
      intro x hx
      rcases mem_union.mp (closed c hc hx) with xc | xn
      · exact mem_union_left _ (mem_outN.mpr ⟨xc,(mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xn
    have cnt := (card_le_card cover).trans (card_union_le _ _)
    have := deg c (cv hc)
    change N.card+1 ≤ r at narrow
    omega
  have one (v : ℕ) (vc : v ∈ C) := ExtNearCycle.reach_one (free.mono_set cv)
    (by omega : 4 ≤ q) (by omega : C.card ≤ q+2) pos vc
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0<C.card)
  obtain ⟨g,gc,gone,_⟩ := one c hc
  have seed := donor (deg g (cv gc)) (closed g gc) gone narrow
  have out : ∀ x ∈ A, outN D V x ⊆ A∪W := by
    intro x xa y hy
    exact puncture_succ ▸ puncture_step (k := a+1) free hu (by omega) xa hy
  apply restart_access free hu deg (by omega) rq k2 kr range length (cw gc) ne narrow seed _ flat top
  intro x hx z zn
  rw [puncture_succ (k := a+1)] at hx
  change x ∈ A∪W at hx
  by_cases empty : T=∅
  · have eq : C=W := by change W \ T = W; rw [empty,sdiff_empty]
    obtain ⟨w,ww,i,i2,walk⟩ : ∃ w ∈ W, ∃ i ≤ 2, Walk D V x w i := by
      rcases mem_union.mp hx with xa | xw
      · exact escape_two free (by omega : 1 ≤ r) (by omega) rq av deg early out xa
      · exact ⟨x,xw,0,by decide,.refl _⟩
    obtain ⟨v,vc,unit,n,n3,road⟩ := one w (eq ▸ ww)
    have arc := donor (deg v (cv vc)) (closed v vc) unit narrow z zn
    exact ⟨i+n+1,by omega,(walk.append (road.mono cv)).snoc (nv zn) arc⟩
  · have tpos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    have size : C.card=q+1 := by omega
    have cdeg : ∀ y ∈ C, r ≤ (outN D (C∪N) y).card := by
      intro y yc
      exact (deg y (cv yc)).trans (card_le_card (fun v hv =>
        mem_outN.mpr ⟨closed y yc hv,(mem_outN.mp hv).2⟩))
    have dis : Disjoint C N := (bfs_disj (D := D) (V := V) (u := u) (a+2) (a+3) (by omega)).mono_left cw
    obtain ⟨fans,_⟩ := ExtLawSF2Diag.nw_local dis (free.mono_set (union_subset cv nv))
      (by omega) size narrow cdeg
    have corr : ∀ y ∈ A, r-1 ≤ (outN D (A∪C) y).card := by
      intro y ya
      have cover : outN D V y ⊆ outN D (A∪C) y ∪ T := by
        intro v hv
        rcases mem_union.mp (out y ya hv) with va | vw
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ va,(mem_outN.mp hv).2⟩)
        · by_cases vt : v ∈ T
          · exact mem_union_right _ vt
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ (show v ∈ C from mem_sdiff.mpr ⟨vw,vt⟩),(mem_outN.mp hv).2⟩)
      have cnt := (card_le_card cover).trans (card_union_le _ _)
      have := deg y (av ya)
      omega
    have earlyReach {y} (ya : y ∈ A) : ∃ n ≤ 4, Walk D V y z n := by
      obtain ⟨v,vc,n,n3,road⟩ := escape_three free (by omega) rq (union_subset av cv) early corr ya
      exact ⟨n+1,by omega,road.snoc (nv zn) (mem_outN.mp (fans v vc zn)).2⟩
    rcases mem_union.mp hx with xa | xw
    · obtain ⟨n,n4,road⟩ := earlyReach xa
      exact ⟨n,by omega,road⟩
    · by_cases xc : x ∈ C
      · exact ⟨1,by decide,.step (nv zn) (mem_outN.mp (fans x xc zn)).2 (.refl _)⟩
      have xt : x ∈ T := by by_contra nt; exact xc (mem_sdiff.mpr ⟨xw,nt⟩)
      obtain ⟨_,v,vw,_,_,bad⟩ := mem_Tl.mp xt
      have vt : v ∈ T := mem_Tl.mpr ⟨vw,v,vw,0,.refl _,bad⟩
      have eq := Finset.card_le_one.mp tc x xt v vt
      subst v
      obtain ⟨y,yh,off⟩ := Finset.not_subset.mp bad
      have extend := puncture_step (k := a+2) free hu (by omega)
        (show x ∈ puncture D V u (a+2) by rw [puncture_succ (k := a+1)]; exact mem_union_right _ xw) yh
      rw [puncture_succ (k := a+2),puncture_succ (k := a+1)] at extend
      have ya : y ∈ A := by
        rcases mem_union.mp extend with low | yn
        · exact (mem_union.mp low).resolve_right (fun yw => off (mem_union_left _ yw))
        · exact (off (mem_union_right _ yn)).elim
      obtain ⟨n,n4,road⟩ := earlyReach ya
      exact ⟨n+1,by omega,.step (av ya) (mem_outN.mp yh).2 road⟩

#print axioms returned_suffix_plus_two

end LeanCH.BR.ExtQPlusTwo


