import checkpoints.laws_external_20261130.results.ext_qplus2_floor
import checkpoints.shen_extension.ShapeClimbDead4

namespace LeanCH.BR.ExtOneRiseReturn
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6 ExtQPlusTwo
open ShapeClimbDead ShapeClimbX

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

/-- Every early vertex reaches every vertex of the first narrow shell.
This is the access part of the q+2 flat-suffix argument, before imposing
any conditions on the later layers. -/
theorem plus_two_access {D : CH.Digraph} {V : Finset ℕ} {u q r a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r12 : 12 ≤ r) (rq : r ≤ q) (aq : a + 3 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r) (wide : (bfs D V u (a + 2)).card = q + 2)
    (narrow : (bfs D V u (a + 3)).card + 1 ≤ r) :
    ∀ x ∈ puncture D V u (a+2), ∀ z ∈ bfs D V u (a+3), ∃ n ≤ 6, Walk D V x z n := by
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
  have out : ∀ x ∈ A, outN D V x ⊆ A∪W := by
    intro x xa y hy
    exact puncture_succ ▸ puncture_step (k := a+1) free hu (by omega) xa hy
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

/-- A uniform access time excludes all suffix rows pointing back across
the restart, for any later shell widths. -/
theorem access_heads {D : CH.Digraph} {V : Finset ℕ} {u q a k t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (room : a + 2 + k+1 ≤ q) (budget : k + t ≤ q)
    (access : ∀ x ∈ puncture D V u (a + 2), ∀ z ∈ bfs D V u (a + 3), ∃ n ≤ t, Walk D V x z n) :
    ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ bfs D V u (a+2+i), ∀ x ∈ outN D V v,
      ∃ j, 1 ≤ j ∧ j ≤ i+1 ∧ x ∈ bfs D V u (a+2+j) := by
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
  intro i i1 ik v hv x hx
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

private theorem segment_budget {D : CH.Digraph} {V A B N : Finset ℕ} {q r e : ℕ}
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (av : A ⊆ V) (bv : B ⊆ V) (dis : Disjoint A B)
    (small : A.card + 20 ≤ 4 * q) (lo : 5 ≤ B.card) (hi : B.card ≤ r + 1)
    (allowance : 1 ≤ e ∨ B.card ≤ q)
    (core : ∀ v ∈ A, outN D V v ⊆ A ∪ B)
    (row : ∀ v ∈ B, outN D V v ⊆ (A ∪ B) ∪ N) : r ≤ N.card+e := by
  classical
  by_contra! short
  obtain ⟨S,sb,sc,one,costAll⟩ := ExtWideSegment.cheap_segment (by omega : 1 ≤ q)
    (free.mono_set bv) (by omega : B.card ≤ 2*q) 5 lo
  let U := A ∪ S
  have split (v : ℕ) (x : ℕ) (ax : x ∈ A ∪ B) (vx : D v x=true) :
      x ∈ outN D U v ∪ outN D (B \ S) v := by
    rcases mem_union.mp ax with a | b
    · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ a,vx⟩)
    by_cases s : x ∈ S
    · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ s,vx⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨b,s⟩,vx⟩)
  have high : ∀ v ∈ A, 4 ≤ (outN D U v).card := by
    intro v va
    have incl : outN D V v ⊆ outN D U v ∪ outN D (B \ S) v :=
      fun x hx => split v x (core v va hx) (mem_outN.mp hx).2
    have total := (card_le_card incl).trans (card_union_le _ _)
    have bound : (outN D (B \ S) v).card ≤ (B \ S).card :=
      card_le_card (fun _ hx => (mem_outN.mp hx).1)
    have cut := card_sdiff_add_card_eq_card sb
    have dv := deg v (av va)
    omega
  have low : ∀ v ∈ S, 1 ≤ (outN D U v).card := by
    intro v vs
    have incl : outN D V v ⊆ (outN D U v ∪ outN D (B \ S) v) ∪ N := by
      intro x hx
      rcases mem_union.mp (row v (sb vs) hx) with old | fresh
      · exact mem_union_left _ (split v x old (mem_outN.mp hx).2)
      · exact mem_union_right _ fresh
    have total := (card_le_card incl).trans (card_union_le _ _)
    have add := card_union_le (outN D U v) (outN D (B \ S) v)
    have loss := one v vs
    have dv := deg v (bv (sb vs))
    have single := Finset.single_le_sum (f := fun x => (outN D (B \ S) x).card)
      (fun _ _ => Nat.zero_le _) vs
    omega
  have pos : ∀ v ∈ U, 1 ≤ (outN D U v).card := by
    intro v vu
    rcases mem_union.mp vu with va | vs
    · exact (by decide : 1 ≤ 4).trans (high v va)
    · exact low v vs
  have sn : S.Nonempty := card_pos.mp (by omega)
  have ch := ExtCapstoneDegree.capstone_degree (d := 4) (q := q) (by decide) (by omega) (by omega)
  have lb := BRsGen.deficiency_bound_of_size (d := 4) (n := q*4+1)
    (fun F H hf hm hn => ch F H hn hm hf) (free.mono_set (union_subset av (sb.trans bv)))
    pos (sn.mono subset_union_right)
  have zero : (∑ v ∈ A, (4-(outN D U v).card))=0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (high v hv))
  have cost : (∑ v ∈ S, (4-(outN D U v).card)) ≤ 5*3 := by
    calc
      _ ≤ ∑ _v ∈ S, 3 := sum_le_sum (fun v hv => by have := low v hv; omega)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),sc]
  change q*4+1 ≤ (A ∪ S).card+(∑ v ∈ A ∪ S, (4-(outN D U v).card)) at lb
  rw [card_union_of_disjoint (dis.mono_right sb),sum_union (dis.mono_right sb),zero,sc] at lb
  omega

/-- A packed suffix following the q+2 restart forces the next layer floor. -/
theorem plus_two_segment_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r12 : 12 ≤ r) (rq : r ≤ q) (k1 : 1 ≤ k) (budget : a + 2 + k+1 ≤ q) (length : k + 6 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r)
    (wide : (bfs D V u (a + 2)).card = q + 2) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (segment : (∑ i ∈ Icc 1 (k - 1), (bfs D V u (a + 2 + i)).card) + 20 ≤ 4 * q)
    (lo : 5 ≤ (bfs D V u (a + 2 + k)).card) (hi : (bfs D V u (a + 2 + k)).card ≤ r + 1)
    (allowance : 1 ≤ e ∨ (bfs D V u (a + 2 + k)).card ≤ q) :
    r ≤ (bfs D V u (a+2+k+1)).card+e := by
  classical
  let P := fun i => bfs D V u (a+2+i)
  let A := (Icc 1 (k-1)).biUnion P
  have av : A ⊆ V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu _ xi
  have inside {i x} (one : 1 ≤ i) (ik : i < k) (xi : x ∈ P i) : x ∈ A :=
    mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨one,by omega⟩,xi⟩
  have dis : Disjoint A (P k) := by
    apply disjoint_left.mpr
    intro x xa xk
    obtain ⟨i,im,xi⟩ := mem_biUnion.mp xa
    have := (mem_Icc.mp im).2
    exact disjoint_left.mp (bfs_disj (a+2+i) (a+2+k) (by omega)) xi xk
  have heads := access_heads free hu budget length (plus_two_access free hu deg r12 rq (by omega) early wide narrow)
  apply segment_budget (A := A) (B := P k) free deg (by omega) rq av (bfs_sub hu _) dis
    ((Nat.add_le_add_right card_biUnion_le 20).trans segment) lo hi allowance
  · intro v va x hx
    obtain ⟨i,im,vl⟩ := mem_biUnion.mp va
    obtain ⟨i1,ih⟩ := mem_Icc.mp im
    obtain ⟨j,j1,jh,xj⟩ := heads i i1 (by omega) v vl x hx
    by_cases eq : j=k
    · exact mem_union_right _ (eq ▸ xj)
    · exact mem_union_left _ (inside j1 (by omega) xj)
  · intro v vk x hx
    obtain ⟨j,j1,jh,xj⟩ := heads k k1 le_rfl v vk x hx
    by_cases next : j=k+1
    · subst j; exact mem_union_right _ xj
    by_cases eq : j=k
    · exact mem_union_left _ (mem_union_right _ (eq ▸ xj))
    · exact mem_union_left _ (mem_union_left _ (inside j1 (by omega) xj))

#print axioms plus_two_access
#print axioms access_heads
#print axioms plus_two_segment_floor
end LeanCH.BR.ExtOneRiseReturn
