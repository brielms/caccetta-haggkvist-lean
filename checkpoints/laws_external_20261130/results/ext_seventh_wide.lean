import checkpoints.laws_external_20261130.results.ext_one_rise_gap_wide
import checkpoints.laws_external_20261130.results.ext_next_return_cycle

namespace LeanCH.BR.ExtSeventhWide
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6
open ShapeClimbX ShapeClimbDead

/-- For each successor individually, its reachable predecessors grow by
one per reverse step until they exhaust the closed core. -/
theorem target_growth {D : CH.Digraph} {V C W N : Finset ℕ} {r q z p : ℕ}
    (free : QFree D V q) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (wv : W ⊆ V) (nv : N ⊆ V) (cw : C ⊆ W) (wc : W.card ≤ q + 1) (nc : N.card ≤ r)
    (rows : ∀ x ∈ C, outN D V x ⊆ C ∪ N) (zn : z ∈ N) (parent : ∃ w ∈ W, D w z = true)
    (size : p ≤ C.card) : ∃ S ⊆ C, S.card=p ∧ ∀ x ∈ S, ∃ n ≤ p, Walk D V x z n := by
  classical
  induction p with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ p ih =>
    obtain ⟨S,sc,sz,reach⟩ := ih (by omega)
    let E := C \ S
    have ec : E ⊆ C := sdiff_subset
    have ev := ec.trans (cw.trans wv)
    have cut := card_sdiff_add_card_eq_card sc
    change E.card+S.card=C.card at cut
    have edge : ∃ v ∈ E, D v z=true ∨ ∃ y ∈ S, D v y=true := by
      by_contra! absent
      by_cases small : E.card ≤ q
      · obtain ⟨v,ve,sink⟩ := exists_sink (free.mono_set ev) (card_pos.mp (by omega)) small
        have include' : outN D V v ⊆ N.erase z := by
          intro x hx
          rcases mem_union.mp (rows v (ec ve) hx) with xc | xn
          · by_cases xs : x ∈ S
            · exact ((absent v ve).2 x xs (mem_outN.mp hx).2).elim
            · exact (sink x (mem_sdiff.mpr ⟨xc,xs⟩) (mem_outN.mp hx).2).elim
          · exact mem_erase.mpr ⟨fun eq => (absent v ve).1 (eq ▸ (mem_outN.mp hx).2),xn⟩
        have cnt := (deg v (ev ve)).trans (card_le_card include')
        rw [card_erase_of_mem zn] at cnt
        have := card_pos.mpr (show N.Nonempty from ⟨z,zn⟩)
        omega
      · have eq : E=W := eq_of_subset_of_card_le (ec.trans cw) (by omega)
        obtain ⟨w,ww,wz⟩ := parent
        exact (absent w (eq.symm ▸ ww)).1 wz
    obtain ⟨v,ve,vc⟩ := edge
    have fresh := (mem_sdiff.mp ve).2
    refine ⟨insert v S,insert_subset (ec ve) sc,by rw [card_insert_of_notMem fresh,sz],?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | xs
    · rcases vc with ez | ⟨y,ys,vy⟩
      · exact ⟨1,by omega,.step (nv zn) ez (.refl _)⟩
      · obtain ⟨n,nb,yz⟩ := reach y ys
        exact ⟨n+1,by omega,.step (wv (cw (sc ys))) vy yz⟩
    · obtain ⟨n,nb,walk⟩ := reach x xs
      exact ⟨n,by omega,walk⟩
private def NearSink (D : CH.Digraph) (V W : Finset ℕ) (x b : ℕ) :=
  ∃ s ∈ V, outN D V s ⊆ W ∧ ∃ n<b, Walk D V x s n

private theorem terminal_sinks {D : CH.Digraph} {V : Finset ℕ} {u q r p : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (rq : r ≤ q) (q2 : 2 ≤ q)
    (one : (bfs D V u 1).card = r) (ps : p ≤ r) :
    ∃ P ⊆ bfs D V u 1, P.card=p ∧ ∀ x ∈ P, NearSink D V (bfs D V u 2) x p := by
  classical
  let A := bfs D V u 1
  have av : A ⊆ V := bfs_sub hu 1
  have aq : A.card ≤ q := one.le.trans rq
  obtain ⟨P,pa,pc,_,loss⟩ := ExtWideSegment.cheap_segment (by omega : 1 ≤ q) (free.mono_set av)
    (by omega) p (ps.trans one.ge)
  have closed {x y} (xp : x ∈ P) (ya : y ∈ A) (xy : D x y=true) : y ∈ P := by
    by_contra no
    have yo : y ∈ outN D (A \ P) x := mem_outN.mpr ⟨mem_sdiff.mpr ⟨ya,no⟩,xy⟩
    have := Finset.single_le_sum (f := fun z => (outN D (A \ P) z).card) (fun _ _ => Nat.zero_le _) xp
    have := card_pos.mpr (show (outN D (A \ P) x).Nonempty from ⟨y,yo⟩)
    omega
  have pv := pa.trans av
  obtain ⟨rank,up⟩ := ExtTightDipAndWindow.exists_rank P (free.mono_set pv) (by omega)
  refine ⟨P,pa,pc,?_⟩
  intro x hx
  obtain ⟨s,sm,⟨n,nt,road⟩,sink⟩ := ExtUniformFar.Rch_sink pv up hx
  have sp := ExtUniformFar.Rch_sub sm
  have sz := card_le_card (ExtUniformFar.Rch_sub (D := D) (P := P) (w := x))
  have pos := card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  refine ⟨s,pv sp,?_,n,by omega,road⟩
  intro y hy
  obtain ⟨i,ile,yi⟩ := bfs_step free hu 1 le_rfl q2 s (pa sp) y hy
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
  · rw [bfs_zero,mem_singleton] at yi
    subst y
    exact (free u 2 (by decide) q2 ((bfs_depth 1 s (pa sp)).snoc hu (mem_outN.mp hy).2)).elim
  · exact (sink y (closed sp yi (mem_outN.mp hy).2) (mem_outN.mp hy).2).elim
  · exact yi

/-- When the second layer has unit excess, every first-shell row reaches
the third shell quickly from either its many internal heads or its many
wide-shell heads. One overloaded second-shell row can be removed with it. -/
theorem full_first_discount {D : CH.Digraph} {V : Finset ℕ} {u q r k s d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (rq : r ≤ q) (k3 : 3 ≤ k) (half : 2 * d + 1 ≤ r)
    (size : s + 2 ≤ r - 3) (smallBudget : s + 3 + k ≤ q + 1) (largeBudget : r - s + 2+k ≤ q + 1)
    (heavyBudget : d + k + 2 ≤ q) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (one : (bfs D V u 1).card = r) (wide : (bfs D V u 2).card = r + 1)
    (three : (bfs D V u 3).card ≤ r) (ns : (bfs D V u (k + 1)).card ≤ q)
    (hs : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - r + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let A := bfs D V u 1
  let W := bfs D V u 2
  let N := bfs D V u 3
  let C := Yc D V (bfs D V u) 2
  let B := W.filter (fun v => r-d < (outN D A v).card)
  let K := A∪B
  have av : A ⊆ V := bfs_sub hu _
  have wv : W ⊆ V := bfs_sub hu _
  have nv : N ⊆ V := bfs_sub hu _
  have cw : C ⊆ W := sdiff_subset
  have bw : B ⊆ W := filter_subset _ _
  have ac : A.card=r := one
  have wc : W.card=r+1 := wide
  have early : (puncture D V u 1).card=r := by simpa [puncture] using one
  have cap : r-3 ≤ C.card := ExtOneRiseCore.core_four (a := 0) free hu deg (by omega) rq
    (by omega) (by simpa only [Nat.zero_add] using wide.ge.trans' (Nat.le_succ r))
    (by simp only [Nat.zero_add]; omega)
  have sinkReach {x b} (near : NearSink D V W x b) (z : ℕ) (zn : z ∈ N) :
      ∃ n ≤ b+2, Walk D V x z n := by
    obtain ⟨v,vm,row,l,lt,xv⟩ := near
    obtain ⟨j,jl,vz⟩ := ExtOneRiseWide.wide_access free deg rq wv nv cw (by omega)
      (fun _ vc => Yc_closed vc) wc three vm row zn (ExtFlatTopTail.bfs_parent hu (by decide : 1 ≤ 2) zn)
    exact ⟨l+j,by omega,xv.append vz⟩
  obtain ⟨T,ta,tc,tre⟩ := terminal_sinks free hu rq (by omega) one (show r-s-1 ≤ r by omega)
  have fromA (x : ℕ) (xa : x ∈ A) (z : ℕ) (zn : z ∈ N) :
      ∃ n ≤ max (s+3) (r-s+2), Walk D V x z n := by
    by_cases few : (outN D A x).card ≤ s
    · have stay : outN D V x ⊆ outN D A x ∪ outN D W x := by
        intro y hy
        obtain ⟨j,jm,yj⟩ := bfs_step free hu 1 le_rfl (by omega) x xa y hy
        rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl
        · rw [bfs_zero,mem_singleton] at yj
          subst y
          exact (free u 2 (by decide) (by omega) ((bfs_depth 1 x xa).snoc hu (mem_outN.mp hy).2)).elim
        · exact mem_union_left _ (mem_outN.mpr ⟨yj,(mem_outN.mp hy).2⟩)
        · exact mem_union_right _ (mem_outN.mpr ⟨yj,(mem_outN.mp hy).2⟩)
      have cnt := (deg x (av xa)).trans ((card_le_card stay).trans (card_union_le _ _))
      obtain ⟨J,jc,sz,reach⟩ := target_growth free deg wv nv cw (by omega) three
        (fun _ vc => Yc_closed vc) zn (ExtFlatTopTail.bfs_parent hu (by decide : 1 ≤ 2) zn) (size.trans cap)
      have hit : ∃ t ∈ J, t ∈ outN D W x := by
        by_contra! miss
        have lim := card_le_card (union_subset (jc.trans cw) (show outN D W x ⊆ W from fun _ hy => (mem_outN.mp hy).1))
        rw [card_union_of_disjoint (disjoint_left.mpr miss),sz,wc] at lim
        omega
      obtain ⟨t,tj,xt⟩ := hit
      obtain ⟨n,nb,tz⟩ := reach t tj
      exact ⟨n+1,by omega,.step (wv (cw (jc tj))) (mem_outN.mp xt).2 tz⟩
    · by_cases xt : x ∈ T
      · obtain ⟨n,nb,road⟩ := sinkReach (tre x xt) z zn
        exact ⟨n,by omega,road⟩
      have hit : ∃ t ∈ T, t ∈ outN D A x := by
        by_contra! miss
        have both : T∪outN D A x ⊆ A.erase x := by
          intro y hy
          rcases mem_union.mp hy with yt | yo
          · exact mem_erase.mpr ⟨fun eq => xt (eq ▸ yt),ta yt⟩
          · apply mem_erase.mpr ⟨_,(mem_outN.mp yo).1⟩
            rintro rfl
            exact free y 1 (by decide) (by omega) (.step (av xa) (mem_outN.mp yo).2 (.refl _))
        have lim := card_le_card both
        rw [card_union_of_disjoint (disjoint_left.mpr miss),tc,card_erase_of_mem xa,ac] at lim
        omega
      obtain ⟨t,tm,xt⟩ := hit
      obtain ⟨n,nb,tz⟩ := sinkReach (tre t tm) z zn
      exact ⟨n+1,by omega,.step (av (ta tm)) (mem_outN.mp xt).2 tz⟩
  obtain ⟨P,pa,pc,pre⟩ := terminal_sinks free hu rq (by omega) one (show r-1 ≤ r by omega)
  have count {b c} (bW : b ∈ W) (cW : c ∈ W) (bc : b ≠ c) :
      (outN D A b).card+(outN D A c).card ≤ r+1 := by
    have overlap : (outN D A b ∩ outN D A c) ⊆ A \ P := by
      intro x hx
      obtain ⟨xb,xc⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨(mem_outN.mp xb).1,?_⟩
      intro xp
      obtain ⟨v,vm,row,n,nb,xv⟩ := pre x xp
      have miss {w} (ww : w ∈ W) (wx : D w x=true) : w ∉ outN D V v := by
        intro vw
        exact free x (n+2) (by omega) (by omega)
          ((xv.snoc (wv ww) (mem_outN.mp vw).2).snoc (av (mem_outN.mp xb).1) wx)
      have cnt := card_le_card (show outN D V v ⊆ (W.erase b).erase c from
        fun y hy => mem_erase.mpr ⟨fun eq => miss cW (mem_outN.mp xc).2 (eq ▸ hy),
          mem_erase.mpr ⟨fun eq => miss bW (mem_outN.mp xb).2 (eq ▸ hy),row hy⟩⟩)
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm bc,cW⟩),card_erase_of_mem bW,wc] at cnt
      have := deg v vm
      omega
    have o := card_le_card overlap
    rw [card_sdiff_of_subset pa,ac,pc] at o
    have uu := card_le_card (union_subset (show outN D A b ⊆ A from fun _ hx => (mem_outN.mp hx).1)
      (show outN D A c ⊆ A from fun _ hx => (mem_outN.mp hx).1))
    have := card_union_add_card_inter (outN D A b) (outN D A c)
    omega
  have single : B.card ≤ 1 := card_le_one_iff.mpr (by
    intro b c bb cb
    by_contra bc
    have := count (bw bb) (bw cb) bc
    have := (mem_filter.mp bb).2
    have := (mem_filter.mp cb).2
    omega)
  obtain ⟨J,ja,jc,jre⟩ := terminal_sinks free hu rq (by omega) one (show d ≤ r by omega)
  have fromB (b : ℕ) (bb : b ∈ B) (z : ℕ) (zn : z ∈ N) : ∃ n ≤ d+3, Walk D V b z n := by
    have hit : ∃ t ∈ J, t ∈ outN D A b := by
      by_contra! miss
      have le := card_le_card (union_subset ja (show outN D A b ⊆ A from fun _ hx => (mem_outN.mp hx).1))
      rw [card_union_of_disjoint (disjoint_left.mpr miss),jc,ac] at le
      have := (mem_filter.mp bb).2
      omega
    obtain ⟨t,tm,bt⟩ := hit
    obtain ⟨n,nb,tz⟩ := sinkReach (jre t tm) z zn
    exact ⟨n+1,by omega,.step (av (ja tm)) (mem_outN.mp bt).2 tz⟩
  have blind {j v} (j3 : 3 ≤ j) (jk : j ≤ k+1) (vm : v ∈ bfs D V u j) :
      ∀ x ∈ K, D v x ≠ true := by
    intro x hx vx
    have ancestor (j : ℕ) (j3 : 3 ≤ j) : ∀ v ∈ bfs D V u j, ∃ z ∈ N, Walk D V z v (j-3) := by
      induction j, j3 using Nat.le_induction with
      | base => exact fun v hv => ⟨v,hv,.refl _⟩
      | succ i hi ih =>
        intro v hv
        obtain ⟨t,tm,edge⟩ := ExtFlatTopTail.bfs_parent hu (by omega) hv
        obtain ⟨z,zn,road⟩ := ih t tm
        exact ⟨z,zn,by simpa only [show i+1-3=i-3+1 by omega] using road.snoc (bfs_sub hu _ hv) edge⟩
    obtain ⟨z,zn,road⟩ := ancestor j j3 v vm
    rcases mem_union.mp hx with xa | xb
    · obtain ⟨l,lt,xz⟩ := fromA x xa z zn
      exact free x _ (by omega) (by omega) ((xz.append road).snoc (av xa) vx)
    · obtain ⟨l,lt,xz⟩ := fromB x xb z zn
      exact free x _ (by omega) (by omega) ((xz.append road).snoc (wv (bw xb)) vx)
  have ku : K ⊆ puncture D V u k := by
    intro x hx
    rcases mem_union.mp hx with xa | xw
    · exact mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,xa⟩
    · exact mem_biUnion.mpr ⟨2,mem_Icc.mpr ⟨by decide,by omega⟩,bw xw⟩
  have enough : r ≤ K.card := ac ▸ card_le_card (show A ⊆ K from subset_union_left)
  apply ExtOneRiseGap.retained_row_floor (H := K) free hu deg (by omega) _ d1 h1 ku rfl
    (fun _ lo hi _ vm => blind (by omega) hi vm) ns hs fit ch
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.sub_le_sub_left enough _) _) _).trans bill)
  intro j j1 jk v vm keep
  rcases (show j=1 ∨ j=2 ∨ 3 ≤ j by omega) with rfl | rfl | j3
  · exact (keep (mem_union_left _ vm)).elim
  · have cuts : (outN D K v).card ≤ (outN D A v).card+B.card := by
      apply (card_le_card ?_).trans (card_union_le (outN D A v) B)
      intro y hy
      rcases mem_union.mp (mem_outN.mp hy).1 with ya | yb
      · exact mem_union_left _ (mem_outN.mpr ⟨ya,(mem_outN.mp hy).2⟩)
      · exact mem_union_right _ yb
    have vb : v ∉ B := fun t => keep (mem_union_right _ t)
    by_cases has : B.Nonempty
    · obtain ⟨b,bb⟩ := has
      have h := count (bw bb) vm (fun eq => vb (eq ▸ bb))
      have := (mem_filter.mp bb).2
      omega
    · have small : (outN D A v).card ≤ r-d := by
        by_contra! big
        exact vb (mem_filter.mpr ⟨vm,big⟩)
      have size := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp has)
      omega
  · have eq : outN D K v=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
      blind j3 (by omega) vm x (mem_outN.mp hx).1 (mem_outN.mp hx).2)
    rw [eq,card_empty]
    omega

#print axioms target_growth
#print axioms full_first_discount
private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  11 ≤ r ∧ r ≤ q ∧ w 1=r ∧ w 2=r+1 ∧ w 3 ≤ r ∧ ∃ k ∈ Ico 3 ws.length,
    let s := (r-1)/2
    s+2 ≤ r-3 ∧ s+3+k ≤ q+1 ∧ r-s+2+k ≤ q+1 ∧
    w (k+1) ≤ q ∧ w (k+2)<r ∧ ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧ 2*d+1 ≤ r ∧ d+k+2 ≤ q ∧
    let h := max 1 (w (k+1)+d-r)
    let e := r-1-w (k+2)
    h ≤ w (k+1) ∧ (∑ i ∈ Icc 1 k, w i)-r+h+h*(d-(e+1)) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def fullPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem fullPat_sound (q r : ℕ) : SoundX q r (fullPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r11,rq,one,two,three,k,km,capS,lowBudget,highBudget,top,short,d,dm,window,half,dBudget,hs,bill⟩ := of_decide_eq_true hit
  obtain ⟨k2,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  change (∑ i ∈ Icc 1 k, w i)-r+h+h*(d-(e+1)) ≤ q*d at bill
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) :
      (bfs D V u i).card=w i := by
    have inside : i-1 < ws.length := by omega
    have row := observed (i-1) inside
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [w,width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside]
  have upper {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length+1) :
      (bfs D V u i).card ≤ w i := by
    by_cases full : i ≤ ws.length
    · exact (exactWidth i1 full).le
    have eq : i=ws.length+1 := by omega
    subst i
    simpa [bfs_pos (Nat.succ_ne_zero _),w,width,slot,List.getD_eq_default] using bound
  have order : (puncture D V u k).card=∑ i ∈ Icc 1 k, w i := by
    rw [puncture_card]
    exact sum_congr rfl (fun i hi => exactWidth (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (by omega)))
  rw [←order] at bill
  have t := exactWidth (i := k+1) (by omega) (by omega)
  have pay := full_first_discount (s := (r-1)/2) (d := d) (h := h) (e := e)
    free hu deg r11 rq k2 half capS lowBudget highBudget dBudget (by omega) (le_max_left _ _)
    ((exactWidth le_rfl (by omega)).trans one) ((exactWidth (by decide) (by omega)).trans two)
    ((exactWidth (by decide) (by omega)).le.trans three)
    (t.le.trans top) (hs.trans t.ge) (by dsimp [h]; omega)
    (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) window) bill
  have next := upper (i := k+2) (by omega) (by omega)
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

#print axioms fullPat_sound
example : fullPat 13 13 [13,14,13,13,13,12] 11 = true := by decide
example : ExtNextReturnCycle.cyclePat 13 13 [13,14,14,13,13,11] 11 = true := by decide
end LeanCH.BR.ExtSeventhWide
