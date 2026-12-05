import checkpoints.laws_external_20261130.results.ext_one_rise_gap
import checkpoints.laws_external_20261130.results.ext_wide_top_core

namespace LeanCH.BR.ExtOneRiseWide
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6
open ShapeClimbDead ShapeClimbX

/-- A first-shell sink hits all but one member of the wide shell.
If the missed vertex is the only parent of a target, a sink of the
core with that parent erased must hit either the parent or the target. -/
theorem wide_access {D : CH.Digraph} {V W N Y : Finset ℕ} {q r s z : ℕ}
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (wv : W ⊆ V) (nv : N ⊆ V) (yw : Y ⊆ W) (yc : 2 ≤ Y.card)
    (rows : ∀ v ∈ Y, outN D V v ⊆ Y ∪ N) (wc : W.card = r + 1) (nc : N.card ≤ r)
    (sv : s ∈ V) (pure : outN D V s ⊆ W) (zn : z ∈ N) (parent : ∃ w ∈ W, D w z = true) :
    ∃ n ≤ 3, Walk D V s z n := by
  classical
  obtain ⟨w,ww,wz⟩ := parent
  by_cases seen : w ∈ outN D V s
  · exact ⟨2,by decide,.step (wv ww) (mem_outN.mp seen).2 (.step (nv zn) wz (.refl _))⟩
  have all : outN D V s=W.erase w := eq_of_subset_of_card_le (fun x hx =>
    mem_erase.mpr ⟨fun eq => seen (eq ▸ hx),pure hx⟩) (by rw [card_erase_of_mem ww,wc]; exact deg s sv)
  let C := Y.erase w
  have cw : C ⊆ W.erase w := erase_subset_erase _ yw
  have cv : C ⊆ V := (erase_subset _ _).trans (yw.trans wv)
  have csize := card_le_card cw
  rw [card_erase_of_mem ww,wc] at csize
  have cp : C.Nonempty := card_pos.mp (by
    have := card_le_card (show Y ⊆ insert w C from fun x hx => by
      by_cases eq : x=w
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨eq,hx⟩))
    have := card_insert_le w C
    omega)
  obtain ⟨t,ht,sink⟩ := exists_sink (free.mono_set cv) cp (by omega)
  have tv := cv ht
  have st := (mem_outN.mp (show t ∈ outN D V s from all.symm ▸ cw ht)).2
  by_cases tz : D t z=true
  · exact ⟨2,by decide,.step tv st (.step (nv zn) tz (.refl _))⟩
  have tw : D t w=true := by
    by_contra no
    have cover : outN D V t ⊆ N.erase z := by
      intro v hm
      rcases mem_union.mp (rows t (mem_erase.mp ht).2 hm) with yy | nn
      · by_cases eq : v=w
        · exact (no (eq ▸ (mem_outN.mp hm).2)).elim
        · exact (sink v (mem_erase.mpr ⟨eq,yy⟩) (mem_outN.mp hm).2).elim
      · exact mem_erase.mpr ⟨fun eq => tz (eq ▸ (mem_outN.mp hm).2),nn⟩
    have cnt := (deg t tv).trans (card_le_card cover)
    rw [card_erase_of_mem zn] at cnt
    have := card_pos.mpr (show N.Nonempty from ⟨z,zn⟩)
    omega
  exact ⟨3,by decide,.step tv st (.step (wv ww) tw (.step (nv zn) wz (.refl _)))⟩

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

/-- Prune all first-shell vertices close to a sink and the possible unique
second-shell vertex that loses too many heads in that pruning. -/
theorem wide_discount {D : CH.Digraph} {V : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (rq : r ≤ q) (k3 : 3 ≤ k) (pRoom : p ≤ r) (half : 2 * d ≤ r)
    (pBudget : p + k + 1 ≤ q) (dBudget : d + k + 2 ≤ q) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (one : (bfs D V u 1).card = r) (wide : (bfs D V u 2).card = r + 1)
    (three : (bfs D V u 3).card ≤ r) (ns : (bfs D V u (k + 1)).card ≤ q)
    (hs : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let A := bfs D V u 1
  let W := bfs D V u 2
  let N := bfs D V u 3
  let m := max p (d+1)
  let H := A.filter (fun x => NearSink D V W x m)
  let B := W.filter (fun v => r-d < (outN D H v).card)
  let K := H ∪ B
  have av : A ⊆ V := bfs_sub hu 1
  have wv : W ⊆ V := bfs_sub hu 2
  have nv : N ⊆ V := bfs_sub hu 3
  have ha : H ⊆ A := filter_subset _ _
  have bw : B ⊆ W := filter_subset _ _
  have ad : A.card=r := one
  have wd : W.card=r+1 := wide
  have hsize := (card_le_card ha).trans ad.le
  obtain ⟨P,pa,pc,pre⟩ := terminal_sinks free hu rq (by omega) one pRoom
  obtain ⟨T,ta,tc,tre⟩ := terminal_sinks free hu rq (by omega) one (show d ≤ r by omega)
  have enough : p ≤ K.card := pc ▸ card_le_card (show P ⊆ K from fun x hx => by
    obtain ⟨s,sv,row,n,nt,road⟩ := pre x hx
    exact mem_union_left _ (mem_filter.mpr ⟨pa hx,s,sv,row,n,nt.trans_le (le_max_left _ _),road⟩))
  have share {X : Finset ℕ} (xa : X ⊆ A) (large : r-d<X.card) : ∃ t ∈ T, t ∈ X := by
    by_contra! miss
    have cnt := card_le_card (union_subset ta xa)
    rw [card_union_of_disjoint (disjoint_left.mpr miss),tc,ad] at cnt
    omega
  have firstLoss {x} (xa : x ∈ A) (keep : x ∉ H) : (outN D A x).card+1 ≤ r-d := by
    by_contra! big
    have ht : ∃ t ∈ T, t ∈ outN D A x := by
      by_contra! miss
      by_cases xt : x ∈ T
      · obtain ⟨s,sv,row,n,nt,road⟩ := tre x xt
        exact keep (mem_filter.mpr ⟨xa,s,sv,row,n,by dsimp [m]; omega,road⟩)
      have incl : T ∪ outN D A x ⊆ A.erase x := by
        intro y hy
        rcases mem_union.mp hy with yt | yo
        · exact mem_erase.mpr ⟨fun eq => xt (eq ▸ yt),ta yt⟩
        · apply mem_erase.mpr ⟨_,(mem_outN.mp yo).1⟩
          rintro rfl
          exact free y 1 (by decide) (by omega) (.step (av xa) (mem_outN.mp yo).2 (.refl _))
      have cnt := card_le_card incl
      rw [card_union_of_disjoint (disjoint_left.mpr miss),card_erase_of_mem xa,tc,ad] at cnt
      omega
    obtain ⟨t,tm,yo⟩ := ht
    obtain ⟨s,sv,row,n,nt,road⟩ := tre t tm
    exact keep (mem_filter.mpr ⟨xa,s,sv,row,n+1,by dsimp [m]; omega,
      .step (av (ta tm)) (mem_outN.mp yo).2 road⟩)
  have apart {b c} (bw' : b ∈ W) (cw : c ∈ W) (bc : b ≠ c) : Disjoint (outN D H b) (outN D H c) := by
    apply disjoint_left.mpr
    intro x xb xc
    obtain ⟨s,sv,row,n,nt,road⟩ := (mem_filter.mp (mem_outN.mp xb).1).2
    have miss {z} (zw : z ∈ W) (zx : D z x=true) : z ∉ outN D V s := by
      intro sz
      exact free x (n+2) (by omega) (by dsimp [m] at nt; omega)
        ((road.snoc (wv zw) (mem_outN.mp sz).2).snoc (av (ha (mem_outN.mp xb).1)) zx)
    have cnt := card_le_card (show outN D V s ⊆ (W.erase b).erase c from
      fun y hy => mem_erase.mpr ⟨fun eq => miss cw (mem_outN.mp xc).2 (eq ▸ hy),
        mem_erase.mpr ⟨fun eq => miss bw' (mem_outN.mp xb).2 (eq ▸ hy),row hy⟩⟩)
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm bc,cw⟩),card_erase_of_mem bw',wd] at cnt
    have := deg s sv
    omega
  have count {b c} (bW : b ∈ W) (cW : c ∈ W) (bc : b ≠ c) :
      (outN D H b).card+(outN D H c).card ≤ r := by
    rw [←card_union_of_disjoint (apart bW cW bc)]
    apply (card_le_card (show outN D H b ∪ outN D H c ⊆ H from union_subset
      (fun _ hx => (mem_outN.mp hx).1) (fun _ hx => (mem_outN.mp hx).1))).trans hsize
  have single : B.card ≤ 1 := card_le_one_iff.mpr (by
    intro b c bb cb
    by_contra bc
    have h := count (bw bb) (bw cb) bc
    have := (mem_filter.mp bb).2
    have := (mem_filter.mp cb).2
    omega)
  have access {x b} (xr : NearSink D V W x b) (z : ℕ) (zn : z ∈ N) :
      ∃ n ≤ b+2, Walk D V x z n := by
    obtain ⟨s,sv,row,n,nb,road⟩ := xr
    have ys : Yc D V (bfs D V u) 2 ⊆ W := sdiff_subset
    have cap := ExtWideTopCore.second_wide_core_four free hu deg r11 rq one wide
    obtain ⟨l,lt,w⟩ := wide_access free deg rq wv nv ys (by omega)
      (fun _ hi => Yc_closed hi) wide three sv row zn (ExtFlatTopTail.bfs_parent hu (by decide : 1 ≤ 2) zn)
    exact ⟨n+l,by omega,road.append w⟩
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
    rcases mem_union.mp hx with xh | xb
    · obtain ⟨l,lt,w⟩ := access (mem_filter.mp xh).2 z zn
      exact free x _ (by omega) (by dsimp [m] at lt; omega)
        ((w.append road).snoc (av (ha xh)) vx)
    · obtain ⟨t,tm,to'⟩ := share (show outN D H x ⊆ A from fun _ h => ha (mem_outN.mp h).1)
        (mem_filter.mp xb).2
      obtain ⟨l,lt,w⟩ := access (tre t tm) z zn
      have xz : Walk D V x z (l+1) := .step (av (ta tm)) (mem_outN.mp to').2 w
      exact free x _ (by omega) (by omega) ((xz.append road).snoc (wv (bw xb)) vx)
  have ku : K ⊆ puncture D V u k := by
    intro x hx
    rcases mem_union.mp hx with xa | xw
    · exact mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,ha xa⟩
    · exact mem_biUnion.mpr ⟨2,mem_Icc.mpr ⟨by decide,by omega⟩,bw xw⟩
  apply ExtOneRiseGap.retained_row_floor (H := K) free hu deg (by omega) _ d1 h1 ku rfl
    (fun _ lo hi _ vm => blind (by omega) hi vm) ns hs fit ch
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.sub_le_sub_left enough _) _) _).trans bill)
  intro j j1 jk v vm keep
  have cuts : (outN D K v).card ≤ (outN D H v).card+B.card := by
    apply (card_le_card ?_).trans (card_union_le (outN D H v) B)
    intro y hy
    rcases mem_union.mp (mem_outN.mp hy).1 with yh | yb
    · exact mem_union_left _ (mem_outN.mpr ⟨yh,(mem_outN.mp hy).2⟩)
    · exact mem_union_right _ yb
  rcases (show j=1 ∨ j=2 ∨ 3 ≤ j by omega) with rfl | rfl | j3
  · have loss := firstLoss vm (fun vh => keep (mem_union_left _ vh))
    have le := card_le_card (show outN D H v ⊆ outN D A v from
      fun _ hy => mem_outN.mpr ⟨ha (mem_outN.mp hy).1,(mem_outN.mp hy).2⟩)
    omega
  · have vb : v ∉ B := fun t => keep (mem_union_right _ t)
    by_cases has : B.Nonempty
    · obtain ⟨b,bb⟩ := has
      have h := count (bw bb) vm (fun eq => vb (eq ▸ bb))
      have := (mem_filter.mp bb).2
      omega
    · have small : (outN D H v).card ≤ r-d := by
        by_contra! big
        exact vb (mem_filter.mpr ⟨vm,big⟩)
      have size := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp has)
      omega
  · have eq : outN D K v=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
      blind j3 (by omega) vm x (mem_outN.mp hx).1 (mem_outN.mp hx).2)
    rw [eq,card_empty]
    omega

#print axioms wide_access
#print axioms wide_discount
private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  11 ≤ r ∧ r ≤ q ∧ w 1=r ∧ w 2=r+1 ∧ w 3 ≤ r ∧ ∃ k ∈ Ico 3 ws.length,
    w (k+1) ≤ q ∧ w (k+2)<r ∧ ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧ 2*d ≤ r ∧ d+k+2 ≤ q ∧
    let h := max 1 (w (k+1)+d-r)
    let e := r-1-w (k+2)
    h ≤ w (k+1) ∧ (∑ i ∈ Icc 1 k, w i)-min r (q-k-1)+h+h*(d-(e+1)) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def widePat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem widePat_sound (q r : ℕ) : SoundX q r (widePat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r11,rq,one,two,three,k,km,top,short,d,dm,window,half,dBudget,hs,bill⟩ := of_decide_eq_true hit
  obtain ⟨k2,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  change (∑ i ∈ Icc 1 k, w i)-min r (q-k-1)+h+h*(d-(e+1)) ≤ q*d at bill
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
  have pay := wide_discount (p := min r (q-k-1)) (d := d) (h := h) (e := e)
    free hu deg r11 rq k2 (min_le_left _ _) half (by omega) dBudget (by omega) (le_max_left _ _)
    ((exactWidth le_rfl (by omega)).trans one) ((exactWidth (by decide) (by omega)).trans two)
    ((exactWidth (by decide) (by omega)).le.trans three)
    (t.le.trans top) (hs.trans t.ge) (by dsimp [h]; omega)
    (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) window) bill
  have next := upper (i := k+2) (by omega) (by omega)
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

#print axioms widePat_sound
example : widePat 12 12 [12,13,12,12,12] 10 = true := by decide
example : widePat 12 12 [12,13,12,13,10] 11 = true := by decide
example : widePat 12 12 [12,13,12,13,11] 10 = true := by decide
end LeanCH.BR.ExtOneRiseWide
