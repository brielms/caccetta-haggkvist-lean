import checkpoints.laws_external_20261130.results.ext_one_rise_gap_pattern

namespace LeanCH.BR.ExtNextReturnCycle
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6
open ShapeClimbDead ShapeClimbX

/-- A spanning shortest cycle with at most one missing successor per row
has two consecutive rows covering the entire successor. Select any p
consecutive predecessors of their first row. -/
theorem cyclic_cover {D : CH.Digraph} {V C W N : Finset ℕ} {q r p : ℕ}
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (q2 : 2 ≤ q)
    (wv : W ⊆ V) (nv : N ⊆ V) (cw : C ⊆ W) (wc : W.card = q + 1) (np : N.card ≤ r)
    (closed : ∀ v ∈ C, outN D V v ⊆ C ∪ N) (parents : ∀ z ∈ N, ∃ v ∈ W, D v z = true)
    (cyc : ¬QFree D C W.card) (pw : p ≤ W.card) :
    ∃ H ⊆ W, H.card=p ∧ ∀ x ∈ H, ∀ z ∈ N, ∃ n ≤ p+1, Walk D V x z n := by
  classical
  have cv := cw.trans wv
  obtain ⟨c,g,g1,lg,road⟩ : ∃ c g, 1 ≤ g ∧ g ≤ W.card ∧ Walk D C c c g := by
    by_contra no
    push Not at no
    exact cyc (fun c g g1 lim => no c g g1 lim)
  have gsize : g=W.card := by
    by_contra bad
    exact free c g g1 (by omega) (road.mono cv)
  have minimal : ∀ v n, 1 ≤ n → n < g → ¬Walk D C v v n :=
    fun v n n1 ng path => free v n n1 (by omega) (path.mono cv)
  obtain ⟨F,_,per,arc⟩ := periodic_of_closed (by omega) road
  have fc (i : ℕ) : F i ∈ C := by
    have hh := (arc (i+g-1)).1
    rwa [show i+g-1+1=i+g by omega,per] at hh
  have fill : (range g).image F=W := eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact cw (fc i))
    (by rw [cycle_card arc minimal per (by omega),gsize])
  have index (v : ℕ) (vm : v ∈ W) : ∃ i, i<g ∧ F i=v := by
    rw [←fill] at vm
    obtain ⟨i,im,eq⟩ := mem_image.mp vm
    exact ⟨i,mem_range.mp im,eq⟩
  have sparse (v : ℕ) (vm : v ∈ W) : (N.filter (fun z => D v z ≠ true)).card ≤ 1 := by
    obtain ⟨i,ig,rfl⟩ := index v vm
    let B := N.filter (fun z => D (F i) z=true)
    have contain : outN D V (F i) ⊆ insert (F (i+1)) B := by
      intro z hz
      rcases mem_union.mp (closed (F i) (fc i) hz) with zc | zn
      · obtain ⟨j,lo,hi,eq⟩ := F_reach arc minimal per ig (index z (cw zc))
          (.step zc (mem_outN.mp hz).2 (.refl _)) (by decide : 1 ≤ 1)
        obtain rfl : j=1 := by omega
        exact mem_insert.mpr (Or.inl eq.symm)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨zn,(mem_outN.mp hz).2⟩)
    have cap := (deg _ (wv vm)).trans ((card_le_card contain).trans (card_insert_le _ _))
    have split : B.card+(N.filter (fun z => D (F i) z ≠ true)).card=N.card := card_filter_add_card_filter_not _
    omega
  have pair : ∃ i, ∀ z ∈ N, D (F i) z=true ∨ D (F (i+1)) z=true := by
    by_contra! bad
    obtain ⟨z,zn,miss,_⟩ := bad 0
    have persist (i : ℕ) : D (F i) z ≠ true := by
      induction i with
      | zero => exact miss
      | succ i ih =>
        obtain ⟨y,yn,old,next⟩ := bad i
        have uniq := card_le_one.mp (sparse _ (cw (fc i))) y (mem_filter.mpr ⟨yn,old⟩)
          z (mem_filter.mpr ⟨zn,ih⟩)
        exact uniq ▸ next
    obtain ⟨w,ww,wz⟩ := parents z zn
    obtain ⟨i,_,rfl⟩ := index w ww
    exact persist i wz
  obtain ⟨i,cover⟩ := pair
  let H := (range p).image (fun j => F (i+g-j))
  have value : H.card=p := by
    change ((range p).image (fun j => F (i+g-j))).card=p
    rw [card_image_of_injOn,card_range]
    intro a ha b hb eq
    obtain al := mem_range.mp ha
    obtain bl := mem_range.mp hb
    change F (i+g-a)=F (i+g-b) at eq
    rcases lt_trichotomy a b with lt | hit | gt
    · exact (F_inj arc minimal (by omega : i+g-b < i+g-a) (by omega) eq.symm).elim
    · exact hit
    · exact (F_inj arc minimal (by omega : i+g-a < i+g-b) (by omega) eq).elim
  refine ⟨H,fun x hx => by obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact cw (fc _),value,?_⟩
  intro x hx z zn
  obtain ⟨j,jm,rfl⟩ := mem_image.mp hx
  have lim := mem_range.mp jm
  have road := (F_walk arc (i+g-j) j).mono cv
  rw [show i+g-j+j=i+g by omega,per] at road
  rcases cover z zn with e | e
  · exact ⟨j+1,by omega,road.snoc (nv zn) e⟩
  · exact ⟨j+2,by omega,(road.snoc (cv (fc _)) (arc i).2).snoc (nv zn) e⟩
/-- Both acyclic and cyclic closed cores of a q+1 shell yield a protected
set at the stated depths when the subsequent shell has width at most r. -/
theorem cyclic_core_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r5 : 5 ≤ r) (rq : r ≤ q) (ak : a + 3 ≤ k) (kq : k + 2 ≤ q)
    (wide : (bfs D V u (a + 2)).card = q + 1) (next : (bfs D V u (a + 3)).card ≤ r)
    (firstBill : (puncture D V u (a + 1)).card + ((bfs D V u (a + 2)).card + 4 - r) * 4 ≤ q * 4)
    (pd : p + d ≤ r) (ps : p ≤ r - 3) (range : p + (k - (a + 2)) + 2 ≤ q) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let W := bfs D V u (a+2)
  let N := bfs D V u (a+3)
  let C := Yc D V (bfs D V u) (a+2)
  by_cases ac : QFree D C W.card
  · exact ExtOneRiseCore.core_discount free hu deg r5 rq ak kq (by omega) next firstBill pd
      (by omega) d1 h1 (Or.inl ⟨ps,ac⟩) ns hs fit ch bill
  have cw : C ⊆ W := sdiff_subset
  have wv : W ⊆ V := bfs_sub hu _
  have nv : N ⊆ V := bfs_sub hu _
  have sz : W.card=q+1 := wide
  obtain ⟨H,hw,hc,reach⟩ := cyclic_cover free deg (by omega) wv nv cw sz next
    (fun _ vc => Yc_closed vc) (fun _ zn => ExtFlatTopTail.bfs_parent hu (by omega) zn) ac
    (show p ≤ W.card by omega)
  apply ExtFirstShellDiscount.shielded_floor (H := H) free hu deg kq (by omega) d1 h1
    (fun x hx => mem_biUnion.mpr ⟨a+2,mem_Icc.mpr ⟨by omega,by omega⟩,hw hx⟩) hc _ ns hs fit ch bill
  intro j jk js v vm x xh vx
  have anc (i : ℕ) (il : a+3 ≤ i) : ∀ v ∈ bfs D V u i, ∃ z ∈ N, Walk D V z v (i-(a+3)) := by
    induction i, il using Nat.le_induction with
    | base => exact fun v vv => ⟨v,vv,by simpa using (Walk.refl (D := D) (W := V) v)⟩
    | succ i hi ih =>
      intro v vv
      obtain ⟨t,tm,tv⟩ := ExtFlatTopTail.bfs_parent hu (by omega) vv
      obtain ⟨z,zn,road⟩ := ih t tm
      exact ⟨z,zn,by simpa only [show i+1-(a+3)=i-(a+3)+1 by omega] using road.snoc (bfs_sub hu _ vv) tv⟩
  obtain ⟨z,zn,road⟩ := anc j (by omega) v vm
  obtain ⟨n,nb,xz⟩ := reach x xh z zn
  exact free x _ (by omega) (by omega) ((xz.append road).snoc (wv (hw xh)) vx)

#print axioms cyclic_cover
#print axioms cyclic_core_floor
private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)
private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  5 ≤ r ∧ r ≤ q ∧ ∃ k ∈ Ico 3 ws.length, k+2 ≤ q ∧ w (k+1) ≤ q ∧ w (k+2)<r ∧
    ∃ a ∈ range k, a+3 ≤ k ∧ w (a+2)=q+1 ∧ w (a+3) ≤ r ∧
      (∑ i ∈ Icc 1 (a+1), w i)+(w (a+2)+4-r)*4 ≤ q*4 ∧
      ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
        let p := min (r-d) (min (r-3) (q-2-(k-(a+2))))
        let h := max 1 (w (k+1)+d-r)
        let e := r-1-w (k+2)
        h ≤ w (k+1) ∧ (∑ i ∈ Icc 1 k, w i)-p+h+h*(d-(e+1)) ≤ q*d
private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits; infer_instance
def cyclePat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem cyclePat_sound (q r : ℕ) : SoundX q r (cyclePat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨r5,rq,k,km,kq,top,short,a,_,ak,wide,next,firstBill,d,dm,win,hs,bill⟩ := of_decide_eq_true hit
  obtain ⟨k3,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let p := min (r-d) (min (r-3) (q-2-(k-(a+2))))
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  change (∑ i ∈ Icc 1 k, w i)-p+h+h*(d-(e+1)) ≤ q*d at bill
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
  have order {i : ℕ} (il : i ≤ k) : (puncture D V u i).card=∑ j ∈ Icc 1 i, w j := by
    rw [puncture_card]
    exact sum_congr rfl (fun j hj => exactWidth (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans (by omega)))
  have topEq := exactWidth (i := k+1) (by omega) (by omega)
  have cw := exactWidth (i := a+2) (by omega) (by omega)
  have cn := exactWidth (i := a+3) (by omega) (by omega)
  rw [←order le_rfl] at bill
  have pay := cyclic_core_floor (p := p) (h := h) (e := e) free hu deg r5 rq ak kq
    (cw.trans wide) (cn.le.trans next) (by rw [order (by omega),cw]; exact firstBill)
    (by dsimp [p]; omega) (by dsimp [p]; omega) (by dsimp [p]; omega) (by omega) (le_max_left _ _)
    (topEq.le.trans top) (hs.trans topEq.ge) (by dsimp [h]; omega)
    (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) win) bill
  have finalWidth := upper (i := k+2) (by omega) (by omega)
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

#print axioms cyclePat_sound
example : cyclePat 14 14 [14,15,15,14,14,12] 12 = true := by decide
end LeanCH.BR.ExtNextReturnCycle
