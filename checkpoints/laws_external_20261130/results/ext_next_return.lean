import checkpoints.laws_external_20261130.results.ext_one_rise_gap_core
import checkpoints.laws_external_20261130.results.ext_two_unit_frontier

namespace LeanCH.BR.ExtNextReturn
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6
open ShapeClimbDead ShapeClimbX

/-- Apply deficiency completion to arbitrary retained positive rows of the top shell. -/
theorem cut_cost {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q)
    (rowLoss : ∀ j, 1 ≤ j → j < k → ∀ v ∈ bfs D V u j, v ∉ H → d + (outN D H v).card ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (hu' : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true)
    (S : Finset ℕ) (sn : S ⊆ bfs D V u (k + 1)) (sc : S.card = h)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (posS : ∀ z ∈ S, 1 ≤ (outN D ((puncture D V u k \ H) ∪ S) z).card) :
    q*d < (puncture D V u k).card-p+h+∑ z ∈ S, (d-(outN D ((puncture D V u k \ H)∪S) z).card) := by
  classical
  let L := bfs D V u
  let U := puncture D V u k
  let N := L (k+1)
  let T := L (k+2)
  have loc {v} (vm : v ∈ U) : ∃ j, 1 ≤ j ∧ j ≤ k ∧ v ∈ L j := by
    obtain ⟨j,jm,vj⟩ := mem_biUnion.mp vm
    exact ⟨j,(mem_Icc.mp jm).1,(mem_Icc.mp jm).2,vj⟩
  have put {j v} (j1 : 1 ≤ j) (jk : j ≤ k) (vj : v ∈ L j) : v ∈ U :=
    mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,jk⟩,vj⟩
  have uv : U ⊆ V := by
    intro v vm; obtain ⟨j,_,_,vj⟩ := loc vm; exact bfs_sub hu j vj
  have dis : Disjoint U N := by
    apply disjoint_left.mpr
    intro x xu xn
    obtain ⟨j,_,jk,xj⟩ := loc xu
    exact disjoint_left.mp (bfs_disj j (k+1) (by omega)) xj xn
  let R := U \ H
  let Z := R ∪ S
  have rv : R ⊆ V := sdiff_subset.trans uv
  have sv : S ⊆ V := sn.trans (bfs_sub hu _)
  have zv : Z ⊆ V := union_subset rv sv
  have sep : Disjoint R S := (dis.mono_left sdiff_subset).mono_right sn
  have bound {v} (X : Finset ℕ) (vm : v ∈ V) (inc : outN D V v ⊆ Z ∪ X) :
      r ≤ (outN D Z v).card+X.card := by
    have split : outN D V v ⊆ outN D Z v ∪ X := by
      intro x xo
      rcases mem_union.mp (inc xo) with xz | xx
      · exact mem_union_left _ (mem_outN.mpr ⟨xz,(mem_outN.mp xo).2⟩)
      · exact mem_union_right _ xx
    exact (deg v vm).trans ((card_le_card split).trans (card_union_le _ _))
  have core (v : ℕ) (vr : v ∈ R) : d ≤ (outN D Z v).card := by
    have vu := (mem_sdiff.mp vr).1
    obtain ⟨j,j1,jk,vj⟩ := loc vu
    by_cases early : j<k
    · have le := bound (outN D H v) (rv vr) (by
        intro x xo
        have vpre : v ∈ puncture D V u j := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,le_rfl⟩,vj⟩
        obtain ⟨n,nm,xn⟩ := mem_biUnion.mp (puncture_step (k := j) free hu (by omega) vpre xo)
        obtain ⟨nl,nh⟩ := mem_Icc.mp nm
        by_cases xh : x ∈ H
        · exact mem_union_right _ (mem_outN.mpr ⟨xh,(mem_outN.mp xo).2⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨put nl (by omega) xn,xh⟩)))
      have loss := rowLoss j j1 early v vj (mem_sdiff.mp vr).2
      omega
    · have le := bound (N \ S) (rv vr) (by
        intro x xo
        have xh : x ∉ H := fun hx => blind j (by omega) (by omega) v vj x hx (mem_outN.mp xo).2
        have old := puncture_step (k := k) free hu (by omega) vu xo
        rw [puncture_succ] at old
        rcases mem_union.mp old with xu | xn
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨xu,xh⟩))
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_union_right _ xs)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨xn,xs⟩))
      have cut : (N \ S).card+S.card=N.card := card_sdiff_add_card_eq_card sn
      change N.card+d ≤ r+h at fit
      omega
  have pos : ∀ v ∈ Z, 1 ≤ (outN D Z v).card := by
    intro v vz
    rcases mem_union.mp vz with vr | vs
    · exact d1.trans (core v vr)
    · exact posS v vs
  have ne := (card_pos.mp (by omega : 0<S.card)).mono (show S ⊆ Z from subset_union_right)
  have lb := BRsGen.deficiency_bound_of_size (d := d) (n := q*d+1)
    (fun F A hf hm hn => ch F A hn hm hf) (free.mono_set zv) pos ne
  have zero : ∑ v ∈ R, (d-(outN D Z v).card)=0 :=
    sum_eq_zero (fun v vr => Nat.sub_eq_zero_of_le (core v vr))
  change q*d+1 ≤ (R ∪ S).card+∑ v ∈ R ∪ S, (d-(outN D Z v).card) at lb
  rw [card_union_of_disjoint sep,sum_union sep,zero,zero_add,sc] at lb
  have red : R.card=U.card-p := by rw [show R=U \ H from rfl,card_sdiff_of_subset hu',hc]
  change q*d<U.card-p+h+∑ z ∈ S, (d-(outN D Z z).card)
  omega

/-- A protected prefix discount with a top as large as 2q. Its crossing
out-arcs charge the excess of the top above q once over the entire cut. -/
theorem cheap_floor {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (pd : p + d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h) (e1 : 1 ≤ e)
    (inc : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true)
    (ns : (bfs D V u (k + 1)).card ≤ 2 * q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  by_contra! short
  let U := puncture D V u k
  let N := bfs D V u (k+1)
  let T := bfs D V u (k+2)
  have nv : N ⊆ V := bfs_sub hu _
  obtain ⟨S,sn,sc,one,total⟩ := ExtWideSegment.cheap_segment (by omega) (free.mono_set nv) ns h hs
  let Z := (U \ H) ∪ S
  have keep (z : ℕ) (zs : z ∈ S) : e+1 ≤ (outN D Z z).card+(outN D (N \ S) z).card := by
    have cover : outN D V z ⊆ (outN D Z z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      have zm : z ∈ puncture D V u (k+1) := by rw [puncture_succ]; exact mem_union_right _ (sn zs)
      have old := puncture_step free hu kq zm hx
      rw [puncture_succ (k := k+1),puncture_succ (k := k)] at old
      rcases mem_union.mp old with past | fresh
      · apply mem_union_left
        rcases mem_union.mp past with xu | xn
        · have xh : x ∉ H := fun hh => blind (k+1) (by omega) le_rfl z (sn zs) x hh (mem_outN.mp hx).2
          exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨xu,xh⟩),(mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs,(mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xn,xs⟩,(mem_outN.mp hx).2⟩)
      · exact mem_union_right _ fresh
    have cnt := (deg z (nv (sn zs))).trans ((card_le_card cover).trans (card_union_le _ _))
    have := card_union_le (outN D Z z) (outN D (N \ S) z)
    change T.card+e<r at short
    omega
  have lower := cut_cost free hu deg kq (H := H) (d := d) (by
    intro j j1 jk v vm retained
    have lim := card_le_card (show outN D H v ⊆ H from fun _ hx => (mem_outN.mp hx).1)
    omega) d1 h1 inc hc blind S sn sc fit ch (fun z zs => by change 1 ≤ (outN D Z z).card; have := keep z zs; have := one z zs; omega)
  have cost : (∑ z ∈ S, (d-(outN D Z z).card)) ≤ h*(d-(e+1))+(N.card-q) := by
    calc
      _ ≤ ∑ z ∈ S, (d-(e+1)+(outN D (N \ S) z).card) := sum_le_sum (fun z zs => by have := keep z zs; omega)
      _ = h*(d-(e+1))+(∑ z ∈ S, (outN D (N \ S) z).card) := by rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),sc]
      _ ≤ _ := Nat.add_le_add_left total _
  change q*d<U.card-p+h+∑ z ∈ S, (d-(outN D Z z).card) at lower
  change U.card-p+h+h*(d-(e+1))+(N.card-q) ≤ q*d at bill
  omega

private theorem select_exits {D : CH.Digraph} {T P : Finset ℕ}
    (exit : ∀ v ∈ T, ∃ c n, Walk D T v c n ∧ ∃ x ∈ P, D c x = true)
    (h : ℕ) (limit : h ≤ T.card) :
    ∃ S ⊆ T, S.card=h ∧ ∀ v ∈ S, ∃ x ∈ P ∪ S, D v x = true := by
  classical
  induction h with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ h ih =>
    obtain ⟨S,st,sc,live⟩ := ih (by omega)
    have more : (T \ S).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset st,sc]
      omega
    obtain ⟨v,hv⟩ := more
    obtain ⟨c,n,w,x,xp,cx⟩ := exit v (mem_sdiff.mp hv).1
    have cross : ∃ y ∈ T \ S, ∃ z ∈ P ∪ S, D y z = true := by
      by_contra! ban
      have stay : ∀ {a b l}, Walk D T a b l → a ∈ T \ S → b ∈ T \ S := by
        intro a b l walk
        induction walk with
        | refl => exact id
        | step bt edge _ ih =>
          intro am
          exact ih (mem_sdiff.mpr ⟨bt,fun bs => ban _ am _ (mem_union_right _ bs) edge⟩)
      exact ban _ (stay w hv) x (mem_union_left _ xp) cx
    obtain ⟨y,hy,z,hz,yz⟩ := cross
    have grow : P ∪ S ⊆ P ∪ insert y S :=
      union_subset subset_union_left ((subset_insert _ _).trans subset_union_right)
    refine ⟨insert y S,insert_subset (mem_sdiff.mp hy).1 st,by simp [(mem_sdiff.mp hy).2,sc],?_⟩
    intro v vm
    rcases mem_insert.mp vm with rfl | vs
    · exact ⟨z,grow hz,yz⟩
    obtain ⟨w,hw,vw⟩ := live v vs
    exact ⟨w,grow hw,vw⟩

/-- Marking a terminal portion of the tail and deleting a shielded set
from the puncture forces the tail to be proper. -/
theorem proper_discount {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q) (pd : p + d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (inc : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true)
    (hs : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d) (bill : (puncture D V u k).card - p + h*d ≤ q * d) :
    (Tl D V (bfs D V u) (k+1)).card<(bfs D V u (k+1)).card := by
  classical
  let L := bfs D V u
  let T := Tl D V L (k+1)
  let P := puncture D V u k
  have ts : T ⊆ L (k+1) := Tl_sub
  have exit : ∀ v ∈ T, ∃ c n, Walk D T v c n ∧ ∃ x ∈ P, D c x=true := by
    intro v hv
    obtain ⟨_,c,cl,n,w,back⟩ := mem_Tl.mp hv
    obtain ⟨x,hx,bad⟩ := not_subset.mp back
    have cp : c ∈ puncture D V u (k+1) := by rw [puncture_succ]; exact mem_union_right _ cl
    have place := puncture_step free hu kq cp hx
    rw [puncture_succ (k := k+1),puncture_succ (k := k)] at place
    have before := (mem_union.mp place).resolve_right (fun xf => bad (mem_union_right _ xf))
    have xp : x ∈ P := (mem_union.mp before).resolve_right (fun xc => bad (mem_union_left _ xc))
    exact ⟨c,n,walk_Tl w cl back,x,xp,(mem_outN.mp hx).2⟩
  by_contra! large
  obtain ⟨S,st,sc,heads⟩ := select_exits exit h (hs.trans large)
  let Z := (P \ H) ∪ S
  have pos (v : ℕ) (vm : v ∈ S) : 1 ≤ (outN D Z v).card := by
    obtain ⟨x,hx,vx⟩ := heads v vm
    apply card_pos.mpr
    refine ⟨x,mem_outN.mpr ⟨?_,vx⟩⟩
    rcases mem_union.mp hx with xp | xs
    · exact mem_union_left _ (mem_sdiff.mpr ⟨xp,fun xh => blind (k+1) (by omega) le_rfl v (ts (st vm)) x xh vx⟩)
    · exact mem_union_right _ xs
  have lower := cut_cost free hu deg kq (H := H) (d := d) (by
    intro j j1 jk v vm retained
    have lim := card_le_card (show outN D H v ⊆ H from fun _ hx => (mem_outN.mp hx).1)
    omega) d1 h1 inc hc blind S (st.trans ts) sc fit ch pos
  have cost : (∑ v ∈ S, (d-(outN D Z v).card)) ≤ h*(d-1) :=
    (sum_le_sum (fun v vm => Nat.sub_le_sub_left (pos v vm) d)).trans (by rw [sum_const_nat (fun _ _ => rfl),sc])
  change q*d < P.card-p+h+∑ v ∈ S, (d-(outN D Z v).card) at lower
  have eq : h*d=h*(d-1)+h := by conv_lhs => rw [show d=d-1+1 by omega,Nat.mul_add,Nat.mul_one]
  change P.card-p+h*d ≤ q*d at bill
  omega

/-- A proper q+1 shell above an arbitrarily long flat prefix restarts
the padded floor. Only the two walk-length budgets depend on depth. -/
theorem flat_fan_restart {D : CH.Digraph} {V : Finset ℕ} {u q r a k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (ar : a + 3 ≤ r) (k2 : 2 ≤ k) (kr : k + 1 ≤ r)
    (budget : a + 2 + k+2 ≤ q)
    (before : ∀ i, 1 ≤ i → i < a + 2 → (bfs D V u i).card = r)
    (proper : (Tl D V (bfs D V u) (a + 2)).card < (bfs D V u (a + 2)).card)
    (wide : (bfs D V u (a + 2)).card = q + 1)
    (ne : (bfs D V u (a + 3)).Nonempty) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (flat : ∀ i, 2 ≤ i → i < k → (bfs D V u (a + 2 + i)).card = r)
    (top : (bfs D V u (a + 2 + k)).card ≤ r) : r ≤ (bfs D V u (a+2+k+1)).card := by
  have fan := ExtTwoUnitFrontier.fan_of_proper free hu deg (by omega) proper wide narrow
  have access (x : ℕ) (xh : x ∈ puncture D V u (a+2)) (z : ℕ) (zn : z ∈ bfs D V u (a+3)) :
      ∃ n ≤ a+4, Walk D V x z n := by
    obtain ⟨j,jm,xj⟩ := mem_biUnion.mp xh
    obtain ⟨j1,jh⟩ := mem_Icc.mp jm
    by_cases same : j=a+2
    · subst j
      exact ⟨1,by omega,.step (bfs_sub hu _ zn) (fan x xj z zn) (.refl _)⟩
    obtain ⟨w,ww,l,lim,walk⟩ := ExtWideTopCore.flat_prefix_exit free hu deg r3 rq ar before j1 (by omega) xj
    exact ⟨l+1,by omega,walk.snoc (bfs_sub hu _ zn) (fan w ww z zn)⟩
  have heads := ExtOneRiseReturn.access_heads free hu (show a+2+k+1 ≤ q by omega) (by omega : k+(a+4) ≤ q) access
  obtain ⟨g,gw⟩ := card_pos.mp (by omega : 0<(bfs D V u (a+2)).card)
  apply ExtReturnShield.restart_floor free hu deg r3 rq k2 kr gw ne narrow (fan g gw) _ heads flat top
  intro i i1
  induction i with
  | zero => omega
  | succ i ih =>
    intro v vm
    by_cases zero : i=0
    · subst i
      exact .step (bfs_sub hu _ vm) (fan g gw v vm) (.refl _)
    obtain ⟨s,sm,sv⟩ := ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ a+2+i) vm
    exact (ih (by omega) s sm).snoc (bfs_sub hu _ vm) sv

#print axioms proper_discount
#print axioms flat_fan_restart
#print axioms cheap_floor
end LeanCH.BR.ExtNextReturn
