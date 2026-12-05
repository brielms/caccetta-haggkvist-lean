import checkpoints.laws_external_20261130.results.ext_first_shell_discount
import checkpoints.shen_extension.ShapeClimbDead4

namespace LeanCH.BR.ExtOneRiseGap
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtFirstShellDiscount
open ShapeClimbDead ShapeClimbX

private theorem closed_slice {D : CH.Digraph} {A : Finset ℕ} {q p : ℕ} (q1 : 1 ≤ q)
    (free : QFree D A q) (card : A.card ≤ q) (ps : p ≤ A.card) :
    ∃ H ⊆ A, H.card=p ∧ ∀ x ∈ H, ∀ y ∈ A, D x y=true → y ∈ H := by
  classical
  obtain ⟨H,ha,hc,_,loss⟩ := ExtWideSegment.cheap_segment q1 free (by omega) p ps
  refine ⟨H,ha,hc,?_⟩
  intro x xm y ym edge
  by_contra no
  have yz : y ∈ outN D (A \ H) x := mem_outN.mpr ⟨mem_sdiff.mpr ⟨ym,no⟩,edge⟩
  have := Finset.single_le_sum (f := fun z => (outN D (A \ H) z).card)
    (fun _ _ => Nat.zero_le _) xm
  have := card_pos.mpr ⟨y,yz⟩
  omega

/-- Only retained boundary rows need to avoid the deleted set. -/
theorem retained_boundary_floor {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q)
    (rowLoss : ∀ j, 1 ≤ j → j < k → ∀ v ∈ bfs D V u j, v ∉ H → d + (outN D H v).card ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (hu' : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, v ∉ H → ∀ x ∈ H, D v x ≠ true)
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  by_contra! short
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
  obtain ⟨S,sn,sc,closed⟩ := closed_slice (by omega : 1 ≤ q) (free.mono_set (bfs_sub hu (k+1))) ns hs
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
        have xh : x ∉ H := fun hx => blind j (by omega) (by omega) v vj (mem_sdiff.mp vr).2 x hx (mem_outN.mp xo).2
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
  have low (z : ℕ) (zs : z ∈ S) : e+1 ≤ (outN D Z z).card := by
    have le := bound T (sv zs) (by
      intro x xo
      have zn := sn zs
      have zl : z ∈ puncture D V u (k+1) := by rw [puncture_succ]; exact mem_union_right _ zn
      have old := puncture_step free hu (by omega : k+1+1 ≤ q) zl xo
      rw [puncture_succ (k := k+1),puncture_succ (k := k)] at old
      rcases mem_union.mp old with old | xt
      · apply mem_union_left
        rcases mem_union.mp old with xu | xn
        · have xh : x ∉ H := fun hx => blind (k+1) (by omega) (by omega) z zn (fun zh => disjoint_left.mp dis (hu' zh) zn) x hx (mem_outN.mp xo).2
          exact mem_union_left _ (mem_sdiff.mpr ⟨xu,xh⟩)
        · exact mem_union_right _ (closed z zs x xn (mem_outN.mp xo).2)
      · exact mem_union_right _ xt)
    change T.card+e<r at short
    omega
  have pos : ∀ v ∈ Z, 1 ≤ (outN D Z v).card := by
    intro v vz
    rcases mem_union.mp vz with vr | vs
    · exact d1.trans (core v vr)
    · have := low v vs; omega
  have ne := (card_pos.mp (by omega : 0<S.card)).mono (show S ⊆ Z from subset_union_right)
  have lb := BRsGen.deficiency_bound_of_size (d := d) (n := q*d+1)
    (fun F A hf hm hn => ch F A hn hm hf) (free.mono_set zv) pos ne
  have zero : ∑ v ∈ R, (d-(outN D Z v).card)=0 :=
    sum_eq_zero (fun v vr => Nat.sub_eq_zero_of_le (core v vr))
  have cost : (∑ v ∈ S, (d-(outN D Z v).card)) ≤ h*(d-(e+1)) := by
    calc
      _ ≤ ∑ _v ∈ S, (d-(e+1)) := sum_le_sum (fun v vs => Nat.sub_le_sub_left (low v vs) _)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),sc]
  change q*d+1 ≤ (R ∪ S).card+∑ v ∈ R ∪ S, (d-(outN D Z v).card) at lb
  rw [card_union_of_disjoint sep,sum_union sep,zero,zero_add,sc] at lb
  have red : R.card=U.card-p := by rw [show R=U \ H from rfl,card_sdiff_of_subset hu',hc]
  change U.card-p+h+h*(d-(e+1)) ≤ q*d at bill
  omega

/-- A deleted row incurs no loss charge in the completion. -/
theorem retained_row_floor {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q)
    (rowLoss : ∀ j, 1 ≤ j → j < k → ∀ v ∈ bfs D V u j, v ∉ H → d + (outN D H v).card ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (hu' : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true)
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  exact retained_boundary_floor free hu deg kq rowLoss d1 h1 hu' hc
    (fun j lo hi v vm _ => blind j lo hi v vm) ns hs fit ch bill

#print axioms retained_boundary_floor

/-- A terminal slice of p first-shell vertices reaches every second-shell
vertex in at most p steps. -/
private theorem terminal_access {D : CH.Digraph} {V : Finset ℕ} {u q r p : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (q2 : 2 ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card ≤ r) (ps : p ≤ r) :
    ∃ P ⊆ bfs D V u 1, P.card=p ∧ ∀ x ∈ P, ∀ z ∈ bfs D V u 2, ∃ n ≤ p, Walk D V x z n := by
  classical
  let A := bfs D V u 1
  have av : A ⊆ V := bfs_sub hu 1
  obtain ⟨P,pa,pc,closed⟩ := closed_slice (by omega : 1 ≤ q) (free.mono_set av) (one.le.trans rq) (ps.trans one.ge)
  have pv := pa.trans av
  obtain ⟨rank,up⟩ := ExtTightDipAndWindow.exists_rank P (free.mono_set pv) (by omega)
  refine ⟨P,pa,pc,?_⟩
  intro x hx z hz
  obtain ⟨s,sm,⟨n,nt,road⟩,sink⟩ := ExtUniformFar.Rch_sink pv up hx
  have sp := ExtUniformFar.Rch_sub sm
  have bound := card_le_card (ExtUniformFar.Rch_sub (D := D) (P := P) (w := x))
  have row : outN D V s ⊆ bfs D V u 2 := by
    intro y hy
    obtain ⟨i,ile,yi⟩ := bfs_step free hu 1 le_rfl (by omega) s (pa sp) y hy
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · rw [bfs_zero,mem_singleton] at yi
      subst y
      exact (free u 2 (by decide) q2 ((bfs_depth 1 s (pa sp)).snoc hu (mem_outN.mp hy).2)).elim
    · exact (sink y (closed s sp y yi (mem_outN.mp hy).2) (mem_outN.mp hy).2).elim
    · exact yi
  have eq := eq_of_subset_of_card_le row (two.trans (deg s (pv sp)))
  have edge := (mem_outN.mp (show z ∈ outN D V s from eq.symm ▸ hz)).2
  have := card_pos.mpr (show P.Nonempty from ⟨x,hx⟩)
  exact ⟨n+1,by omega,road.snoc (bfs_sub hu _ hz) edge⟩

/-- An arbitrarily sized protected first-shell slice together with all
overloaded first rows. A remaining first row loses at most r−d heads. -/
theorem high_first_bank {D : CH.Digraph} {V : Finset ℕ} {u q r k p d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (k2 : 2 ≤ k) (kq : k + 2 ≤ q) (pRoom : p ≤ r) (dRoom : d ≤ r)
    (pBudget : p + k ≤ q) (dBudget : d + k ≤ q) (d1 : 1 ≤ d) (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card ≤ r) :
    ∃ H ⊆ bfs D V u 1, p ≤ H.card ∧
      (∀ v ∈ bfs D V u 1, v ∉ H → d+(outN D H v).card ≤ r) ∧
      ∀ j, 2 ≤ j → j ≤ k+1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true := by
  classical
  let A := bfs D V u 1
  have av : A ⊆ V := bfs_sub hu 1
  obtain ⟨P,pa,pc,reach⟩ := terminal_access free hu deg rq (by omega) one two pRoom
  obtain ⟨T,ta,tc,tr⟩ := terminal_access free hu deg rq (by omega) one two (show d-1 ≤ r by omega)
  let H := P ∪ A.filter (fun x => r-d < (outN D A x).card)
  have ha : H ⊆ A := union_subset pa (filter_subset _ _)
  have enough : p ≤ H.card := pc ▸ card_le_card (show P ⊆ H from subset_union_left)
  have access {x} (xh : x ∈ H) (z : ℕ) (hz : z ∈ bfs D V u 2) : ∃ n ≤ max p d, Walk D V x z n := by
    rcases mem_union.mp xh with xp | big
    · obtain ⟨n,nle,walk⟩ := reach x xp z hz
      exact ⟨n,nle.trans (le_max_left _ _),walk⟩
    obtain ⟨xa,high⟩ := mem_filter.mp big
    by_cases xt : x ∈ T
    · obtain ⟨n,hn,road⟩ := tr x xt z hz
      exact ⟨n,by omega,road⟩
    have hit : ∃ t ∈ T, t ∈ outN D A x := by
      by_contra! miss
      have dis := disjoint_left.mpr miss
      have cover : T ∪ outN D A x ⊆ A.erase x := by
        intro y hy
        rcases mem_union.mp hy with yt | yo
        · exact mem_erase.mpr ⟨fun eq => xt (eq ▸ yt),ta yt⟩
        · apply mem_erase.mpr ⟨_,(mem_outN.mp yo).1⟩
          rintro rfl
          exact free y 1 (by decide) (by omega) (.step (av xa) (mem_outN.mp yo).2 (.refl _))
      have sz := card_le_card cover
      rw [card_union_of_disjoint dis,card_erase_of_mem xa] at sz
      change A.card=r at one
      omega
    obtain ⟨t,ht,yo⟩ := hit
    obtain ⟨n,hn,road⟩ := tr t ht z hz
    exact ⟨n+1,by omega,.step (av (ta ht)) (mem_outN.mp yo).2 road⟩
  have blind {j v} (j2 : 2 ≤ j) (jk : j ≤ k+1) (vj : v ∈ bfs D V u j) :
      ∀ x ∈ H, D v x ≠ true := by
    intro x xh vx
    have ancestor (j : ℕ) (j2 : 2 ≤ j) : ∀ v ∈ bfs D V u j,
        ∃ z ∈ bfs D V u 2, Walk D V z v (j-2) := by
      induction j, j2 using Nat.le_induction with
      | base => exact fun v hv => ⟨v,hv,.refl _⟩
      | succ i hi ih =>
        intro v hv
        obtain ⟨s,sm,sv⟩ := ExtFlatTopTail.bfs_parent hu (by omega) hv
        obtain ⟨z,zm,road⟩ := ih s sm
        exact ⟨z,zm,by simpa only [show i+1-2=i-2+1 by omega] using road.snoc (bfs_sub hu _ hv) sv⟩
    obtain ⟨z,zm,road⟩ := ancestor j j2 v vj
    obtain ⟨n,hn,xz⟩ := access xh z zm
    exact free x _ (by omega) (by omega) ((xz.append road).snoc (av (ha xh)) vx)
  refine ⟨H,ha,enough,?_,fun _ lo hi _ vj => blind lo hi vj⟩
  intro v vj retained
  by_cases big : r-d < (outN D A v).card
  · exact (retained (mem_union_right _ (mem_filter.mpr ⟨vj,big⟩))).elim
  have cap := card_le_card (show outN D H v ⊆ outN D A v from
    fun _ hx => mem_outN.mpr ⟨ha (mem_outN.mp hx).1,(mem_outN.mp hx).2⟩)
  omega

/-- Protect a terminal first-shell slice and add every first-shell row
whose internal degree exceeds the allowable loss r-d. -/
theorem high_degree_discount {D : CH.Digraph} {V : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (k2 : 2 ≤ k) (kq : k + 2 ≤ q) (pRoom : p ≤ r) (dRoom : d ≤ r)
    (pBudget : p + k ≤ q) (dBudget : d + k ≤ q) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card ≤ r)
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  obtain ⟨H,ha,enough,limited,blind⟩ :=
    high_first_bank free hu deg rq k2 kq pRoom dRoom pBudget dBudget d1 one two
  have subset : H ⊆ puncture D V u k := fun x hx =>
    mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,ha hx⟩
  apply retained_row_floor (H := H) free hu deg kq _ d1 h1 subset rfl
    (fun j jk jh v hv => blind _ (by omega) jh _ hv) ns hs fit ch
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.sub_le_sub_left enough _) _) _).trans bill)
  intro j j1 jk v vj retained
  by_cases first : j=1
  · subst j; exact limited v vj retained
  · have eq : outN D H v = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
      blind j (by omega) (by omega) v vj x (mem_outN.mp hx).1 (mem_outN.mp hx).2)
    simpa [eq] using dRoom

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  r ≤ q ∧ w 1=r ∧ w 2 ≤ r ∧ ∃ k ∈ Ico 2 ws.length, k+2 ≤ q ∧
    w (k+1) ≤ q ∧ w (k+2)<r ∧ ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧ d+k ≤ q ∧
    let h := max 1 (w (k+1)+d-r)
    let e := r-1-w (k+2)
    h ≤ w (k+1) ∧ (∑ i ∈ Icc 1 k, w i)-min r (q-k)+h+h*(d-(e+1)) ≤ q*d

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def highPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

theorem highPat_sound (q r : ℕ) : SoundX q r (highPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨rq,one,two,k,km,kq,top,short,d,dm,window,dBudget,hs,bill⟩ := of_decide_eq_true hit
  obtain ⟨k2,kl⟩ := mem_Ico.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let w := width ws last
  let h := max 1 (w (k+1)+d-r)
  let e := r-1-w (k+2)
  change (∑ i ∈ Icc 1 k, w i)-min r (q-k)+h+h*(d-(e+1)) ≤ q*d at bill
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
  have pay := high_degree_discount (p := min r (q-k)) (d := d) (h := h) (e := e)
    free hu deg rq k2 kq (min_le_left _ _) dr (by omega) dBudget (by omega) (le_max_left _ _)
    ((exactWidth le_rfl (by omega)).trans one) ((exactWidth (by decide) (by omega)).le.trans two)
    (t.le.trans top) (hs.trans t.ge) (by dsimp [h]; omega)
    (ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) window) bill
  have next := upper (i := k+2) (by omega) (by omega)
  change w (k+2)<r at short
  dsimp [e] at pay
  omega

#print axioms retained_row_floor
#print axioms high_first_bank
#print axioms high_degree_discount
#print axioms highPat_sound
example : highPat 12 12 [12,12,12,13,12] 10 = true := by decide
example : highPat 12 12 [12,12,13,12,12] 10 = true := by decide
end LeanCH.BR.ExtOneRiseGap
