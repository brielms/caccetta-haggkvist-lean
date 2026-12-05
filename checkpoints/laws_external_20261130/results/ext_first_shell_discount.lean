import checkpoints.laws_external_20261130.results.ext_adjacent_dip
import checkpoints.laws_external_20261130.results.ext_internal_dip

namespace LeanCH.BR.ExtFirstShellDiscount
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture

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

private theorem ancestor_from {D : CH.Digraph} {V : Finset ℕ} {u m j : ℕ} (hu : u ∈ V)
    (m1 : 1 ≤ m) (mj : m ≤ j) : ∀ z ∈ bfs D V u j, ∃ x ∈ bfs D V u m, Walk D V x z (j-m) := by
  induction j, mj using Nat.le_induction with
  | base => exact fun z zm => ⟨z,zm,by simpa using (Walk.refl (D := D) (W := V) z)⟩
  | succ j hj ih =>
    intro z zm
    obtain ⟨v,vm,vz⟩ := ExtFlatTopTail.bfs_parent hu (by omega) zm
    obtain ⟨x,xm,xv⟩ := ih v vm
    exact ⟨x,xm,by rw [show j+1-m=(j-m)+1 by omega]; exact xv.snoc (bfs_sub hu _ zm) vz⟩

/-- A terminal set in the first layer reaches every second-layer vertex
quickly. No sufficiently shallow later layer can send an edge to the set. -/
theorem protected_first_vertices {D : CH.Digraph} {V : Finset ℕ} {u q r p : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (q2 : 2 ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card ≤ r) (ps : p ≤ r) :
    ∃ H ⊆ bfs D V u 1, H.card=p ∧
      ∀ j, 2 ≤ j → p+j-1 ≤ q → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true := by
  classical
  let L := bfs D V u
  obtain ⟨H,h1,hc,closed⟩ := closed_slice (by omega : 1 ≤ q) (free.mono_set (bfs_sub hu 1))
    (one.le.trans rq) (ps.trans one.ge)
  have hv : H ⊆ V := h1.trans (bfs_sub hu 1)
  obtain ⟨rank,up⟩ := ExtTightDipAndWindow.exists_rank H (free.mono_set hv) (by omega)
  refine ⟨H,h1,hc,?_⟩
  intro j j2 budget v vm x xm vx
  obtain ⟨z,zm,zv⟩ := ancestor_from hu (by decide) j2 v vm
  obtain ⟨s,sm,⟨n,nt,xs⟩,sink⟩ := ExtUniformFar.Rch_sink hv up xm
  have sh := ExtUniformFar.Rch_sub sm
  have reachSize := card_le_card (ExtUniformFar.Rch_sub (D := D) (P := H) (w := x))
  have row : outN D V s ⊆ L 2 := by
    intro a ao
    obtain ⟨i,im,ai⟩ := bfs_step free hu 1 le_rfl (by omega) s (h1 sh) a ao
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · rw [bfs_zero,mem_singleton] at ai
      subst a
      exact (free u 2 (by decide) q2 ((bfs_depth 1 s (h1 sh)).snoc hu (mem_outN.mp ao).2)).elim
    · exact (sink a (closed s sh a ai (mem_outN.mp ao).2) (mem_outN.mp ao).2).elim
    · exact ai
  have eq : outN D V s=L 2 := eq_of_subset_of_card_le row (two.trans (deg s (hv sh)))
  have sz : D s z = true := (mem_outN.mp (show z ∈ outN D V s by rw [eq]; exact zm)).2
  have pos := card_pos.mpr ⟨x,xm⟩
  exact free x _ (by omega) (by omega)
    (((xs.snoc (bfs_sub hu _ zm) sz).append zv).snoc (hv xm) vx)

/-- A terminal subset of a closed acyclic core is protected from later
layers if its next shell has width at most r. -/
theorem protected_in_core {D : CH.Digraph} {V Y : Finset ℕ} {u q r m p g : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (ys : Y ⊆ bfs D V u m) (rankFree : QFree D Y g) (g1 : 1 ≤ g) (scale : Y.card ≤ g)
    (ps : p ≤ Y.card) (rows : ∀ y ∈ Y, outN D V y ⊆ Y ∪ bfs D V u (m + 1))
    (nextSize : (bfs D V u (m + 1)).card ≤ r) :
    ∃ H ⊆ Y, H.card=p ∧ ∀ j, m+1 ≤ j → p+(j-(m+1))+1 ≤ q →
      ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true := by
  classical
  obtain ⟨H,hy,hc,closed⟩ := closed_slice g1 rankFree scale ps
  have hv := (hy.trans ys).trans (bfs_sub hu _)
  obtain ⟨rank,up⟩ := ExtTightDipAndWindow.exists_rank H (rankFree.mono_set hy)
    ((card_le_card hy).trans scale)
  refine ⟨H,hy,hc,?_⟩
  intro j mj budget v vm x xm vx
  obtain ⟨z,zm,zv⟩ := ancestor_from hu (by omega) mj v vm
  obtain ⟨s,sm,⟨n,nt,xs⟩,sink⟩ := ExtUniformFar.Rch_sink hv up xm
  have sh := ExtUniformFar.Rch_sub sm
  have reachSize := card_le_card (ExtUniformFar.Rch_sub (D := D) (P := H) (w := x))
  have row : outN D V s ⊆ bfs D V u (m+1) := by
    intro a ao
    rcases mem_union.mp (rows s (hy sh) ao) with ay | an
    · exact (sink a (closed s sh a ay (mem_outN.mp ao).2) (mem_outN.mp ao).2).elim
    · exact an
  have eq := eq_of_subset_of_card_le row (nextSize.trans (deg s (hv sh)))
  have sz := (mem_outN.mp (show z ∈ outN D V s by rw [eq]; exact zm)).2
  have pos := card_pos.mpr ⟨x,xm⟩
  exact free x _ (by omega) (by omega) (((xs.snoc (bfs_sub hu _ zm) sz).append zv).snoc (hv xm) vx)

/-- A protected subset can be removed from any part of the prefix.
Only its last layer and the retained part of the next layer need shields. -/
theorem row_shielded_floor {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q)
    (rowLoss : ∀ j, 1 ≤ j → j < k → ∀ v ∈ bfs D V u j, d + (outN D H v).card ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (hu' : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true)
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
      have loss := rowLoss j j1 early v vj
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
        · have xh : x ∉ H := fun hx => blind (k+1) (by omega) (by omega) z zn x hx (mem_outN.mp xo).2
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

/-- Charging the entire removed set per early row recovers the cardinality version. -/
theorem shielded_floor {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q)
    (room : d + p ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (hu' : H ⊆ puncture D V u k) (hc : H.card = p)
    (blind : ∀ j, k ≤ j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true)
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  apply row_shielded_floor free hu deg kq _ d1 h1 hu' hc blind ns hs fit ch bill
  intro j _ _ v _
  have cap : (outN D H v).card ≤ H.card := card_le_card (fun _ hx => (mem_outN.mp hx).1)
  omega

/-- Delete protected first-layer vertices before applying the degree-d deficiency bound. -/
theorem discounted_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (k2 : 2 ≤ k) (kq : k + 2 ≤ q) (protect : p + k ≤ q)
    (room : d + p ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card ≤ r)
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  obtain ⟨H,hl,hc,blind⟩ := protected_first_vertices free hu deg rq (by omega) one two
    (show p ≤ r by omega)
  exact shielded_floor free hu deg kq room d1 h1
    (fun x hx => mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,hl hx⟩) hc
    (fun j hj hi => blind j (by omega) (by omega)) ns hs fit ch bill

/-- Covers the diagonal (r,r,r+1,r,r-1) survivor at r=11. -/
theorem third_rise_narrow_floor {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card ≤ r) (early : (puncture D V u 4).card ≤ 4 * r + 1)
    (dip : (bfs D V u 5).card + 1 = r) : r ≤ (bfs D V u 6).card+1 := by
  exact discounted_floor (k := 4) (p := r-6) (d := 6) (h := 5) (e := 1) free hu deg rq
    (by decide) (by omega) (by omega) (by omega) (by decide) (by decide) one two
    (by simp only [Nat.reduceAdd] at *; omega) (by simp only [Nat.reduceAdd] at *; omega) (by simp only [Nat.reduceAdd] at *; omega) (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
    (by simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]; omega)

/-- With r at least thirteen the same discount pays for the full next layer. -/
theorem third_rise_full_floor {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r13 : 13 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card ≤ r) (early : (puncture D V u 4).card ≤ 4 * r + 1)
    (dip : (bfs D V u 5).card + 1 = r) : r ≤ (bfs D V u 6).card := by
  apply discounted_floor (k := 4) (p := r-6) (d := 6) (h := 5) (e := 0) free hu deg rq
    (by decide) (by omega) (by omega) (by omega) (by decide) (by decide) one two
    (by simp only [Nat.reduceAdd] at *; omega) (by simp only [Nat.reduceAdd] at *; omega)
    (by simp only [Nat.reduceAdd] at *; omega)
    (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
  simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul]
  omega

#print axioms third_rise_full_floor
#print axioms protected_first_vertices
#print axioms protected_in_core
#print axioms row_shielded_floor
#print axioms shielded_floor
#print axioms discounted_floor
#print axioms third_rise_narrow_floor
end LeanCH.BR.ExtFirstShellDiscount
