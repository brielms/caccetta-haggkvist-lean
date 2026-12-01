import checkpoints.laws_external_20261130.results.ext_boundary_donor_bank

namespace LeanCH.BR.ExtP2DonorCompletion
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture

/-- Witness graph and deficiency cost after deleting a boundary slice. -/
structure Retained (D : CH.Digraph) (V U H N W : Finset ℕ) (d h e p : ℕ) : Prop where
  sub : W ⊆ V
  keep : U \ H ⊆ W
  cover : W ⊆ (U \ H) ∪ N
  ne : W.Nonempty
  core : ∀ x ∈ U \ H, d ≤ (outN D W x).card
  pos : ∀ x ∈ W, 1 ≤ (outN D W x).card
  cost : W.card + (∑ x ∈ W, (d-(outN D W x).card)) ≤ U.card-p+h+h*(d-(e+1))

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

/-- A short next shell supplies a positive retained graph and an explicit cost. -/
theorem retained_cost {D : CH.Digraph} {V H : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k+2 ≤ q)
    (rowLoss : ∀ j, 1 ≤ j → j < k → ∀ v ∈ bfs D V u j, v ∉ H → d+(outN D H v).card ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (hu' : H ⊆ puncture D V u k) (hc : H.card=p)
    (blind : ∀ j, k ≤ j → j ≤ k+1 → ∀ v ∈ bfs D V u j, v ∉ H → ∀ x ∈ H, D v x≠true)
    (ns : (bfs D V u (k+1)).card ≤ q) (hs : h ≤ (bfs D V u (k+1)).card)
    (fit : (bfs D V u (k+1)).card+d ≤ r+h)
    (short : (bfs D V u (k+2)).card+e < r) :
    ∃ W, Retained D V (puncture D V u k) H (bfs D V u (k+1)) W d h e p := by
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
  have zero : ∑ v ∈ R, (d-(outN D Z v).card)=0 :=
    sum_eq_zero (fun v vr => Nat.sub_eq_zero_of_le (core v vr))
  have cost : (∑ v ∈ S, (d-(outN D Z v).card)) ≤ h*(d-(e+1)) := by
    calc
      _ ≤ ∑ _v ∈ S, (d-(e+1)) := sum_le_sum (fun v vs => Nat.sub_le_sub_left (low v vs) _)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),sc]
  refine ⟨Z,zv,subset_union_left,union_subset_union subset_rfl sn,ne,core,pos,?_⟩
  change (R ∪ S).card + (∑ v ∈ R ∪ S, (d-(outN D Z v).card)) ≤ U.card-p+h+h*(d-(e+1))
  rw [card_union_of_disjoint sep,sum_union sep,zero,zero_add,sc]
  have red : R.card=U.card-p := by rw [show R=U \ H from rfl,card_sdiff_of_subset hu',hc]
  omega

/-- Full donors produce both the deleted source slice and its retained completion. -/
theorem donor_completion {D : CH.Digraph} {V G : Finset ℕ} {u q r k p d h e : ℕ}
    (free : QFree D V q) (hu : u∈V) (degree : ∀ v∈V, r≤(outN D V v).card)
    (k1 : 1≤k) (kq : k+2≤q) (small : (bfs D V u k).card≤q)
    (gw : G⊆bfs D V u k) (pg : p≤G.card)
    (fan : ∀ x∈G, ∀ z∈bfs D V u (k+1), D x z=true)
    (time : (bfs D V u k).card+3≤q+G.card) (pd : p+d≤r) (d1 : 1≤d) (h1 : 1≤h)
    (ns : (bfs D V u (k+1)).card≤q) (hs : h≤(bfs D V u (k+1)).card)
    (fit : (bfs D V u (k+1)).card+d≤r+h) (short : (bfs D V u (k+2)).card+e < r) :
    ∃ H ⊆ bfs D V u k, H.card=p ∧
      (∀ v ∈ bfs D V u k, v ∉ H → ∀ x ∈ H, D v x ≠ true) ∧
      (∀ x ∈ H, ∀ z ∈ bfs D V u (k+1), ∃ l ≤ q-1, Walk D V x z l) ∧
      ∃ W, Retained D V (puncture D V u k) H (bfs D V u (k+1)) W d h e p := by
  classical
  obtain ⟨H,hw,hc,src,access⟩ := ExtBoundaryBank.source_bank free (by omega)
    (bfs_sub hu _) (bfs_sub hu _) small gw pg fan time
  refine ⟨H,hw,hc,src,access,?_⟩
  apply retained_cost (H := H) free hu degree kq _ d1 h1
    (fun _ xh => mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨k1,le_rfl⟩,hw xh⟩) hc _ ns hs fit short
  · intro j j1 jk v vm vh
    have := card_le_card (show outN D H v ⊆ H from fun _ xm => (mem_outN.mp xm).1)
    omega
  · intro j low hi v vm vh x xh edge
    rcases (show j=k ∨ j=k+1 by omega) with rfl | rfl
    · exact src v vm vh x xh edge
    obtain ⟨l,le,w⟩ := access x xh v vm
    exact free x _ (by omega) (by omega) (w.snoc (bfs_sub hu _ (hw xh)) edge)

#print axioms retained_cost
#print axioms donor_completion
end LeanCH.BR.ExtP2DonorCompletion
