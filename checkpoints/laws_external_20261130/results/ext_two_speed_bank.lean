import checkpoints.laws_external_20261130.results.ext_reverse_donor_bank
import checkpoints.laws_external_20261130.results.ext_next_return_cycle

namespace LeanCH.BR.ExtTwoSpeed
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6

/-- Grow the fast bank until it has a cheap boundary. When that bank is still
short, fill its missing positions from the slow bank. Every outside row misses
the entire original fast bank. -/
theorem padded_bank {D : CH.Digraph} {U V G F N : Finset ℕ} {p s t T R : ℕ}
    (uv : U ⊆ V) (gu : G ⊆ U) (fu : F ⊆ U) (fg : p ≤ G.card + s) (fs : p ≤ F.card)
    (fast : ∀ x ∈ G, ∀ z ∈ N, ∃ l ≤ t, Walk D V x z l)
    (slow : ∀ x ∈ F, ∀ z ∈ N, ∃ l ≤ T, Walk D V x z l)
    (room : U.card < G.card + R * (s + 1)) (time : t + R ≤ T) :
    ∃ H ⊆ U, p ≤ H.card ∧ (∀ x ∈ H, ∀ z ∈ N, ∃ l ≤ T, Walk D V x z l) ∧
      ∀ v ∈ U, v ∉ H → (outN D H v).card ≤ s := by
  classical
  obtain ⟨i,rfl⟩ : ∃ i, R=i+1 := by
    have := card_le_card gu
    cases R with
    | zero => simp at room; omega
    | succ i => exact ⟨i,rfl⟩
  let B := (U\G).filter (fun v => (outN D G v).Nonempty)
  let A := G∪B
  have bu : B ⊆ U := (filter_subset _ _).trans sdiff_subset
  have ga : G ⊆ A := subset_union_left
  have au : A ⊆ U := union_subset gu bu
  have sep : Disjoint G B := disjoint_left.mpr (fun x xg xb => (mem_sdiff.mp (mem_filter.mp xb).1).2 xg)
  have ac : A.card=G.card+B.card := card_union_of_disjoint sep
  have paths (x : ℕ) (xa : x ∈ A) (z : ℕ) (zn : z ∈ N) : ∃ l ≤ t+1, Walk D V x z l := by
    rcases mem_union.mp xa with xg | xb
    · obtain ⟨l,lt,w⟩ := fast x xg z zn
      exact ⟨l,by omega,w⟩
    obtain ⟨y,yh⟩ := (mem_filter.mp xb).2
    obtain ⟨yg,edge⟩ := mem_outN.mp yh
    obtain ⟨l,lt,w⟩ := fast y yg z zn
    exact ⟨l+1,by omega,.step (uv (gu yg)) edge w⟩
  have bound {H : Finset ℕ} (ah : A ⊆ H) (v : ℕ) (vu : v ∈ U) (vh : v ∉ H) :
      (outN D H v).card ≤ H.card-G.card := by
    rw [←card_sdiff_of_subset (ga.trans ah)]
    apply card_le_card
    intro x xh
    exact mem_sdiff.mpr ⟨(mem_outN.mp xh).1, fun xg =>
      vh (ah (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vu,fun vg => vh (ah (ga vg))⟩,
        ⟨x,mem_outN.mpr ⟨xg,(mem_outN.mp xh).2⟩⟩⟩)))⟩
  by_cases full : p ≤ A.card
  · by_cases small : B.card ≤ s
    · refine ⟨A,au,full,fun x xa z zn => ?_,fun v vu vh => (bound Subset.rfl v vu vh).trans (by omega)⟩
      obtain ⟨l,lt,w⟩ := paths x xa z zn
      exact ⟨l,by omega,w⟩
    rw [Nat.succ_mul] at room
    obtain ⟨H,hu,ah,w,loss⟩ := ExtReverseDonor.reverse_bank uv au paths (by omega : U.card<A.card+i*(s+1))
    refine ⟨H,hu,full.trans (card_le_card ah),fun x xh z zn => ?_,loss⟩
    obtain ⟨l,lt,path⟩ := w x xh z zn
    exact ⟨l,by omega,path⟩
  · have size : p-A.card ≤ (F\A).card := by
      have := card_le_card_sdiff_add_card (s := F) (t := A)
      omega
    obtain ⟨J,js,jc⟩ := exists_subset_card_eq size
    have sep' : Disjoint A J := disjoint_left.mpr (fun x xa xj => (mem_sdiff.mp (js xj)).2 xa)
    have jc' : (A∪J).card=p := by rw [card_union_of_disjoint sep',jc]; omega
    refine ⟨A∪J,union_subset au (js.trans (sdiff_subset.trans fu)),jc'.ge,fun x xh z zn => ?_,
      fun v vu vh => (bound subset_union_left v vu vh).trans (by omega)⟩
    rcases mem_union.mp xh with xa | xj
    · obtain ⟨l,lt,w⟩ := paths x xa z zn
      exact ⟨l,by omega,w⟩
    exact slow x (mem_sdiff.mp (js xj)).1 z zn

/-- A terminal slice in an acyclic closed core reaches every target via its
sink. A cyclic core inside a q+1 shell uses two consecutive covering rows. -/
theorem core_bank {D : CH.Digraph} {V W N C : Finset ℕ} {q r p : ℕ}
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (q2 : 2 ≤ q)
    (wv : W ⊆ V) (nv : N ⊆ V) (cw : C ⊆ W) (cap : W.card ≤ q + 1) (ns : N.card ≤ r)
    (pc : p ≤ C.card) (closed : ∀ v ∈ C, outN D V v ⊆ C ∪ N)
    (parent : ∀ z ∈ N, ∃ v ∈ W, D v z = true) :
    ∃ B ⊆ W, B.card=p ∧ ∀ x ∈ B, ∀ z ∈ N, ∃ l ≤ p+1, Walk D V x z l := by
  classical
  have cv := cw.trans wv
  by_cases ac : QFree D C W.card
  · by_cases empty : W.card=0
    · have := card_le_card cw
      have eq : p=0 := by omega
      subst p
      exact ⟨∅,empty_subset _,rfl,by simp⟩
    obtain ⟨S,sc,sz,_,loss⟩ := ExtWideSegment.cheap_segment (by omega) ac (by have := card_le_card cw; omega) p pc
    have sv := sc.trans cv
    obtain ⟨rk,up⟩ := ExtTightDipAndWindow.exists_rank S (ac.mono_set sc) ((card_le_card sc).trans (card_le_card cw))
    refine ⟨S,sc.trans cw,sz,?_⟩
    intro x xs z zn
    obtain ⟨y,ym,⟨l,lt,path⟩,sink⟩ := ExtUniformFar.Rch_sink sv up xs
    have ys := ExtUniformFar.Rch_sub ym
    have hit : outN D V y ⊆ N := by
      intro a ah
      rcases mem_union.mp (closed y (sc ys) ah) with aC | aN
      · by_cases aS : a ∈ S
        · exact (sink a aS (mem_outN.mp ah).2).elim
        have head : a ∈ outN D (C\S) y := mem_outN.mpr ⟨mem_sdiff.mpr ⟨aC,aS⟩,(mem_outN.mp ah).2⟩
        have row := single_le_sum (f := fun v => (outN D (C\S) v).card) (fun _ _ => Nat.zero_le _) ys
        have := card_pos.mpr ⟨a,head⟩
        have := card_le_card cw
        omega
      · exact aN
    have all := eq_of_subset_of_card_le hit (ns.trans (deg y (sv ys)))
    have edge := (mem_outN.mp (show z ∈ outN D V y by rw [all]; exact zn)).2
    have := card_le_card (ExtUniformFar.Rch_sub (D := D) (P := S) (w := x))
    have := card_pos.mpr ⟨x,xs⟩
    exact ⟨l+1,by omega,path.snoc (nv zn) edge⟩
  · have size : W.card=q+1 := by
      by_contra bad
      exact ac (fun x j j1 jle w => free x j j1 (by omega) (w.mono cv))
    exact ExtNextReturnCycle.cyclic_cover free deg q2 wv nv cw size ns closed parent ac (pc.trans (card_le_card cw))

#print axioms padded_bank
#print axioms core_bank

/-- Two access times from a closed shell pay a later completion with more
deleted rows than the per-row loss allowance. -/
theorem core_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a k p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r5 : 5 ≤ r) (rq : r ≤ q) (ak : a + 2 < k) (kq : k + 2 ≤ q)
    (wide : r ≤ (bfs D V u (a + 2)).card) (cap : (bfs D V u (a + 2)).card ≤ q + 1)
    (next : (bfs D V u (a + 3)).card ≤ r)
    (first : (puncture D V u (a + 1)).card + ((bfs D V u (a + 2)).card + 4 - r) * 4 ≤ q * 4)
    (p1 : 1 ≤ p) (pc : p ≤ r - 3) (perRow : p ≤ r - d+1) (range : k + p + 1 ≤ q)
    (room : (puncture D V u (a + 2)).card < a + 2+(q - k - 2) * (r - d + 1))
    (dr : d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (ns : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hs : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (price : (puncture D V u k).card - (p + (a + 1)) + h + h*(d - (e + 1))+
      ((bfs D V u (k + 1)).card - q) ≤ q * d) : r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let W := bfs D V u (a+2)
  let N := bfs D V u (a+3)
  let U := puncture D V u (a+2)
  let C := Yc D V (bfs D V u) (a+2)
  have cw : C ⊆ W := sdiff_subset
  have uv : U ⊆ V := by
    intro v vm
    obtain ⟨j,_,vj⟩ := mem_biUnion.mp vm
    exact bfs_sub hu j vj
  have core : r-3 ≤ C.card := ExtOneRiseCore.core_four free hu degree r5 rq (by omega) wide first
  have banks (b : ℕ) (b1 : 1 ≤ b) (bp : b ≤ p) :
      ∃ F ⊆ U, b+(a+1) ≤ F.card ∧ ∀ x ∈ F, ∀ z ∈ N, ∃ l ≤ b+1+(a+1), Walk D V x z l := by
    obtain ⟨G,gw,gc,road⟩ := core_bank (p := b) free degree (by omega) (bfs_sub hu _) (bfs_sub hu _)
      cw cap next (bp.trans (pc.trans core)) (fun _ vc => Yc_closed vc)
      (fun _ zn => ExtFlatTopTail.bfs_parent hu (by omega) zn)
    obtain ⟨F,fu,fc,paths⟩ := ExtReverseDonor.add_ancestors (m := a+1) hu gw
      (card_pos.mp (by omega)) road
    exact ⟨F,fu,by omega,paths⟩
  obtain ⟨F,fu,fc,slow⟩ := banks p p1 le_rfl
  obtain ⟨G,gu,gc,fast⟩ := banks 1 le_rfl p1
  change U.card<a+2+(q-k-2)*(r-d+1) at room
  obtain ⟨H,hU,hc,reach,loss⟩ := padded_bank (p := p+(a+1)) (s := r-d) (R := q-k-2)
    (T := q-k+(a+1)) uv gu fu (by omega) fc fast
    (fun x xf z zn => by obtain ⟨l,lt,w⟩ := slow x xf z zn; exact ⟨l,by omega,w⟩)
    (by omega) (by omega)
  have inside : H ⊆ puncture D V u k := by
    intro x xh
    obtain ⟨j,jm,xj⟩ := mem_biUnion.mp (hU xh)
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp jm).1,(mem_Icc.mp jm).2.trans ak.le⟩,xj⟩
  have source (j : ℕ) (jm : a+3 ≤ j) :
      ∀ v ∈ bfs D V u j, ∃ z ∈ N, Walk D V z v (j-(a+3)) := by
    induction j, jm using Nat.le_induction with
    | base => exact fun v vm => ⟨v,vm,by simpa using (Walk.refl (D := D) (W := V) v)⟩
    | succ j jm ih =>
      intro v vm
      obtain ⟨y,ym,edge⟩ := ExtFlatTopTail.bfs_parent hu (by omega) vm
      obtain ⟨z,zn,w⟩ := ih y ym
      exact ⟨z,zn,by simpa only [show j+1-(a+3)=j-(a+3)+1 by omega] using w.snoc (bfs_sub hu _ vm) edge⟩
  have blind {j v} (jm : a+3 ≤ j) (jk : j ≤ k+1) (vm : v ∈ bfs D V u j) :
      ∀ x ∈ H, D v x ≠ true := by
    intro x xh edge
    obtain ⟨z,zn,w⟩ := source j jm v vm
    obtain ⟨l,lt,path⟩ := reach x xh z zn
    exact free x _ (by omega) (by omega) ((path.append w).snoc (uv (hU xh)) edge)
  apply ExtRowWideDiscount.row_floor (H := H) free hu degree kq _ d1 h1 allow inside rfl
    (fun _ lo hi _ vm => blind (by omega) hi vm) ns hs fit ch (by omega)
  intro j j1 jk v vm vh
  by_cases early : j ≤ a+2
  · have bound := loss v (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,early⟩,vm⟩) vh
    omega
  have empty : outN D H v=∅ := eq_empty_iff_forall_notMem.mpr (fun x xh =>
    blind (by omega) (by omega) vm x (mem_outN.mp xh).1 (mem_outN.mp xh).2)
  simpa [empty] using dr

#print axioms core_floor
end LeanCH.BR.ExtTwoSpeed
