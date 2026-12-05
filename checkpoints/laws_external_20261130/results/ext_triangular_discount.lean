import checkpoints.laws_external_20261130.results.ext_triangular_targets
import checkpoints.laws_external_20261130.results.ext_next_return_cycle
import checkpoints.laws_external_20261130.results.ext_seventh_flat
import checkpoints.laws_external_20261130.results.ext_row_wide_discount

namespace LeanCH.BR.ExtTriangularDiscount
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6 ExtTailVector

/-- Each vertex in the backward closure of the second shell reaches the
first shell before the number of steps exceeds the closure's size. -/
theorem tail_to_first {D : CH.Digraph} {V : Finset ℕ} {u q x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (q3 : 3 ≤ q)
    (small : (Tl D V (bfs D V u) 2).card ≤ q) (tail : x ∈ Tl D V (bfs D V u) 2) :
    ∃ v ∈ bfs D V u 1, ∃ l ≤ (Tl D V (bfs D V u) 2).card, Walk D V x v l := by
  classical
  let L := bfs D V u
  let T := Tl D V L 2
  have tv : T ⊆ V := Tl_sub.trans (bfs_sub hu 2)
  obtain ⟨s,st,sink,j,jl,walk⟩ := reach_sink_of_card (free.mono_set tv) small tail
  obtain ⟨sw,y,yw,n,sy,bad⟩ := mem_Tl.mp st
  have trace := walk_Tl sy yw bad
  have raw : ¬outN D V s ⊆ L 2 ∪ L 3 := by
    cases trace with
    | refl => exact bad
    | step tmem edge _ => exact (sink _ tmem edge).elim
  obtain ⟨z,zo,outside⟩ := not_subset.mp raw
  obtain ⟨i,le,zi⟩ := bfs_step free hu 2 (by decide) q3 s sw z zo
  have first : z ∈ L 1 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl | rfl | rfl | rfl
    · rw [bfs_zero,mem_singleton] at zi
      subst z
      exact (free u 3 (by decide) q3 ((bfs_depth 2 s sw).snoc hu (mem_outN.mp zo).2)).elim
    · exact zi
    · exact (outside (mem_union_left _ zi)).elim
    · exact (outside (mem_union_right _ zi)).elim
  exact ⟨z,first,j+1,by change j+1 ≤ T.card; omega,(walk.mono tv).snoc (mem_outN.mp zo).1 (mem_outN.mp zo).2⟩

/-- A nearly flat second shell can supply a second deletion along with the
entire first shell, even when the second shell and the top both exceed q. -/
theorem triangular_floor {D : CH.Digraph} {V : Finset ℕ} {u q r a k b p d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r5 : 5 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card = r + a) (small : r + a ≤ q + 1) (three : (bfs D V u 3).card ≤ r)
    (bill2 : r + (a + 2) * 2 ≤ q * 2) (price : r ≤ ExtTriangularTargets.gain a (r - 1) b)
    (k3 : 3 ≤ k) (kq : k + 2 ≤ q) (firstTime : a + 1 + b+(k + 1 - 3) + 1 ≤ q)
    (coreTime : p + 1 + (k + 1 - 3) + 1 ≤ q) (pd : p + d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (top : (bfs D V u (k + 1)).card ≤ 2 * q)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (r + p) + h + h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let L := bfs D V u
  let A := L 1
  let W := L 2
  let N := L 3
  let C := Yc D V L 2
  let T := Tl D V L 2
  have av : A ⊆ V := bfs_sub hu 1
  have wv : W ⊆ V := bfs_sub hu 2
  have nv : N ⊆ V := bfs_sub hu 3
  have cw : C ⊆ W := sdiff_subset
  have tw : T ⊆ W := Tl_sub
  have ac : A.card=r := one
  have wc : W.card=r+a := two
  have admissible : 2 ∈ certifiedDegrees q r := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,Or.inr (by omega)⟩
  have prior : (puncture D V u 1).card=r := by simpa [puncture] using one
  have core : r-1 ≤ C.card := by
    apply ExtSeventhFlat.core_from_degree (a := 0) (b := 2) free hu degree admissible (by decide) (by omega) rq (by omega) (by change r ≤ (bfs D V u 2).card; omega)
    change (puncture D V u 1).card+((bfs D V u 2).card+2-r)*2 ≤ q*2
    rw [prior,two]
    omega
  have counts : C.card+T.card=W.card := card_sdiff_add_card_eq_card tw
  have tc : T.card ≤ a+1 := by omega
  have heads (x : ℕ) (xa : x ∈ A) : outN D V x ⊆ A ∪ W := by
    intro y yo
    obtain ⟨i,le,yi⟩ := bfs_step free hu 1 le_rfl (by omega) x xa y yo
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · rw [bfs_zero,mem_singleton] at yi
      subst y
      exact (free u 2 (by decide) (by omega) ((bfs_depth 1 x xa).snoc hu (mem_outN.mp yo).2)).elim
    · exact mem_union_left _ yi
    · exact mem_union_right _ yi
  have fromA (z : ℕ) (zn : z ∈ N) : ∀ x ∈ A, ∃ l ≤ b, Walk D V x z l := by
    apply ExtTriangularTargets.every_reaches (c := r-1) (a := a) free degree av (by omega) wc.le heads _ (by rw [ac]; exact price)
    intro t
    obtain ⟨S,sc,card,path⟩ := ExtSeventhWide.target_growth free degree wv nv cw (by omega) three
      (fun _ yc => Yc_closed yc) zn (ExtFlatTopTail.bfs_parent hu (by decide : 1 ≤ 2) zn)
      ((min_le_right t (r-1)).trans core)
    exact ⟨S,sc.trans cw,card,fun y ys => by obtain ⟨l,le,road⟩ := path y ys; exact ⟨l,le.trans (min_le_left _ _),road⟩⟩
  have ancestor (j : ℕ) (j3 : 3 ≤ j) : ∀ v ∈ L j, ∃ z ∈ N, Walk D V z v (j-3) := by
    induction j, j3 using Nat.le_induction with
    | base => exact fun v vm => ⟨v,vm,.refl _⟩
    | succ j hi ih =>
      intro v vm
      obtain ⟨w,wm,wv'⟩ := ExtFlatTopTail.bfs_parent hu (by omega) vm
      obtain ⟨z,zn,path⟩ := ih w wm
      exact ⟨z,zn,by simpa only [show j+1-3=(j-3)+1 by omega] using path.snoc (bfs_sub hu _ vm) wv'⟩
  obtain ⟨G,gw,gc,gb⟩ : ∃ G ⊆ W, G.card=p ∧
      ∀ j, 3 ≤ j → j ≤ k+1 → ∀ v ∈ L j, ∀ x ∈ G, D v x ≠ true := by
    by_cases acyclic : QFree D C W.card
    · obtain ⟨G,sub,card,blind⟩ := ExtFirstShellDiscount.protected_in_core free hu degree cw acyclic
        (by omega) (card_le_card cw) (by omega : p ≤ C.card) (fun _ yc => Yc_closed yc) three
      exact ⟨G,sub.trans cw,card,fun j low hi => blind j low (by omega)⟩
    · have long : W.card=q+1 := by
        by_contra ne
        apply acyclic
        intro x l l1 lim walk
        exact free x l l1 (by omega) (walk.mono (cw.trans wv))
      obtain ⟨G,sub,card,reach⟩ := ExtNextReturnCycle.cyclic_cover (p := p) free degree (by omega)
        wv nv cw long three (fun _ yc => Yc_closed yc)
        (fun _ zn => ExtFlatTopTail.bfs_parent hu (by decide : 1 ≤ 2) zn) acyclic (by omega)
      refine ⟨G,sub,card,?_⟩
      intro j jl jh v vj x xg arc
      obtain ⟨z,zn,path⟩ := ancestor j jl v vj
      obtain ⟨l,le,hit⟩ := reach x xg z zn
      exact free x _ (by omega) (by omega) ((hit.append path).snoc (wv (sub xg)) arc)
  let H := A ∪ (T ∪ G)
  have sw : T ∪ G ⊆ W := union_subset tw gw
  have enough : r+p ≤ H.card := by
    have dis := (bfs_disj (D := D) (V := V) (u := u) 1 2 (by decide)).mono_right sw
    have part := card_le_card (show G ⊆ T∪G from subset_union_right)
    change r+p ≤ (A ∪ (T∪G)).card
    rw [card_union_of_disjoint dis,ac]
    omega
  have later {j v} (lo : 3 ≤ j) (hi : j ≤ k+1) (vj : v ∈ L j) : ∀ x ∈ H, D v x ≠ true := by
    intro x xh vx
    obtain ⟨z,zn,path⟩ := ancestor j lo v vj
    rcases mem_union.mp xh with xa | rest
    · obtain ⟨l,le,hit⟩ := fromA z zn x xa
      exact free x _ (by omega) (by omega) ((hit.append path).snoc (av xa) vx)
    · rcases mem_union.mp rest with xt | xg
      · obtain ⟨y,ya,l,le,xy⟩ := tail_to_first free hu (by omega) (by change T.card ≤ q; omega) xt
        change l ≤ T.card at le
        obtain ⟨m,mt,yz⟩ := fromA z zn y ya
        exact free x _ (by omega) (by omega) (((xy.append yz).append path).snoc (wv (tw xt)) vx)
      · exact gb j lo hi v vj x xg vx
  apply ExtRowWideDiscount.row_floor (H := H) free hu degree kq _ d1 h1 allow _ rfl
    (fun j lo hi v vm => later (by omega) hi vm) top keep fit ch
  · omega
  · intro j j1 jk v vm keepv
    rcases (show j=1 ∨ j=2 ∨ 3 ≤ j by omega) with rfl | rfl | laterj
    · exact (keepv (mem_union_left _ vm)).elim
    · have vt : v ∉ T := fun vt => keepv (mem_union_right _ (mem_union_left _ vt))
      have vc : v ∈ C := mem_sdiff.mpr ⟨vm,vt⟩
      have sub : outN D H v ⊆ G := by
        intro y yh
        obtain ⟨ym,arc⟩ := mem_outN.mp yh
        have vy : y ∈ V := by
          rcases mem_union.mp ym with ya | yw
          · exact av ya
          · exact wv (sw yw)
        rcases mem_union.mp (Yc_closed vc (mem_outN.mpr ⟨vy,arc⟩)) with yc | yn
        · rcases mem_union.mp ym with ya | more
          · exact (disjoint_left.mp (bfs_disj 1 2 (by decide)) ya (cw yc)).elim
          · exact (mem_union.mp more).resolve_left (mem_sdiff.mp yc).2
        · rcases mem_union.mp ym with ya | yw
          · exact (disjoint_left.mp (bfs_disj 1 3 (by decide)) ya yn).elim
          · exact (disjoint_left.mp (bfs_disj 2 3 (by decide)) (sw yw) yn).elim
      have := card_le_card sub
      omega
    · have empty : outN D H v=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
        later laterj (by omega) vm x (mem_outN.mp hx).1 (mem_outN.mp hx).2)
      rw [empty,card_empty]
      omega
  · intro x hx
    rcases mem_union.mp hx with xa | xw
    · exact mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,xa⟩
    · exact mem_biUnion.mpr ⟨2,mem_Icc.mpr ⟨by decide,by omega⟩,sw xw⟩

#print axioms tail_to_first
#print axioms triangular_floor
end LeanCH.BR.ExtTriangularDiscount
