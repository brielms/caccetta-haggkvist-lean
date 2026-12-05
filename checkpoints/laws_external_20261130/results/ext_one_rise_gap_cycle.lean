import checkpoints.laws_external_20261130.results.ext_two_unit_frontier
import checkpoints.laws_external_20261130.results.ext_separated_cycle

namespace LeanCH.BR.ExtOneRiseCycle
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6 ExtMarkedPuncture

private theorem charge_tail {D : CH.Digraph} {V W : Finset ℕ} {L : ℕ → Finset ℕ} {k q m : ℕ}
    (free : QFree D V q) (sub : L k ⊆ V) (wv : W ⊆ V)
    (block : ∀ p ∈ W, ∃ Z ⊆ W, Z.card = m ∧ ∀ v ∈ Z, ∃ l, l < m ∧ Walk D W p v l)
    (sparse : ∀ p ∈ W, ((L k).filter (fun b => D p b ≠ true)).card ≤ 1)
    (access : ∀ b ∈ L k, ¬ClaudeLawS2.NT D V L k b →
      ∃ p ∈ W, ∃ n, 0 < n ∧ n + 2 ≤ q ∧ n + m ≤ q ∧ Walk D V b p n) :
    m*(Tl D V L k).card ≤ W.card := by
  classical
  let T := Tl D V L k
  let miss := fun (p b : ℕ) => D p b ≠ true
  have two (z : ℕ) (zt : z ∈ T) : m ≤ (W.bipartiteBelow miss z).card := by
    obtain ⟨zm,b,bm,n,path,bad⟩ := mem_Tl.mp zt
    obtain ⟨p,pm,s,sp,budget,more,bp⟩ := access b bm bad
    have pb : D p b ≠ true := fun e => free b _ (by omega) (by omega) (bp.snoc (sub bm) e)
    have equal : z=b := by
      cases n with
      | zero => exact ExtTightDipAndWindow.walk_zero path
      | succ n =>
        obtain ⟨v,zv,bm',vb⟩ := path.unsnoc
        have vm : v ∈ L k := zv.end_mem_or.elim (fun e => e ▸ zm) id
        have pv : D p v ≠ true := fun e => free b _ (by omega) (by omega)
          ((bp.snoc (sub vm) e).snoc (sub bm) vb)
        have single := card_le_one.mp (sparse p pm) v (mem_filter.mpr ⟨vm,pv⟩)
          b (mem_filter.mpr ⟨bm,pb⟩)
        subst v
        exact (loopfree free (by omega) (sub bm) vb).elim
    subst z
    obtain ⟨Z,zw,zc,reach⟩ := block p pm
    rw [← zc]
    apply card_le_card
    intro v vm
    obtain ⟨l,lm,pv⟩ := reach v vm
    exact mem_filter.mpr ⟨zw vm,fun vb => free b _ (by omega) (by omega)
      ((bp.append (pv.mono wv)).snoc (sub bm) vb)⟩
  have one (p : ℕ) (pm : p ∈ W) : (T.bipartiteAbove miss p).card ≤ 1 := by
    exact (card_le_card (filter_subset_filter _ (show T ⊆ L k from Tl_sub))).trans (sparse p pm)
  calc
    m*T.card = ∑ _ ∈ T, m := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ T, (W.bipartiteBelow miss z).card := sum_le_sum two
    _ = ∑ p ∈ W, (T.bipartiteAbove miss p).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := T) miss).symm
    _ ≤ ∑ _ ∈ W, 1 := sum_le_sum one
    _ = W.card := by simp

/-- A cyclic unit rise followed by a flat has a full successor whenever
its earlier puncture has three-step access and its own tail is proper. -/
theorem cycle_flat_floor {D : CH.Digraph} {V : Finset ℕ} {u q r w : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r4 : 4 ≤ r) (rq : r ≤ q) (q6 : 6 ≤ q) (w2 : 2 ≤ w) (wq : w + 2 ≤ q)
    (early : (puncture D V u (w - 1)).card ≤ 2 * r+1)
    (proper : (Tl D V (bfs D V u) w).card < (bfs D V u w).card)
    (wide : (bfs D V u w).card = r + 1) (middle : (bfs D V u (w + 1)).card = r)
    (cyclic : ¬QFree D (bfs D V u w) (r+1)) : r ≤ (bfs D V u (w+2)).card := by
  classical
  let L := bfs D V u
  let W := L w
  let A := L (w+1)
  have wv : W ⊆ V := bfs_sub hu _
  have av : A ⊆ V := bfs_sub hu _
  have cw : W.card=r+1 := wide
  obtain ⟨c,g,g1,lg,wc⟩ : ∃ c g, 1 ≤ g ∧ g ≤ r+1 ∧ Walk D W c c g := by
    by_contra no
    push Not at no
    exact cyclic (fun c g g1 gmax => no c g g1 gmax)
  have eq : g=r+1 := by
    by_contra ne
    exact free c g g1 (by omega) (wc.mono wv)
  have minimal : ∀ c n, 1 ≤ n → n<g → ¬Walk D W c c n :=
    fun c n n1 ng path => free c n n1 (by omega) (path.mono wv)
  obtain ⟨F,_,per,arc⟩ := ExtTightDipAndWindow.periodic_of_closed (by omega) wc
  have fm (i : ℕ) : F i ∈ W := by
    have p := (arc (i+g-1)).1
    rwa [show i+g-1+1=i+g by omega,per] at p
  have covers : (range g).image F=W := eq_of_subset_of_card_le
    (by intro p hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp; exact fm i)
    (by rw [ExtTightDipAndWindow.cycle_card arc minimal per (by omega)]; omega)
  have index (p : ℕ) (pm : p ∈ W) : ∃ i, i<g ∧ F i=p := by
    rw [← covers] at pm
    obtain ⟨i,im,ip⟩ := mem_image.mp pm
    exact ⟨i,mem_range.mp im,ip⟩
  have closed (p : ℕ) (pm : p ∈ W) : outN D V p ⊆ W ∪ A := by
    by_contra bad
    have all : W ⊆ Tl D V L w := by
      intro z zm
      obtain ⟨i,ig,rfl⟩ := index z zm
      obtain ⟨j,_,rfl⟩ := index p pm
      have path := ExtTightDipAndWindow.F_walk arc i (j+g-i)
      rw [show i+(j+g-i)=j+g by omega,per] at path
      exact mem_Tl.mpr ⟨zm,_,pm,_,path,bad⟩
    exact (not_le_of_gt proper) (card_le_card all)
  let m := 2
  have qr : q=r := by
    by_contra h
    exact free c g g1 (by omega) (wc.mono wv)
  have block (p : ℕ) (pm : p ∈ W) :
      ∃ Z ⊆ W, Z.card=m ∧ ∀ v ∈ Z, ∃ l, l<m ∧ Walk D W p v l := by
    obtain ⟨i,_,rfl⟩ := index p pm
    let Z := (range m).image fun j => F (i+j)
    refine ⟨Z,?_,?_,?_⟩
    · intro x xm
      obtain ⟨j,_,rfl⟩ := mem_image.mp xm
      exact fm _
    · change ((range m).image (fun j => F (i+j))).card=m
      rw [card_image_of_injOn,card_range]
      intro x hx y hy eqF
      have xm := mem_range.mp hx
      have ym := mem_range.mp hy
      change F (i+x)=F (i+y) at eqF
      have mg : m ≤ g := by dsimp [m]; omega
      rcases lt_trichotomy x y with lt | eq | gt
      · exact (F_inj arc minimal (by omega : i+x < i+y) (by omega) eqF).elim
      · exact eq
      · exact (F_inj arc minimal (by omega : i+y < i+x) (by omega) eqF.symm).elim
    · intro x xm
      obtain ⟨j,jm,rfl⟩ := mem_image.mp xm
      exact ⟨j,mem_range.mp jm,F_walk arc i j⟩
  have sparse (p : ℕ) (pm : p ∈ W) : (A.filter (fun b => D p b ≠ true)).card ≤ 1 := by
    obtain ⟨i,ig,rfl⟩ := index p pm
    let M := A.filter (fun b => D (F i) b=true)
    have contain : outN D V (F i) ⊆ insert (F (i+1)) M := by
      intro z zo
      rcases mem_union.mp (closed _ pm zo) with zw | za
      · obtain ⟨d,d1,d2,e⟩ := ExtTightDipAndWindow.F_reach arc minimal per ig (index z zw)
          (.step zw (mem_outN.mp zo).2 (.refl z)) (by decide : 1 ≤ 1)
        obtain rfl : d=1 := by omega
        exact mem_insert.mpr (Or.inl e.symm)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨za,(mem_outN.mp zo).2⟩)
    have cap := (deg _ (wv pm)).trans ((card_le_card contain).trans (card_insert_le _ _))
    have parts : M.card+(A.filter (fun b => D (F i) b ≠ true)).card=A.card :=
      card_filter_add_card_filter_not _
    have size : A.card=r := middle
    omega
  have charge := charge_tail (k := w+1) free av wv block sparse (by
    intro b bm bad
    obtain ⟨x,xo,old⟩ := not_subset.mp bad
    obtain ⟨j,upper,xj⟩ := bfs_step free hu (w+1) (by omega) (by omega) b bm x xo
    have bj : Walk D V b x 1 := .step (mem_outN.mp xo).1 (mem_outN.mp xo).2 (.refl _)
    have jl : j ≤ w := by
      by_contra! hi
      rcases (show j=w+1 ∨ j=w+1+1 by omega) with rfl | rfl
      · exact old (mem_union_left _ xj)
      · exact old (mem_union_right _ xj)
    by_cases zero : j=0
    · subst j
      rw [bfs_zero,mem_singleton] at xj
      subst x
      exact (free u _ (by omega) (by omega) ((bfs_depth _ b bm).append bj)).elim
    by_cases eq : j=w
    · subst j
      exact ⟨x,xj,1,by decide,by omega,by dsimp [m]; omega,bj⟩
    let U := puncture D V u (w-1)
    have uv : U ⊆ V := by
      intro y hy
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
      exact bfs_sub hu i h
    have stay (v : ℕ) (vu : v ∈ U) : outN D V v ⊆ U∪W := by
      intro y hy
      have inext := puncture_step (k := w-1) free hu (by omega) vu hy
      rw [puncture_succ] at inext
      simpa only [show w-1+1=w by omega] using inext
    obtain ⟨p,pm,l,ll,xp⟩ := ExtTwoUnitFrontier.escape_one_extra free r4 rq uv wv deg early stay
      (show x ∈ U from mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,xj⟩)
    exact ⟨p,pm,1+l,by omega,by omega,by dsimp [m]; omega,bj.append xp⟩)
  change 2*(Tl D V L (w+1)).card ≤ W.card at charge
  have size : (L (w+1)).card=r := middle
  exact ExtLayerTailBounds.floor_of_proper_tail free hu deg (middle.le.trans rq) (by
    change (Tl D V L (w+1)).card<(L (w+1)).card
    omega)

#print axioms cycle_flat_floor
end LeanCH.BR.ExtOneRiseCycle
