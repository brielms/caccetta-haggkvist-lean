import checkpoints.laws_external_20261130.results.ext_wide_top_core
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace LeanCH.BR.ExtSeparatedCycle
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6

/-- A raw return reaches two rows of the preceding shell. Each of those
rows misses its returning vertex. No other vertex can reach it inside the
flat shell, since a row with only one omission must hit one of the two. -/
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

private theorem flat_return_access {D : CH.Digraph} {V : Finset ℕ} {u q r w : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (w2 : 2 ≤ w) (half : w ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < w → (bfs D V u i).card = r)
    {b : ℕ} (bm : b ∈ bfs D V u (w + 1)) (bad : ¬ClaudeLawS2.NT D V (bfs D V u) (w+1) b) :
    ∃ p ∈ bfs D V u w, ∃ n, 0<n ∧ n+2 ≤ q ∧ n ≤ w+2 ∧ Walk D V b p n := by
  classical
  obtain ⟨x,xo,old⟩ := not_subset.mp bad
  obtain ⟨j,upper,xj⟩ := bfs_step free hu (w+1) (by omega) (by omega) b bm x xo
  have bj : Walk D V b x 1 := .step (mem_outN.mp xo).1 (mem_outN.mp xo).2 (.refl _)
  have le : j ≤ w := by
    by_contra! high
    rcases (show j=w+1 ∨ j=w+1+1 by omega) with rfl | rfl
    · exact old (mem_union_left _ xj)
    · exact old (mem_union_right _ xj)
  by_cases zero : j=0
  · subst j
    rw [bfs_zero,mem_singleton] at xj
    subst x
    exact (free u _ (by omega) (by omega) ((bfs_depth _ b bm).append bj)).elim
  by_cases same : j=w
  · subst j
    exact ⟨x,xj,1,by decide,by omega,by omega,bj⟩
  obtain ⟨p,pm,n,nt,xp⟩ := ExtWideTopCore.flat_prefix_exit free hu deg (by omega) rq
    (by omega) flat (by omega) (by omega) xj
  exact ⟨p,pm,_,by omega,by omega,by omega,bj.append xp⟩

/-- With one intervening flat layer, a cycle in the wide layer prevents
the dip itself. The intervening tail closure occupies at most (r+1)/2. -/
theorem cyclic_interval_bound {D : CH.Digraph} {V : Finset ℕ} {u q r w : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (w2 : 2 ≤ w) (half : w ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < w → (bfs D V u i).card = r)
    (wide : (bfs D V u w).card = r + 1) (middle : (bfs D V u (w + 1)).card = r)
    (cyclic : ¬QFree D (bfs D V u w) (r+1)) :
    (q-w-2)*(Tl D V (bfs D V u) (w+1)).card ≤ r+1 := by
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
  have proper := (ExtWideTopCore.wide_top_half_floor free hu deg r10 rq w2 half flat wide).1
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
  let m := q-w-2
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
    obtain ⟨p,pm,n,pos,budget,short,path⟩ := flat_return_access free hu deg r10 rq w2 half flat bm bad
    exact ⟨p,pm,n,pos,budget,by dsimp [m]; omega,path⟩)
  rwa [cw] at charge

/-- The cyclic interval bound forces the full successor after an intervening flat. -/
theorem cyclic_wide_separated_floor {D : CH.Digraph} {V : Finset ℕ} {u q r w : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (w2 : 2 ≤ w) (half : w ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < w → (bfs D V u i).card = r)
    (wide : (bfs D V u w).card = r + 1) (middle : (bfs D V u (w + 1)).card = r)
    (cyclic : ¬QFree D (bfs D V u w) (r+1)) :
    2*(Tl D V (bfs D V u) (w+1)).card ≤ r+1 ∧ r ≤ (bfs D V u (w+2)).card := by
  have bound := cyclic_interval_bound free hu deg r10 rq w2 half flat wide middle cyclic
  have two : 2 ≤ q-w-2 := by omega
  have cap := (Nat.mul_le_mul_right (Tl D V (bfs D V u) (w+1)).card two).trans bound
  exact ⟨cap,ExtLayerTailBounds.floor_of_proper_tail free hu deg (middle.le.trans rq)
    (by rw [middle]; omega)⟩

/-- A separated dip at gap two forces an acyclic wide layer. -/
theorem separated_two_requires_rank {D : CH.Digraph} {V : Finset ℕ} {u q r w : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (w2 : 2 ≤ w) (half : w ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < w → (bfs D V u i).card = r)
    (wide : (bfs D V u w).card = r + 1) (middle : (bfs D V u (w + 1)).card = r)
    (dip : (bfs D V u (w + 2)).card < r) :
    ∃ rank : ℕ → ℕ, ∀ x ∈ bfs D V u w, ∀ y ∈ bfs D V u w, D x y=true → rank x<rank y := by
  apply ExtTightDipAndWindow.exists_rank _ (q := r+1) ?_ wide.le
  by_contra cyclic
  exact dip.not_ge (cyclic_wide_separated_floor free hu deg r10 rq w2 half flat wide middle cyclic).2

#print axioms cyclic_interval_bound
#print axioms cyclic_wide_separated_floor
#print axioms separated_two_requires_rank
end LeanCH.BR.ExtSeparatedCycle
