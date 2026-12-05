import checkpoints.laws_external_20261130.results.ext_diagonal_flat_core
import checkpoints.laws_external_20261130.results.ext_reach_power

namespace LeanCH.BR.ExtWideTopCore
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6 ExtUniformFar

/-- If missing P forces m forward rank positions at each step, a path
hits P within t steps as soon as its starting rank has less than m*t room. -/
private theorem ranked_hit {D : CH.Digraph} {V A B P : Finset ℕ} {r m : ℕ}
    {rank : ℕ → ℕ} (order : ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y)
    (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B) (deg : ∀ x ∈ A, r ≤ (outN D V x).card)
    (price : (B \ P).card + m ≤ r) (mpos : 0 < m) :
    ∀ t a, a ∈ A → (above rank A a).card < m*t →
      ∃ z ∈ P, Near D V a t z := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro a aA room
    by_cases hit : ∃ z ∈ P, z ∈ outN D V a
    · obtain ⟨z,zP,az⟩ := hit
      exact ⟨z,zP,1,by omega,.step (mem_outN.mp az).1 (mem_outN.mp az).2 (.refl z)⟩
    have split : outN D V a ⊆ (outN D V a ∩ A) ∪ (B \ P) := by
      intro z az
      rcases mem_union.mp (rows a aA az) with za | zb
      · exact mem_union_left _ (mem_inter.mpr ⟨az,za⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨zb,fun zP => hit ⟨z,zP,az⟩⟩)
    have counts := (card_le_card split).trans (card_union_le _ _)
    have degree := deg a aA
    have heads : m ≤ (outN D V a ∩ A).card := by omega
    obtain ⟨w,hw,drop⟩ := exists_head rank (X := A) (x := a) inter_subset_right
      (card_pos.mp (mpos.trans_le heads))
      (fun v hv => order a aA v (mem_inter.mp hv).2 (mem_outN.mp (mem_inter.mp hv).1).2)
    rw [Nat.mul_succ] at room
    obtain ⟨z,zP,n,nt,path⟩ := ih w (mem_inter.mp hw).2 (by omega)
    have aw := mem_outN.mp (mem_inter.mp hw).1
    exact ⟨z,zP,n+1,by omega,.step aw.1 aw.2 path⟩

/-- Vertices of a shell that reach a fixed endpoint without leaving the shell. -/
noncomputable def ancestors (D : CH.Digraph) (B : Finset ℕ) (b : ℕ) : Finset ℕ := by
  classical exact B.filter fun x => ∃ n, Walk D B x b n

private noncomputable def within (D : CH.Digraph) (B : Finset ℕ) (b t : ℕ) : Finset ℕ := by
  classical exact B.filter fun x => Near D B x t b

private theorem within_sub {D B b t} : within D B b t ⊆ ancestors D B b := by
  classical
  intro x hx
  obtain ⟨xB,n,_,w⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xB,n,w⟩

private theorem within_growth {D B b} (hb : b ∈ B) (t : ℕ) :
    min (ancestors D B b).card (t+1) ≤ (within D B b t).card := by
  classical
  induction t with
  | zero =>
    have mem : b ∈ within D B b 0 := mem_filter.mpr ⟨hb,0,le_rfl,.refl b⟩
    exact (min_le_right _ _).trans (card_pos.mpr ⟨b,mem⟩)
  | succ t ih =>
    have inc : within D B b t ⊆ within D B b (t+1) := by
      intro x hx
      obtain ⟨xm,n,nt,w⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xm,n,by omega,w⟩
    by_cases eq : within D B b (t+1) ⊆ within D B b t
    · have pull {x z n} (w : Walk D B x z n) :
          x ∈ B → z ∈ within D B b t → x ∈ within D B b t := by
        induction w with
        | refl => exact fun _ h => h
        | step ym xy _ ihw =>
          intro xm hz
          obtain ⟨_,n,nt,path⟩ := mem_filter.mp (ihw ym hz)
          exact eq (mem_filter.mpr ⟨xm,n+1,by omega,.step ym xy path⟩)
      apply (min_le_left _ _).trans (card_le_card ?_)
      intro x hx
      obtain ⟨xm,n,w⟩ := mem_filter.mp hx
      exact inc (pull w xm (mem_filter.mpr ⟨hb,0,by omega,.refl b⟩))
    · have grow := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun h => eq h.ge⟩)
      omega

/-- A raw return at b must avoid short paths from its destination through A
to distinct in-layer ancestors of b. -/
private theorem return_cap_width {D : CH.Digraph} {V A B : Finset ℕ} {b q r m t j a : ℕ}
    {rank : ℕ → ℕ} (free : QFree D V q) (bv : B ⊆ V) (hb : b ∈ B)
    (order : ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y)
    (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B) (deg : ∀ x ∈ A, r ≤ (outN D V x).card)
    (am : a ∈ A) {s : ℕ} (ba : Walk D V b a s) (sp : 0 < s)
    (budget : s + t + j ≤ q) (capacity : A.card ≤ m * t) (mpos : 0 < m) (priceBound : B.card + m ≤ r + (j + 1)) :
    (ancestors D B b).card ≤ j := by
  classical
  by_contra! large
  let P := within D B b j
  have count := within_growth (D := D) hb j
  change min _ _ ≤ P.card at count
  have PS : P ⊆ B := filter_subset _ _
  rw [min_eq_right large] at count
  have rem := card_sdiff_add_card_eq_card PS
  have price : (B \ P).card+m ≤ r := by omega
  obtain ⟨x,xP,n,nt,ax⟩ := ranked_hit order rows deg price mpos t a am
    ((above_card_lt (h := rank) am).trans capacity)
  obtain ⟨_,k,kj,xb⟩ := mem_filter.mp xP
  exact free b (s+n+k) (by omega) (by omega) ((ba.append ax).append (xb.mono bv))

private theorem return_cap {D : CH.Digraph} {V A B : Finset ℕ} {b q r m t j a : ℕ}
    {rank : ℕ → ℕ} (free : QFree D V q) (bv : B ⊆ V) (hb : b ∈ B)
    (order : ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y)
    (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B) (deg : ∀ x ∈ A, r ≤ (outN D V x).card)
    (width : B.card ≤ r + 1) (am : a ∈ A) {s : ℕ} (ba : Walk D V b a s) (sp : 0 < s)
    (budget : s + t + j ≤ q) (capacity : A.card ≤ m * t) (mpos : 0 < m) (mj : m ≤ j) :
    (ancestors D B b).card ≤ j := by
  exact return_cap_width free bv hb order rows deg am ba sp budget capacity mpos (by omega)

private noncomputable def safe (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ)
    (i : ℕ) : Finset ℕ := by
  classical exact (L i).filter (ClaudeLawS2.NT D V L i)

section Prefix
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
variable (H : ClaudeLawS2.DiagH D V L q r k u)
include H

private theorem another {i z : ℕ} (i1 : 1 ≤ i) (ik : i < k) (zm : z ∈ L i) :
    ∃ v ∈ L i, v ≠ z := by
  have width := H.size i i1 ik
  have r3 := H.r3
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((L i).erase z).card by
    rw [card_erase_of_mem zm]; omega)
  exact ⟨v,(mem_erase.mp hv).2,(mem_erase.mp hv).1⟩

private theorem safe_rows {i x : ℕ} (i1 : 1 ≤ i) (ik : i < k) (hx : x ∈ safe D V L i) :
    outN D V x ⊆ safe D V L i ∪ L (i+1) := by
  classical
  obtain ⟨xm,nt⟩ := mem_filter.mp hx
  intro z hz
  rcases mem_union.mp (nt hz) with zm | zn
  · apply mem_union_left
    apply mem_filter.mpr
    refine ⟨zm,?_⟩
    by_contra bad
    obtain ⟨_,_,_,_,blind,_⟩ := H.tail_facts i i1 ik z zm bad
    exact blind x xm (fun e => bad (e ▸ nt)) (mem_outN.mp hz).2
  · exact mem_union_right _ zn

private theorem safe_step {i x : ℕ} (i1 : 1 ≤ i) (ik : i + 1 < k) (hx : x ∈ safe D V L i) :
    ∃ z ∈ safe D V L (i+1), D x z = true := by
  classical
  obtain ⟨xm,nt⟩ := mem_filter.mp hx
  by_cases clean : ∀ z ∈ L (i+1), ClaudeLawS2.NT D V L (i+1) z
  · by_contra! none
    have sub : outN D V x ⊆ (L i).erase x := by
      intro z hz
      rcases mem_union.mp (nt hz) with zm | zn
      · exact mem_erase.mpr ⟨fun e => loopfree H.free (by have := H.r3; have := H.rq; omega)
          (H.sub i xm) (e ▸ (mem_outN.mp hz).2),zm⟩
      · exact (none z (mem_filter.mpr ⟨zn,clean z zn⟩) (mem_outN.mp hz).2).elim
    have le := (H.quota i i1 (by omega) x xm).trans (card_le_card sub)
    rw [card_erase_of_mem xm,H.size i i1 (by omega)] at le
    have := H.r3
    omega
  · push Not at clean
    obtain ⟨s,sm,bad⟩ := clean
    obtain ⟨_,_,fan,others,_,_⟩ := H.tail_facts (i+1) (by omega) ik s sm bad
    obtain ⟨z,zm,ne⟩ := another H (by omega) ik sm
    exact ⟨z,mem_filter.mpr ⟨zm,others z zm ne⟩,fan x (by simpa using xm) z zm ne⟩

private theorem safe_march {i j x : ℕ} (i1 : 1 ≤ i) (ij : i ≤ j) (jk : j < k)
    (hx : x ∈ safe D V L i) : ∃ z ∈ safe D V L j, Walk D V x z (j-i) := by
  classical
  induction j, ij using Nat.le_induction with
  | base => exact ⟨x,hx,by simpa using (Walk.refl (D := D) (W := V) x)⟩
  | succ j ij ih =>
    obtain ⟨v,hv,w⟩ := ih (by omega)
    obtain ⟨z,hz,vz⟩ := safe_step H (by omega) jk hv
    refine ⟨z,hz,?_⟩
    rw [show j+1-i=(j-i)+1 by omega]
    exact w.snoc (H.sub _ (mem_filter.mp hz).1) vz

/-- Every raw return can reach the safe part of the previous flat layer.
The bound counts the initial backward arc. -/
private theorem return_access
    (pred : ∀ i, 1 ≤ i → i < k → ∀ z ∈ L (i + 1), ∃ p ∈ L i, D p z = true)
    (k2 : 2 ≤ k) (q4 : 4 ≤ q) {b : ℕ} (bm : b ∈ L k) (bad : ¬ClaudeLawS2.NT D V L k b) :
    ∃ a ∈ safe D V L (k-1), ∃ s, 0 < s ∧ s ≤ k-1 ∧ Walk D V b a s := by
  classical
  obtain ⟨y,byEdge,j,j1,jk,ym⟩ := H.tail_back (by omega) le_rfl bm bad
  have byWalk : Walk D V b y 1 := .step (mem_outN.mp byEdge).1 (mem_outN.mp byEdge).2 (.refl y)
  have finish {i z n} (i1 : 1 ≤ i) (ik : i < k) (hz : z ∈ safe D V L i)
      (path : Walk D V b z n) (pos : 0 < n) (cost : n ≤ i) :
      ∃ a ∈ safe D V L (k-1), ∃ s, 0 < s ∧ s ≤ k-1 ∧ Walk D V b a s := by
    obtain ⟨a,am,w⟩ := safe_march H i1 (show i ≤ k-1 by omega) (by omega) hz
    exact ⟨a,am,_,by omega,by omega,path.append w⟩
  by_cases good : ClaudeLawS2.NT D V L j y
  · exact finish j1 jk (mem_filter.mpr ⟨ym,good⟩) byWalk (by decide) j1
  obtain ⟨j2,_,fan,others,_,w,wm,yw⟩ := H.tail_facts j j1 jk y ym good
  have repair (z : ℕ) (zm : z ∈ L j) (ne : z ≠ y) : Walk D V y z 2 :=
    .step (H.sub _ wm) yw (.step (H.sub _ zm) (fan w wm z zm ne) (.refl z))
  by_cases j3 : 3 ≤ j
  · obtain ⟨z,zm,ne⟩ := another H j1 jk ym
    exact finish j1 jk (mem_filter.mpr ⟨zm,others z zm ne⟩)
      (byWalk.append (repair z zm ne)) (by decide) j3
  have je : j=2 := by omega
  subst j
  obtain ⟨p,pm,py⟩ := pred 1 le_rfl (by omega) y ym
  have pyban : ¬D y p = true := fun yp => H.free y 2 (by decide) (by omega)
    (.step (H.sub _ pm) yp (.step (H.sub _ ym) py (.refl y)))
  have some_head : ∃ z ∈ outN D V y, z ∈ L 2 ∨ z ∈ L 3 := by
    by_contra! no
    have sub : outN D V y ⊆ (L 1).erase p := by
      intro z hz
      obtain ⟨i,ile,zi⟩ := H.step 2 (by decide) (by omega) y ym z hz
      have one : i=1 := by
        rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl | e | rfl | rfl
        · exact (H.noRoot (by decide) (by omega) ym hz zi).elim
        · exact e
        · exact ((no z hz).1 zi).elim
        · exact ((no z hz).2 zi).elim
      exact mem_erase.mpr ⟨fun e => pyban (e ▸ (mem_outN.mp hz).2),one ▸ zi⟩
    have cap := (H.quota 2 (by decide) jk y ym).trans (card_le_card sub)
    rw [card_erase_of_mem pm,H.size 1 le_rfl (by omega)] at cap
    have := H.r3
    omega
  obtain ⟨z,zy,z2 | z3⟩ := some_head
  · have ne : z ≠ y := fun e => loopfree H.free (by omega) (H.sub _ ym) (e ▸ (mem_outN.mp zy).2)
    exact finish (by decide) jk (mem_filter.mpr ⟨z2,others z z2 ne⟩)
      (byWalk.snoc (mem_outN.mp zy).1 (mem_outN.mp zy).2) (by decide) (by decide)
  · by_cases more : 3 < k
    · have zg : ClaudeLawS2.NT D V L 3 z := by
        by_contra nz
        exact good ((H.tail_facts 3 (by decide) more z z3 nz).2.1 y ym)
      exact finish (by decide) more (mem_filter.mpr ⟨z3,zg⟩)
        (byWalk.snoc (mem_outN.mp zy).1 (mem_outN.mp zy).2) (by decide) (by decide)
    · have ke : k=3 := by omega
      obtain ⟨v,vm,vb⟩ := pred 2 (by decide) jk b (by simpa [ke] using bm)
      by_cases eq : v=y
      · subst v
        exact (H.free b 2 (by decide) (by omega) (byWalk.snoc (H.sub _ bm) vb)).elim
      · exact (H.free b 4 (by decide) q4
          ((byWalk.append (repair v vm eq)).snoc (H.sub _ bm) vb)).elim
end Prefix

section BFS
variable {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
variable (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
variable (r3 : 3 ≤ r) (rq : r ≤ q) (kr : k + 1 ≤ r)
variable (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
include free hu deg r3 rq kr flat

private theorem bfs_diag : ClaudeLawS2.DiagH D V (bfs D V u) q r k u :=
  ⟨free,bfs_sub hu,r3,rq,kr,fun i _ => bfs_depth i,flat,
   fun i _ _ v vi => deg v (bfs_sub hu i vi),fun i i1 ik => bfs_step free hu i i1 (by omega)⟩

/-- A numerical budget for the number of ancestors in the top layer of an
individual backward vertex. Both the depth and the target count are free. -/
theorem wide_top_ancestor_budget (k2 : 2 ≤ k) (q4 : 4 ≤ q)
    (top : (bfs D V u k).card ≤ r + 1) {m t : ℕ} (mpos : 0 < m)
    (capacity : r ≤ m * t) (budget : k - 1 + t+m ≤ q)
    {b : ℕ} (bm : b ∈ bfs D V u k) (back : ¬ ClaudeLawS2.NT D V (bfs D V u) k b) :
    (ancestors D (bfs D V u k) b).card ≤ m := by
  classical
  let L := bfs D V u
  let A := safe D V L (k-1)
  have H := bfs_diag free hu deg r3 rq kr flat
  have a_sub : A ⊆ L (k-1) := filter_subset _ _
  have size : A.card ≤ r := (card_le_card a_sub).trans (flat (k-1) (by omega) (by omega)).le
  obtain ⟨h,up⟩ := ExtTightDipAndWindow.exists_rank A (free.mono_set (a_sub.trans (bfs_sub hu _)))
    (size.trans rq)
  obtain ⟨a,am,s,sp,st,ba⟩ := return_access H (fun _ i1 _ _ hz => ExtFlatTopTail.bfs_parent hu i1 hz)
    k2 q4 bm back
  have rows : ∀ x ∈ A, outN D V x ⊆ A ∪ L k := by
    intro x xm
    simpa only [show k-1+1=k by omega] using safe_rows H (by omega) (by omega) xm
  exact return_cap free (bfs_sub hu k) bm up rows (fun v vm => deg v (bfs_sub hu _ (a_sub vm)))
    top am ba sp (by omega) (size.trans capacity) mpos le_rfl

end BFS

/-- At most three in-layer ancestors per raw top tail throughout half depth. -/
theorem wide_top_ancestors_half {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r14 : 14 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card ≤ r + 1) {b : ℕ} (bm : b ∈ bfs D V u k)
    (back : ¬ ClaudeLawS2.NT D V (bfs D V u) k b) :
    (ancestors D (bfs D V u k) b).card ≤ 3 :=
  wide_top_ancestor_budget free hu deg (by omega) rq (by omega) flat k2 (by omega) top
    (t := (r+2)/3) (by decide) (by omega) (by omega) bm back

private theorem floor_from_access {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (kr : k + 1 ≤ r)
    (budget : 2 * (e + 3) ≤ q) (ancestorBudget : e + (r + 1) / 2 + 2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card = r + 1)
    (access : ∀ b ∈ bfs D V u k, ¬ClaudeLawS2.NT D V (bfs D V u) k b →
      ∃ a ∈ safe D V (bfs D V u) (k - 1), ∃ s, 0 < s ∧ s ≤ e ∧ Walk D V b a s) :
    (Tl D V (bfs D V u) k).card < (bfs D V u k).card ∧ r ≤ (bfs D V u (k+1)).card+1 := by
  classical
  let L := bfs D V u
  let A := safe D V L (k-1)
  let B := L k
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  have av : A ⊆ L (k-1) := filter_subset _ _
  have aSize : A.card ≤ r := (card_le_card av).trans (flat (k-1) (by omega) (by omega)).le
  obtain ⟨h,up⟩ := ExtTightDipAndWindow.exists_rank A (free.mono_set (av.trans (bfs_sub hu _)))
    (aSize.trans rq)
  have rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B := by
    intro x xm
    simpa only [show k-1+1=k by omega] using safe_rows H (by omega) (by omega) xm
  have bSize : B.card = r+1 := top
  have proper : (Tl D V L k).card < B.card := by
    by_contra! all
    have eq : Tl D V L k = B := eq_of_subset_of_card_le Tl_sub all
    obtain ⟨z,zm,sparse⟩ := ExtReachPower.power_two_traversals (T := B) (t := e+3) free
      (by omega) (card_pos.mp (by omega))
    have zt : z ∈ Tl D V L k := eq.symm ▸ zm
    obtain ⟨_,b,bm,n,path,back⟩ := mem_Tl.mp zt
    obtain ⟨a,am,s,sp,st,ba⟩ := access b bm back
    have two : (ancestors D B b).card ≤ 2 := return_cap free (bfs_sub hu k) bm up rows
      (fun v vm => deg v (bfs_sub hu _ (av vm))) top.le am ba sp
      (t := (r+1)/2) (by omega) (show A.card ≤ 2*((r+1)/2) by omega) (by decide) le_rfl
    have short : within D B b 1 = ancestors D B b := by
      apply eq_of_subset_of_card_le within_sub
      have bound : (ancestors D B b).card ≤ 1+1 := two
      exact (min_eq_left bound) ▸ (within_growth (D := D) (B := B) bm 1)
    have za : z ∈ ancestors D B b := mem_filter.mpr ⟨zm,n,path⟩
    obtain ⟨_,j,j1,zb⟩ := mem_filter.mp (short.symm ▸ za)
    let R := outN (ExtReachPower.power D V (e+3)) B z
    let P := B \ R
    have rs : R ⊆ B := fun _ hm => (mem_outN.mp hm).1
    have remain : (B \ P).card = R.card := by
      change (B \ (B \ R)).card = R.card
      rw [Finset.sdiff_sdiff_eq_self rs]
    have small : 2*R.card < B.card := sparse
    have price : (B \ P).card+(r+1)/2 ≤ r := by rw [remain]; omega
    have room := above_card_lt (X := A) (h := h) am
    obtain ⟨x,xP,l,l2,ax⟩ := ranked_hit up rows (fun v vm => deg v (bfs_sub hu _ (av vm)))
      price (by omega) 2 a am (by omega)
    have zx := ((zb.mono (bfs_sub hu k)).append ba).append ax
    have pos : 1 ≤ j+s+l := by omega
    have len : j+s+l ≤ e+3 := by omega
    have ne : z ≠ x := by
      rintro rfl
      exact free z _ pos (by omega) zx
    have edge : ExtReachPower.power D V (e+3) z x = true := by
      simpa only [ExtReachPower.power,decide_eq_true_eq] using
        (show z ≠ x ∧ ∃ t, 1 ≤ t ∧ t ≤ e+3 ∧ Walk D V z x t from ⟨ne,_,pos,len,zx⟩)
    exact (mem_sdiff.mp xP).2 (mem_outN.mpr ⟨(mem_sdiff.mp xP).1,edge⟩)
  refine ⟨proper,?_⟩
  by_contra! narrow
  have order := ExtLayerTailBounds.core_order_at_shortage free hu deg
    (ExtRowInduction.base_two (by omega)) (show (bfs D V u (k+1)).card+2 ≤ r by omega) proper
  omega

/-- A single wide top has proper tail closure and costs at most one unit
of next-layer width. No conditions are imposed on destinations of back arcs. -/
theorem wide_top_core_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (k2 : 2 ≤ k) (budget : 2 * k + 4 ≤ r)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card = r + 1) :
    (Tl D V (bfs D V u) k).card < (bfs D V u k).card ∧ r ≤ (bfs D V u (k+1)).card+1 := by
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  exact floor_from_access free hu deg (by omega) rq k2 (by omega) (e := k-1) (by omega)
    (by omega) flat top (fun _ bm back => return_access H
      (fun _ i1 _ _ hz => ExtFlatTopTail.bfs_parent hu i1 hz) k2 (by omega) bm back)

private theorem parent_chain {D : CH.Digraph} {V : Finset ℕ} {u j k : ℕ}
    (hu : u ∈ V) (j1 : 1 ≤ j) (jk : j ≤ k) :
    ∀ b ∈ bfs D V u k, ∃ v ∈ bfs D V u j, Walk D V v b (k-j) := by
  induction k, jk using Nat.le_induction with
  | base => exact fun b bm => ⟨b,bm,by simpa using (Walk.refl (D := D) (W := V) b)⟩
  | succ k jk ih =>
    intro b bm
    obtain ⟨p,pm,pb⟩ := ExtFlatTopTail.bfs_parent hu (by omega) bm
    obtain ⟨v,vm,vp⟩ := ih p pm
    exact ⟨v,vm,by rw [show k+1-j=(k-j)+1 by omega]; exact vp.snoc (bfs_sub hu _ bm) pb⟩

private theorem safe_size {D V L q r k u} (H : ClaudeLawS2.DiagH D V L q r k u)
    {i : ℕ} (i1 : 1 ≤ i) (ik : i < k) : r ≤ (safe D V L i).card+1 := by
  classical
  rw [← H.size i i1 ik]
  by_cases all : ∀ v ∈ L i, ClaudeLawS2.NT D V L i v
  · have sub : L i ⊆ safe D V L i := fun v vm => mem_filter.mpr ⟨vm,all v vm⟩
    have := card_le_card sub
    omega
  · push Not at all
    obtain ⟨v,vm,nt⟩ := all
    obtain ⟨_,_,_,others,_,_⟩ := H.tail_facts i i1 ik v vm nt
    have sub : (L i).erase v ⊆ safe D V L i := by
      intro w wm
      obtain ⟨ne,wL⟩ := mem_erase.mp wm
      exact mem_filter.mpr ⟨wL,others w wL ne⟩
    have := card_le_card sub
    rw [card_erase_of_mem vm] at this
    omega

private theorem flat_far_parent {D V L q r k u} (H : ClaudeLawS2.DiagH D V L q r k u)
    (r10 : 10 ≤ r) (half : k ≤ (r + 1) / 2) {j y p : ℕ} (j1 : 1 ≤ j)
    (deep : j + 3 ≤ k) (ys : y ∈ safe D V L j) (pm : p ∈ L (k - 1)) :
    Near D V y (r-2) p := by
  classical
  by_contra far
  have ranks (i : ℕ) : ∃ h : ℕ → ℕ, 1 ≤ i → i < k →
      ∀ v ∈ safe D V L i, ∀ w ∈ safe D V L i, D v w = true → h v < h w := by
    by_cases bounds : 1 ≤ i ∧ i < k
    · have sub : safe D V L i ⊆ L i := filter_subset _ _
      obtain ⟨h,order⟩ := ExtTightDipAndWindow.exists_rank _ (H.free.mono_set (sub.trans (H.sub i)))
        ((card_le_card sub).trans ((H.size i bounds.1 bounds.2).le.trans H.rq))
      exact ⟨h,fun _ _ => order⟩
    · exact ⟨fun _ => 0,fun i1 ik => (bounds ⟨i1,ik⟩).elim⟩
  choose h order using ranks
  have zero (m : ℕ) : suffixExcess L r m (k-1) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    obtain ⟨nl,nh⟩ := mem_Icc.mp hn
    rw [H.size n (by omega) (by omega)]
    simp
  have sub (i : ℕ) : safe D V L i ⊆ L i := filter_subset _ _
  have cap := (card_le_card (sub j)).trans (H.size j j1 (by omega)).le
  apply far_contra_arbitrary (r := r) (k := k-1) (β := r-2) (C := r/2) h (by omega)
    (fun i ji ik => order i (by omega) (by omega)) (fun i _ _ => sub i)
    (fun i ji ik _ vm => safe_rows H (by omega) (by omega) vm)
    (fun i ji ik v vm => H.quota i (by omega) (by omega) v (sub i vm)) ?_
    (H.size (k-1) (by omega) (by omega)).le pm far ys ?_ ?_
  · intro m jm mk
    rw [zero]
    have := safe_size H (i := m) (by omega) (by omega)
    omega
  · rw [zero]
    omega
  · calc
      2 * (safe D V L j).card ≤ r/2 * 5 := by omega
      _ ≤ r/2 * (r/2+1) := Nat.mul_le_mul_left _ (by omega)

private theorem short_access {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    {b : ℕ} (bm : b ∈ bfs D V u k) (bad : ¬ClaudeLawS2.NT D V (bfs D V u) k b) :
    ∃ a ∈ safe D V (bfs D V u) (k-1), ∃ s, 0 < s ∧ s ≤ 2 ∧ Walk D V b a s := by
  classical
  let L := bfs D V u
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  obtain ⟨y,byEdge,j,j1,jk,ym⟩ := H.tail_back (by omega) le_rfl bm bad
  have byWalk : Walk D V b y 1 := .step (mem_outN.mp byEdge).1 (mem_outN.mp byEdge).2 (.refl y)
  have ys : y ∈ safe D V L j := by
    refine mem_filter.mpr ⟨ym,?_⟩
    by_contra ny
    obtain ⟨j2,_,fan,_,_,w,wm,yw⟩ := H.tail_facts j j1 jk y ym ny
    obtain ⟨v,vm,vb⟩ := parent_chain hu j1 jk.le b bm
    by_cases same : v=y
    · subst v
      exact free b _ (by omega) (by omega) (byWalk.append vb)
    · have yv : Walk D V y v 2 :=
        .step (H.sub _ wm) yw (.step (H.sub _ vm) (fan w wm v vm same) (.refl v))
      exact free b _ (by omega) (by omega) ((byWalk.append yv).append vb)
  have nearDepth : k ≤ j+2 := by
    by_contra! deep
    obtain ⟨p,pm,pb⟩ := ExtFlatTopTail.bfs_parent hu (i := k-1) (by omega)
      (show b ∈ bfs D V u (k-1+1) by rwa [show k-1+1=k by omega])
    obtain ⟨n,nt,yp⟩ := flat_far_parent H r10 half j1 (by omega) ys pm
    exact free b _ (by omega) (by omega) ((byWalk.append yp).snoc (H.sub _ bm) pb)
  obtain ⟨a,am,ya⟩ := safe_march H j1 (show j ≤ k-1 by omega) (by omega) ys
  exact ⟨a,am,_,by omega,by omega,byWalk.append ya⟩

/-- With one extra vertex at the top, all half-depths obey the successor
floor, including the last two or three depths on the diagonal. -/
theorem wide_top_half_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card = r + 1) :
    (Tl D V (bfs D V u) k).card < (bfs D V u k).card ∧ r ≤ (bfs D V u (k+1)).card+1 :=
  floor_from_access free hu deg (by omega) rq k2 (by omega) (e := 2) (by omega) (by omega)
    flat top (fun _ bm back => short_access free hu deg r10 rq k2 half flat bm back)

/-- At every half-depth a raw tail has at most two ancestors inside the top. -/
theorem wide_top_two_ancestors {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card ≤ r + 1) {b : ℕ} (bm : b ∈ bfs D V u k)
    (back : ¬ ClaudeLawS2.NT D V (bfs D V u) k b) :
    (ancestors D (bfs D V u k) b).card ≤ 2 := by
  classical
  let A := safe D V (bfs D V u) (k-1)
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  have sub : A ⊆ bfs D V u (k-1) := filter_subset _ _
  have size := (card_le_card sub).trans (flat (k-1) (by omega) (by omega)).le
  obtain ⟨h,order⟩ := ExtTightDipAndWindow.exists_rank A (free.mono_set (sub.trans (bfs_sub hu _)))
    (size.trans rq)
  obtain ⟨a,am,s,sp,st,ba⟩ := short_access free hu deg r10 rq k2 half flat bm back
  have rows : ∀ x ∈ A, outN D V x ⊆ A ∪ bfs D V u k := by
    intro x xm
    simpa only [show k-1+1=k by omega] using safe_rows H (by omega) (by omega) xm
  exact return_cap free (bfs_sub hu k) bm order rows (fun v vm => deg v (bfs_sub hu _ (sub vm)))
    top am ba sp (m := 2) (t := (r+1)/2) (by omega) (by omega) (by decide) le_rfl

/-- From anywhere in the positive flat prefix, one reaches its next layer
in the layer difference plus at most two steps. -/
theorem flat_prefix_exit {D : CH.Digraph} {V : Finset ℕ} {u q r k j x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (kr : k + 1 ≤ r)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (j1 : 1 ≤ j) (jk : j < k) (xm : x ∈ bfs D V u j) :
    ∃ w ∈ bfs D V u k, ∃ n ≤ k-j+2, Walk D V x w n := by
  classical
  let L := bfs D V u
  have H := bfs_diag free hu deg r3 rq kr flat
  have start : ∃ z ∈ safe D V L j, ∃ n ≤ 2, Walk D V x z n := by
    by_cases nt : ClaudeLawS2.NT D V L j x
    · exact ⟨x,mem_filter.mpr ⟨xm,nt⟩,0,by decide,.refl _⟩
    obtain ⟨_,_,fan,others,_,p,pm,xp⟩ := H.tail_facts j j1 jk x xm nt
    obtain ⟨z,zm,ne⟩ := another H j1 jk xm
    exact ⟨z,mem_filter.mpr ⟨zm,others z zm ne⟩,2,le_rfl,
      .step (H.sub _ pm) xp (.step (H.sub _ zm) (fan p pm z zm ne) (.refl _))⟩
  obtain ⟨z,zm,n,nt,xz⟩ := start
  obtain ⟨a,am,za⟩ := safe_march H j1 (show j ≤ k-1 by omega) (by omega) zm
  have am' := (mem_filter.mp am).1
  have exit : ∃ w ∈ L k, D a w=true := by
    by_contra! none
    have sub : outN D V a ⊆ (L (k-1)).erase a := by
      intro w hw
      have row := (mem_filter.mp am).2 hw
      rw [show k-1+1=k by omega] at row
      have edge := (mem_outN.mp hw).2
      exact mem_erase.mpr ⟨fun e => loopfree free (by omega) (H.sub _ am') (e ▸ edge),
        (mem_union.mp row).resolve_right (fun wk => none w wk edge)⟩
    have le := (deg a (H.sub _ am')).trans (card_le_card sub)
    rw [card_erase_of_mem am',H.size _ (by omega) (by omega)] at le
    omega
  obtain ⟨w,wm,aw⟩ := exit
  exact ⟨w,wm,_,by omega,(xz.append za).snoc (H.sub _ wm) aw⟩

/-- At depth two the closed part of a unit-wide shell contains at least
four vertices. The five-step reach graph on its complement controls the
number of vertices which can return to the first shell. -/
theorem second_wide_core_four {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (two : (bfs D V u 2).card = r + 1) : 4 ≤ (Yc D V (bfs D V u) 2).card := by
  classical
  let L := bfs D V u
  let T := Tl D V L 2
  let B := L 2
  let A := safe D V L 1
  have flat (i : ℕ) (i1 : 1 ≤ i) (ik : i<2) : (bfs D V u i).card=r := by
    rwa [show i=1 by omega]
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  have av : A ⊆ L 1 := filter_subset _ _
  have aSize := (card_le_card av).trans one.le
  have bv : B ⊆ V := bfs_sub hu _
  have tb : T ⊆ B := Tl_sub
  have rankFree := free.mono_set (av.trans (bfs_sub hu _))
  obtain ⟨h,up⟩ := ExtTightDipAndWindow.exists_rank A rankFree (aSize.trans rq)
  have rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B := fun _ xm => safe_rows H (by decide) (by decide) xm
  by_contra! few
  change (B \ T).card < 4 at few
  have part := card_sdiff_add_card_eq_card tb
  have sizeB : B.card=r+1 := two
  obtain ⟨z,zt,sparse⟩ := ExtReachPower.power_two_traversals (T := T) (t := 5) free (by omega)
    (card_pos.mp (by omega))
  obtain ⟨zm,b,bm,n,path,back⟩ := mem_Tl.mp zt
  have twoAnc := wide_top_two_ancestors free hu deg (by omega) rq (by decide : 2 ≤ 2)
    (by omega) flat two.le bm back
  have short : within D B b 1=ancestors D B b := by
    apply eq_of_subset_of_card_le within_sub
    have cap : (ancestors D B b).card ≤ 1+1 := twoAnc
    exact (min_eq_left cap) ▸ (within_growth (D := D) (B := B) bm 1)
  have za : z ∈ ancestors D B b := mem_filter.mpr ⟨zm,n,path⟩
  obtain ⟨_,j,j1,zb⟩ := mem_filter.mp (short.symm ▸ za)
  obtain ⟨a,am,s,sp,st,ba⟩ := return_access H
    (fun _ i1 _ _ hz => ExtFlatTopTail.bfs_parent hu i1 hz) (by decide) (by omega) bm back
  let R := outN (ExtReachPower.power D V 5) T z
  let P := T \ R
  have small : 2*R.card<T.card := sparse
  have rt : R ⊆ T := fun _ wm => (mem_outN.mp wm).1
  have exactP : P.card+R.card=T.card := card_sdiff_add_card_eq_card rt
  have pt : P ⊆ T := sdiff_subset
  have exactB := card_sdiff_add_card_eq_card (pt.trans tb)
  have price : (B \ P).card+(P.card-1) ≤ r := by omega
  have upper := above_card_lt (X := A) (h := h) am
  obtain ⟨x,xp,l,lt,ax⟩ := ranked_hit up rows (fun x xm => deg x (bfs_sub hu _ (av xm)))
    price (by omega) 3 a am (by omega)
  have zx := ((zb.mono bv).append ba).append ax
  have pos : 1 ≤ j+s+l := by omega
  have len : j+s+l ≤ 5 := by omega
  have ne : z ≠ x := by rintro rfl; exact free z _ pos (by omega) zx
  have edge : ExtReachPower.power D V 5 z x=true := by
    simpa only [ExtReachPower.power,decide_eq_true_eq] using
      (show z ≠ x ∧ ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ Walk D V z x k from ⟨ne,_,pos,len,zx⟩)
  exact (mem_sdiff.mp xp).2 (mem_outN.mpr ⟨pt xp,edge⟩)

/-- Each missed target forces m rank positions inside the previous flat.
A sparse reach row on the tail closure bounds its total size at any half depth. -/
theorem wide_tail_count {D : CH.Digraph} {V : Finset ℕ} {u q r k m t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card = r + 1) (mpos : 0 < m) (capacity : r ≤ m * t) (budget : 2 * (t + 3) ≤ q) :
    (Tl D V (bfs D V u) k).card < 2*m := by
  classical
  let L := bfs D V u
  let T := Tl D V L k
  let B := L k
  let A := safe D V L (k-1)
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  have av : A ⊆ L (k-1) := filter_subset _ _
  have aSize : A.card ≤ r := (card_le_card av).trans (flat (k-1) (by omega) (by omega)).le
  have bv : B ⊆ V := bfs_sub hu _
  have tb : T ⊆ B := Tl_sub
  obtain ⟨h,up⟩ := ExtTightDipAndWindow.exists_rank A (free.mono_set (av.trans (bfs_sub hu _))) (aSize.trans rq)
  have rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B := by
    intro x xm
    simpa only [show k-1+1=k by omega] using safe_rows H (by omega) (by omega) xm
  by_contra! enough
  change 2*m ≤ T.card at enough
  have sizeB : B.card=r+1 := top
  obtain ⟨z,zt,sparse⟩ := ExtReachPower.power_two_traversals (T := T) (t := t+3) free budget
    (card_pos.mp (by omega))
  obtain ⟨zm,b,bm,n,path,back⟩ := mem_Tl.mp zt
  have twoAnc := wide_top_two_ancestors free hu deg r10 rq k2 half flat top.le bm back
  have short : within D B b 1=ancestors D B b := by
    apply eq_of_subset_of_card_le within_sub
    have cap : (ancestors D B b).card ≤ 1+1 := twoAnc
    exact (min_eq_left cap) ▸ (within_growth (D := D) (B := B) bm 1)
  have za : z ∈ ancestors D B b := mem_filter.mpr ⟨zm,n,path⟩
  obtain ⟨_,j,j1,zb⟩ := mem_filter.mp (short.symm ▸ za)
  obtain ⟨a,am,s,sp,st,ba⟩ := short_access free hu deg r10 rq k2 half flat bm back
  let R := outN (ExtReachPower.power D V (t+3)) T z
  let P := T \ R
  have small : 2*R.card<T.card := sparse
  have rt : R ⊆ T := fun _ wm => (mem_outN.mp wm).1
  have exactP : P.card+R.card=T.card := card_sdiff_add_card_eq_card rt
  have pt : P ⊆ T := sdiff_subset
  have exactB := card_sdiff_add_card_eq_card (pt.trans tb)
  have price : (B \ P).card+m ≤ r := by omega
  have upper := above_card_lt (X := A) (h := h) am
  obtain ⟨x,xp,l,lt,ax⟩ := ranked_hit up rows (fun x xm => deg x (bfs_sub hu _ (av xm)))
    price mpos t a am (Nat.lt_of_lt_of_le upper (aSize.trans capacity))
  have zx := ((zb.mono bv).append ba).append ax
  have pos : 1 ≤ j+s+l := by omega
  have len : j+s+l ≤ t+3 := by omega
  have ne : z ≠ x := by rintro rfl; exact free z _ pos (by omega) zx
  have edge : ExtReachPower.power D V (t+3) z x=true := by
    simpa only [ExtReachPower.power,decide_eq_true_eq] using
      (show z ≠ x ∧ ∃ j, 1 ≤ j ∧ j ≤ t+3 ∧ Walk D V z x j from ⟨ne,_,pos,len,zx⟩)
  exact (mem_sdiff.mp xp).2 (mem_outN.mpr ⟨pt xp,edge⟩)

#print axioms wide_tail_count
#print axioms second_wide_core_four
#print axioms flat_prefix_exit
#print axioms wide_top_two_ancestors
#print axioms wide_top_half_floor
#print axioms wide_top_ancestor_budget
#print axioms wide_top_ancestors_half
#print axioms wide_top_core_floor
/-- At half depth after a flat prefix, two units of width give a proper
tail closure. The two explicit clocks separate the return and power bounds. -/
theorem two_excess_proper {D : CH.Digraph} {V : Finset ℕ} {u q r k t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card = r + 2)
    (returnClock : 2 + (r + 1) / 2 + 3 ≤ q) (powerClock : 2 * (4 + t) ≤ q)
    (capacity : r ≤ (r / 2) * t) : (Tl D V (bfs D V u) k).card < (bfs D V u k).card := by
  classical
  let L := bfs D V u
  let A := safe D V L (k-1)
  let B := L k
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  have av : A ⊆ L (k-1) := filter_subset _ _
  have aSize : A.card ≤ r := (card_le_card av).trans (flat (k-1) (by omega) (by omega)).le
  obtain ⟨h,up⟩ := ExtTightDipAndWindow.exists_rank A (free.mono_set (av.trans (bfs_sub hu _)))
    (aSize.trans rq)
  have rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B := by
    intro x xm
    simpa only [show k-1+1=k by omega] using safe_rows H (by omega) (by omega) xm
  have bSize : B.card = r+2 := top
  change (Tl D V L k).card < B.card
  by_contra! all
  have eq : Tl D V L k = B := eq_of_subset_of_card_le Tl_sub all
  obtain ⟨z,zm,sparse⟩ := ExtReachPower.power_two_traversals (T := B) (t := 4+t) free
    (by omega) (card_pos.mp (by omega))
  have zt : z ∈ Tl D V L k := eq.symm ▸ zm
  obtain ⟨_,b,bm,n,path,back⟩ := mem_Tl.mp zt
  obtain ⟨a,am,s,sp,st,ba⟩ := short_access free hu deg r10 rq k2 half flat bm back
  have three : (ancestors D B b).card ≤ 3 := return_cap_width free (bfs_sub hu k) bm up rows
    (fun v vm => deg v (bfs_sub hu _ (av vm))) am ba sp
    (t := (r+1)/2) (by omega) (show A.card ≤ 2*((r+1)/2) by omega) (by decide) (by omega)
  have short : within D B b 2 = ancestors D B b := by
    apply eq_of_subset_of_card_le within_sub
    have bound : (ancestors D B b).card ≤ 2+1 := three
    exact (min_eq_left bound) ▸ (within_growth (D := D) (B := B) bm 2)
  have za : z ∈ ancestors D B b := mem_filter.mpr ⟨zm,n,path⟩
  obtain ⟨_,j,j1,zb⟩ := mem_filter.mp (short.symm ▸ za)
  let R := outN (ExtReachPower.power D V (4+t)) B z
  let P := B \ R
  have rs : R ⊆ B := fun _ hm => (mem_outN.mp hm).1
  have remain : (B \ P).card = R.card := by
    change (B \ (B \ R)).card = R.card
    rw [Finset.sdiff_sdiff_eq_self rs]
  have small : 2*R.card < B.card := sparse
  have price : (B \ P).card+r/2 ≤ r := by rw [remain]; omega
  have room := above_card_lt (X := A) (h := h) am
  obtain ⟨x,xP,l,l2,ax⟩ := ranked_hit up rows (fun v vm => deg v (bfs_sub hu _ (av vm)))
    price (by omega) t a am (lt_of_lt_of_le room (aSize.trans capacity))
  have zx := ((zb.mono (bfs_sub hu k)).append ba).append ax
  have pos : 1 ≤ j+s+l := by omega
  have len : j+s+l ≤ 4+t := by omega
  have ne : z ≠ x := by
    rintro rfl
    exact free z _ pos (by omega) zx
  have edge : ExtReachPower.power D V (4+t) z x = true := by
    simpa only [ExtReachPower.power,decide_eq_true_eq] using
      (show z ≠ x ∧ ∃ a, 1 ≤ a ∧ a ≤ 4+t ∧ Walk D V z x a from ⟨ne,_,pos,len,zx⟩)
  exact (mem_sdiff.mp xP).2 (mem_outN.mpr ⟨(mem_sdiff.mp xP).1,edge⟩)

#print axioms two_excess_proper

/-- The nested set of vertices reaching b inside B within t edges. -/
noncomputable def nearbyAncestors (D : CH.Digraph) (B : Finset ℕ) (b t : ℕ) :
    Finset ℕ := within D B b t

theorem mem_nearbyAncestors {D B b t x} :
    x ∈ nearbyAncestors D B b t ↔ x ∈ B ∧ Near D B x t b := by
  classical
  exact mem_filter

theorem nearbyAncestors_growth {D B b} (bm : b ∈ B) (t : ℕ) :
    min (ancestors D B b).card (t+1) ≤ (nearbyAncestors D B b t).card :=
  within_growth bm t

/-- From a shell whose vertices all reach b internally, one can select at
least n sources with return paths of length strictly below n. -/
theorem short_ancestor_set {D : CH.Digraph} {B : Finset ℕ} {b n : ℕ}
    (bm : b ∈ B) (allReach : ∀ x ∈ B, ∃ j, Walk D B x b j) (size : n ≤ B.card) :
    ∃ Z ⊆ B, n ≤ Z.card ∧ ∀ x ∈ Z, ∃ j < n, Walk D B x b j := by
  classical
  cases n with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ t =>
    have full : ancestors D B b = B := Subset.antisymm (filter_subset _ _)
      (fun x hx => mem_filter.mpr ⟨hx,allReach x hx⟩)
    have lb := within_growth (D := D) bm t
    rw [full,min_eq_right size] at lb
    refine ⟨within D B b t,filter_subset _ _,lb,?_⟩
    intro x hx
    obtain ⟨_,j,jt,w⟩ := mem_filter.mp hx
    exact ⟨j,by omega,w⟩

#print axioms short_ancestor_set
#print axioms nearbyAncestors_growth
end LeanCH.BR.ExtWideTopCore
