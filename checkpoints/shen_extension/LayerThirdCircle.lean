import checkpoints.shen_extension.LayerThirdPayment
import LeanCH.BR.BRNearBoundaryRows

namespace LeanCH.BR.LayerThirdCircle
open Finset BRq2 BRq3 BR45 R10WideTail

/-- On a (q+1)-vertex boundary support at most b top vertices can reach
one fixed top vertex by positive ambient walks of length at most b. -/
theorem starts {D : CH.Digraph} {V Z T : Finset ℕ} {q b y : ℕ}
    (free : QFree D V q) (zv : Z ⊆ V) (width : Z.card = q + 1) (tz : T ⊆ Z)
    (deg : ∀ z ∈ Z, 1 ≤ (outN D Z z).card) (yz : y ∈ Z) (pos : 1 ≤ b) (bq : b ≤ q)
    (paths : ∀ z ∈ T, ∃ m, 1 ≤ m ∧ m ≤ b ∧ Walk D V z y m) : T.card ≤ b := by
  have far : T ⊆ Z \ ball D Z y (q-b) := by
    intro z zt
    refine mem_sdiff.mpr ⟨tz zt,?_⟩
    intro near
    obtain ⟨_,n,nt,path⟩ := mem_ball.mp near
    obtain ⟨m,mp,mt,back⟩ := paths z zt
    exact free y (n+m) (by omega) (by omega) ((path.mono zv).append back)
  have bound := card_le_card far
  have split := card_sdiff_add_card_eq_card (ball_subset (D:=D) (W:=Z) (u:=y) (k:=q-b))
  have grow := ball_one_growth (free.mono_set zv) deg yz (q-b) (by omega)
  omega

/-- Each middle label reached from the top within two steps has at most
three heads in the top. There are at most three such middle labels, and
each accounts for at most three returning top labels. -/
theorem nine {D : CH.Digraph} {V W Z T : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (ws : W ⊆ V) (zs : Z ⊆ V) (wsize : W.card = r)
    (rz : 3 ≤ r) (rq : r ≤ q) (width : Z.card = q + 1) (tz : T ⊆ Z)
    (outZ : ∀ z ∈ Z, 1 ≤ (outN D Z z).card) (wd : ∀ w ∈ W, r ≤ (outN D V w).card)
    (wk : ∀ w ∈ W, outN D V w ⊆ W ∪ Z)
    (jump : ∀ z ∈ T, ∃ w ∈ W, ∃ m, 1 ≤ m ∧ m ≤ 2 ∧ Walk D V z w m) : T.card ≤ 9 := by
  classical
  have reg := dt_reg (by omega : 1 ≤ q) (ball_q_one q (by omega)) (free.mono_set zs) outZ (by simpa using width)
  let A := W.filter fun w => (outN D Z w).card ≤ 3
  let S := fun w => T.filter fun z => ∃ m, 1 ≤ m ∧ m ≤ 2 ∧ Walk D V z w m
  have small : A.card ≤ 3 := by
    obtain ⟨C,cw,size,closed⟩ := exists_closed_subset_of_card (free.mono_set ws) (by omega)
      (show r-3 ≤ W.card by omega)
    have sub : A ⊆ W \ C := by
      intro w wh
      obtain ⟨ww,few⟩ := mem_filter.mp wh
      refine mem_sdiff.mpr ⟨ww,?_⟩
      intro wc
      have row : outN D V w ⊆ (C.erase w) ∪ outN D Z w := by
        intro x xh
        have edge := (mem_outN.mp xh).2
        rcases mem_union.mp (wk w ww xh) with xw | xz
        · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => loopfree free (by omega) (ws ww) (eq ▸ edge),
            closed w wc x xw edge⟩)
        · exact mem_union_right _ (mem_outN.mpr ⟨xz,edge⟩)
      have bound := (wd w ww).trans ((card_le_card row).trans (card_union_le ..))
      have er := card_erase_add_one wc
      omega
    have count := card_le_card sub
    have apart := card_sdiff_add_card_eq_card cw
    omega
  have cover : T ⊆ A.biUnion S := by
    intro z zt
    obtain ⟨w,ww,m,mp,mt,path⟩ := jump z zt
    have bound : (outN D Z w).card ≤ 3 := by
      refine starts (D:=fun a b => D b a) (T:=outN D Z w) (b:=3) free.reverse zs width outN_subset ?_ (tz zt) (by decide) (by omega) ?_
      · exact fun v vm => (reg.2 v vm).ge
      · intro y yh
        have h := mem_outN.mp yh
        exact ⟨m+1,by omega,by omega,(path.snoc (zs h.1) h.2).reverse_of_mem (zs (tz zt))⟩
    exact mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨ww,bound⟩,mem_filter.mpr ⟨zt,m,mp,mt,path⟩⟩
  have fibre (w) (wa : w ∈ A) : (S w).card ≤ 3 := by
    have ww := (mem_filter.mp wa).1
    obtain ⟨y,yz,wy⟩ : ∃ y ∈ Z, D w y = true := by
      by_contra! none
      have row : outN D V w ⊆ W.erase w := by
        intro x xh
        have edge := (mem_outN.mp xh).2
        refine mem_erase.mpr ⟨fun eq => loopfree free (by omega) (ws ww) (eq ▸ edge),?_⟩
        exact (mem_union.mp (wk w ww xh)).resolve_right (fun xz => by simp [none x xz] at edge)
      have bound := (wd w ww).trans (card_le_card row)
      have er := card_erase_add_one ww
      omega
    apply starts free zs width ((filter_subset ..).trans tz) outZ yz (by decide) (by omega)
    intro z zh
    obtain ⟨_,m,mp,mt,path⟩ := mem_filter.mp zh
    exact ⟨m+1,by omega,by omega,path.snoc (zs yz) wy⟩
  have total := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fibre))
  simp at total
  omega

/-- A flat P fills W from every sink. This excludes all W-to-P returns
and gives every P label a first step into W. -/
theorem flat_steps {D : CH.Digraph} {V P W Z : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (rq : r + 1 ≤ q) (ps : P ⊆ V) (ws : W ⊆ V)
    (pw : P.card = r) (ww : W.card = r)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W) (wk : ∀ v ∈ W, outN D V v ⊆ P ∪ (W ∪ Z)) :
    (∀ p ∈ P, ∃ w ∈ W, D p w = true) ∧ (∀ w ∈ W, outN D V w ⊆ W ∪ Z) := by
  classical
  constructor
  · intro p pp
    by_contra! no
    have sub : outN D V p ⊆ P.erase p := by
      intro y yh
      have edge := (mem_outN.mp yh).2
      exact mem_erase.mpr ⟨fun eq => loopfree free (by omega) (ps pp) (eq ▸ edge),
        (mem_union.mp (pk p pp yh)).resolve_right (fun yw => by simp [no y yw] at edge)⟩
    have count := (deg p (ps pp)).trans (card_le_card sub)
    have er := card_erase_add_one pp
    omega
  · intro w wh y yh
    apply (mem_union.mp (wk w wh yh)).resolve_left
    intro yp
    have bound := cover_card free ps (by omega) (fun v vp => deg v (ps vp)) pk yp
    have sub : coverIn D P W y ⊆ W := fun _ hit => (mem_coverIn.mp hit).1
    have eq := eq_of_subset_of_card_le sub (by omega)
    have h := card_le_card (reachIn_sub (D:=D) (X:=P) (x:=y))
    exact cover_far free ps ws (by omega) yp (eq.symm ▸ wh)
      (.step (ps yp) (mem_outN.mp yh).2 (.refl y)) (by omega)

/-- A top of width q+1 over two flat layers pays its one-unit allowance.
A cyclic top has a vertex with no deep or shallow return, since at most
nine top vertices can return. In the acyclic case use the high first rows. -/
theorem one_over {q r : ℕ} (X : ShenMinimumOrder.Source q r) (reg : OutEq r X.D X.V)
    (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 1 ≤ q) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (L 2).card = r → (L 3).card = q+1 → r ≤ (L 4).card+1 := by
  classical
  intro L flat width
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  obtain ⟨pk,wk,zk⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  have pw : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  let Z := L 3
  by_cases acyclic : QFree X.D Z (q+1)
  · let n := (L 1).card+(L 2).card+((L 3).card-(r-2))
    have bound : n ≤ r+q+3 := by dsimp [n]; omega
    have applyTest {c} (c2 : 2 ≤ c) (cap : n+1 ≤ 2*q+c) (h : (c-2)*n < (r-2)*(L 1).card) :=
      LayerThirdPayment.test X.free acyclic (by omega) c2 (sub 1) (sub 2) (sub 3) X.degree pk wk zk cap h
    by_cases small : n ≤ 2*q+1
    · have paid := applyTest (c:=2) (by decide) (by omega) (by
        have rp : 0 < r-2 := by omega
        simpa [pw] using Nat.mul_pos rp (by omega : 0<r))
      change r ≤ (L 4).card+1+((L 3).card-(q+1)) at paid
      omega
    · have eq : q=r+1 := by omega
      have cost := Nat.mul_le_mul_right r (show 3 ≤ r-2 by omega)
      have paid := applyTest (c:=3) (by decide) (by omega) (by
        simp only [pw,Nat.reduceSub,Nat.one_mul]; omega)
      change r ≤ (L 4).card+1+((L 3).card-(q+1)) at paid
      omega
  have minZ (z) (zm : z ∈ Z) : 1 ≤ (outN X.D Z z).card := by
    by_contra! low
    apply acyclic (qfree_succ_of_sink (X.free.mono_set (sub 3)) width zm ?_)
    intro y yz zy
    have high := card_pos.mpr (show (outN X.D Z z).Nonempty from ⟨y,mem_outN.mpr ⟨yz,zy⟩⟩)
    omega
  have exactRow := (dt_reg (by omega : 1 ≤ q) (ball_q_one q (by omega)) (X.free.mono_set (sub 3))
    minZ (by simpa using width)).1
  obtain ⟨pStep,wStep⟩ := flat_steps X.free slack (sub 1) (sub 2) pw flat X.degree pk wk
  by_contra! unpaid
  have jump (z) (zz : z ∈ Z) : ∃ w ∈ L 2, ∃ m, 1 ≤ m ∧ m ≤ 2 ∧ Walk X.D X.V z w m := by
    by_cases back : (outN X.D ((L 1) ∪ (L 2)) z).Nonempty
    · obtain ⟨y,yh⟩ := back
      obtain ⟨old,zy⟩ := mem_outN.mp yh
      rcases mem_union.mp old with yp | yw
      · obtain ⟨w,ww,yw⟩ := pStep y yp
        exact ⟨w,ww,2,by decide,by decide,.step (sub 1 yp) zy (.step (sub 2 ww) yw (.refl w))⟩
      · exact ⟨y,yw,1,by decide,by decide,.step (sub 2 yw) zy (.refl y)⟩
    have cover : outN X.D X.V z ⊆ outN X.D Z z ∪ L 4 := by
      intro y yh
      have yz := (mem_union.mp (zk z zz yh)).resolve_left (fun old => back ⟨y,mem_outN.mpr ⟨old,(mem_outN.mp yh).2⟩⟩)
      exact (mem_union.mp yz).elim (fun yZ => mem_union_left _ (mem_outN.mpr ⟨yZ,(mem_outN.mp yh).2⟩)) (mem_union_right _)
    have count := (X.degree z (sub 3 zz)).trans ((card_le_card cover).trans (card_union_le ..))
    have size : (outN X.D Z z).card = 1 := exactRow z zz
    omega
  have bound := nine X.free (sub 2) (sub 3) flat (by omega) (by omega) width (Subset.rfl : Z ⊆ Z)
    minZ (fun w ww => X.degree w (sub 2 ww)) wStep jump
  change (L 3).card ≤ 9 at bound
  omega

end LeanCH.BR.LayerThirdCircle

#print axioms LeanCH.BR.LayerThirdCircle.starts
#print axioms LeanCH.BR.LayerThirdCircle.nine
#print axioms LeanCH.BR.LayerThirdCircle.one_over
