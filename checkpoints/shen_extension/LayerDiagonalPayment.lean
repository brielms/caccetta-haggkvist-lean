import checkpoints.shen_extension.CyclePrefixGrowth
import checkpoints.shen_extension.LayerInitialPayment
import checkpoints.shen_extension.LayerBoundaryDistance
import checkpoints.shen_extension.LayerPrefixDegreeSum
import checkpoints.shen_extension.R10FlatDiagonal

namespace LeanCH.BR.LayerDiagonalPayment
open Finset BRq2 BRq3 BR45

/-- The diagonal worker's labelled hypotheses at an actual source root. -/
theorem frame {r : ℕ} (X : ShenMinimumOrder.Source r r) (reg : OutEq r X.D X.V)
    (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (L 2).card = r → ClaudeTsmall.DiagH X.D X.V L r r 3 u := by
  intro L flat
  have first : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  refine ⟨X.free,sub,by omega,le_rfl,by omega,?_,?_,fun i _ _ v vm => X.degree v (sub i vm),?_⟩
  · intro i hi x xi
    obtain ⟨xb,no⟩ := ShapeClimbRoot.mem_layer.mp xi
    obtain ⟨xv,j,ji,path⟩ := mem_ball.mp xb
    by_cases same : j=i
    · simpa only [same] using path
    · exact (no (mem_ball.mpr ⟨xv,j,by omega,path⟩)).elim
  · intro i i1 i3
    rcases (show i=1 ∨ i=2 by omega) with rfl | rfl
    · exact first
    · exact flat
  · intro i i1 i3 x xi y yh
    obtain ⟨j,_,bound,yj⟩ := ShapeClimbRoot.head_mem X.free root i1 (by omega) xi yh
    exact ⟨j,bound,yj⟩

/-- After a possible tailed second-layer source is removed, every
earlier label has a short path into the remaining middle layer. -/
theorem middle {D : CH.Digraph} {V : Finset ℕ} {r u : ℕ} {L : ℕ → Finset ℕ}
    (H : ClaudeTsmall.DiagH D V L r r 3 u) (large : 8 ≤ r)
    (pk : ∀ p ∈ L 1, outN D V p ⊆ L 1 ∪ L 2) :
    ∃ A ⊆ L 2, A.card ≤ r ∧ (∀ a ∈ A, outN D V a ⊆ A ∪ L 3) ∧
      ∀ x ∈ L 1 ∪ L 2, ∃ a ∈ A, ∃ j, j ≤ 2 ∧ A.card+j ≤ r+1 ∧ Walk D V x a j := by
  classical
  have pw := H.size 1 (by decide) (by decide)
  have ww := H.size 2 (by decide) (by decide)
  by_cases straight : ∀ s ∈ L 2, ClaudeTsmall.NT D V L 2 s
  · refine ⟨L 2,Subset.rfl,ww.le,straight,?_⟩
    intro x hx
    rcases mem_union.mp hx with xp | xw
    · obtain ⟨w,wm,xw⟩ : ∃ w ∈ L 2, D x w = true := by
        by_contra! none
        have inc : outN D V x ⊆ (L 1).erase x := by
          intro y yh
          have edge := (mem_outN.mp yh).2
          exact mem_erase.mpr ⟨fun eq => loopfree H.free (by omega) (H.sub 1 xp) (eq ▸ edge),
            (mem_union.mp (pk x xp yh)).resolve_right (fun yw => by simp [none y yw] at edge)⟩
        have n := (H.quota 1 (by decide) (by decide) x xp).trans (card_le_card inc)
        have er := card_erase_add_one xp
        omega
      exact ⟨w,wm,1,by decide,by omega,.step (H.sub 2 wm) xw (.refl w)⟩
    · exact ⟨x,xw,0,by decide,by omega,.refl x⟩
  push Not at straight
  obtain ⟨s,sw,back⟩ := straight
  obtain ⟨_,_,fan,clean,isolated,p,pm,sp⟩ := H.tail_facts 2 (by decide) (by decide) s sw back
  let A := (L 2).erase s
  have ac : A.card+1=r := (card_erase_add_one sw).trans ww
  obtain ⟨a,aa⟩ := card_pos.mp (show 0 < A.card by omega)
  have see (x) (xp : x ∈ L 1) : D x a = true := fan x xp a (mem_erase.mp aa).2 (mem_erase.mp aa).1
  refine ⟨A,erase_subset ..,by omega,?_,?_⟩
  · intro v vm y yh
    obtain ⟨ne,vw⟩ := mem_erase.mp vm
    rcases mem_union.mp (clean v vw ne yh) with yw | yz
    · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => isolated v vw ne (eq ▸ (mem_outN.mp yh).2),yw⟩)
    · exact mem_union_right _ yz
  · intro x hx
    rcases mem_union.mp hx with xp | xw
    · exact ⟨a,aa,1,by decide,by omega,.step (H.sub 2 (mem_erase.mp aa).2) (see x xp) (.refl a)⟩
    by_cases eq : x=s
    · subst x
      exact ⟨a,aa,2,by decide,by omega,.step (H.sub 1 pm) sp (.step (H.sub 2 (mem_erase.mp aa).2) (see p pm) (.refl a))⟩
    · exact ⟨x,mem_erase.mpr ⟨eq,xw⟩,0,by decide,by omega,.refl x⟩

/-- When a diagonal top of width q+1 is cyclic, it has no return into
either of the two flat shells, even when the second flat shell has a tail. -/
theorem circle_keep {D : CH.Digraph} {V : Finset ℕ} {r u : ℕ} {L : ℕ → Finset ℕ}
    (H : ClaudeTsmall.DiagH D V L r r 3 u) (large : 8 ≤ r)
    (width : (L 3).card = r + 1) (zmin : ∀ z ∈ L 3, 1 ≤ (outN D (L 3) z).card)
    (pk : ∀ p ∈ L 1, outN D V p ⊆ L 1 ∪ L 2)
    (zk : ∀ z ∈ L 3, outN D V z ⊆ (L 1 ∪ L 2) ∪ (L 3 ∪ L 4)) :
    ∀ z ∈ L 3, outN D V z ⊆ L 3 ∪ L 4 := by
  classical
  obtain ⟨A,aw,ac,keep,reach⟩ := middle H large pk
  intro z zz y yh
  apply (mem_union.mp (zk z zz yh)).resolve_left
  intro early
  obtain ⟨w,wm,j,jt,room,path⟩ := reach y early
  have arc := mem_outN.mp yh
  have walk : Walk D V z w (j+1) := .step arc.1 arc.2 path
  have far := LayerBoundaryDistance.necessary H.free (aw.trans (H.sub 2)) (H.sub 3) ac width zmin
    (fun v vm => H.quota 2 (by decide) (by decide) v (aw vm)) keep zz wm walk (by omega)
  omega

/-- The second shell pays at every width on the diagonal. At width
r+1, a deficit of two would retain a degree-two graph of order 2r+1
whose first-shell vertices still have their full original degree. -/
theorem second {r : ℕ} (X : ShenMinimumOrder.Source r r) (reg : OutEq r X.D X.V)
    (core : LayerWindowPayment.Core r X.V.card) (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    r ≤ (L 3).card+((L 2).card-r) := by
  classical
  intro L
  have first : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have sub (i : ℕ) : L i ⊆ X.V := fun _ h => ball_subset (ShapeClimbRoot.mem_layer.mp h).1
  obtain ⟨pk,wk,_⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  by_cases narrow : (L 2).card ≤ r
  · have total := ShapeClimbRoot.card_ball_sum (D:=X.D) root 2
    simp only [sum_range_succ,sum_range_zero,zero_add] at total
    change (ball X.D X.V u 2).card=1+((L 1).card+(L 2).card) at total
    have pays := FullRowsOnShortestCycle.third_layer X.free root X.degree (by omega) (by omega) (by omega) (by omega)
    change r ≤ (L 3).card at pays
    omega
  let a := (L 2).card-r
  have size : (L 2).card=r+a := by dsimp [a]; omega
  by_cases single : a=1
  · have h := LayerPrefixDegreeSum.full (B:=L 1) (Z:=L 2) (F:=L 3) (d:=2) (c:=2) X.free (by omega)
      (fun D V f reg v vm => ball_growth r (by omega) D V f (fun x xm => (reg x xm).ge) v vm (r-1) (by omega))
      (by decide) (sub 1) (sub 2) X.degree pk (fun x xm => by simpa only [union_assoc] using wk x xm)
      (by omega) (by simp only [Nat.sub_self,Nat.zero_mul]; exact Nat.mul_pos (by omega) (by omega))
    omega
  have mult := Nat.mul_le_mul_left (r-1) (show 2 ≤ a by omega)
  have spread : r*a=(r-1)*a+a := by rw [←Nat.succ_mul,show (r-1).succ=r by omega]
  have paid := LayerNativePrefix.payment (k:=2) (e:=a) core X.free root (by omega) X.degree (by decide) (by omega) (by
    change (∑ i ∈ range 2, (L (i+1)).card) ≤ r*(a+1)
    simp only [sum_range_succ,sum_range_zero,zero_add]
    change (L 1).card+(L 2).card ≤ r*(a+1)
    rw [Nat.mul_succ]; omega)
  exact paid

/-- All second and third widths at retained quotas two or three, or
else the larger full-prefix quota already fits. -/
theorem third {r : ℕ} (X : ShenMinimumOrder.Source r r) (reg : OutEq r X.D X.V)
    (core : LayerWindowPayment.Core r X.V.card) (large : 8 ≤ r) (u : ℕ) (root : u ∈ X.V) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    r ≤ (L 4).card+((L 2).card-r)+((L 3).card-r) := by
  classical
  intro L
  let a := (L 2).card-r
  let m := (L 3).card-r
  have first : (L 1).card = r := ShapeClimbRoot.layer_one_card X.free (by omega) root (reg u root)
  have sub (i : ℕ) : L i ⊆ X.V := fun _ h => ball_subset (ShapeClimbRoot.mem_layer.mp h).1
  obtain ⟨pk,wk,zk⟩ := LayerTwoSourcePayment.source_layers X root (by omega)
  have second : (L 2).card = r+a := by
    obtain ⟨p,pp,stop⟩ := exists_sink (X.free.mono_set (sub 1)) (card_pos.mp (show 0 < (L 1).card by omega)) first.le
    have inc : outN X.D X.V p ⊆ L 2 := fun y yh =>
      (mem_union.mp (pk p pp yh)).resolve_left (fun yp => stop y yp (mem_outN.mp yh).2)
    have lower := (X.degree p (sub 1 pp)).trans (card_le_card inc)
    dsimp [a]; omega
  have zle : (L 3).card ≤ r+m := by dsimp [m]; omega
  change r ≤ (L 4).card + a + m
  by_cases many : 3 ≤ a+m
  · have mult := Nat.mul_le_mul_left (r-1) many
    have expand : r*(a+m)=(r-1)*(a+m)+(a+m) := by rw [←Nat.succ_mul,show (r-1).succ=r by omega]
    have paid := LayerNativePrefix.payment (k:=3) (e:=a+m) core X.free root (by omega) X.degree (by decide) (by omega) (by
      change (∑ i ∈ range 3, (L (i+1)).card) ≤ r*(a+m+1)
      simp only [sum_range_succ,sum_range_zero,zero_add]
      change (L 1).card+(L 2).card+(L 3).card ≤ r*(a+m+1)
      rw [Nat.mul_succ]; omega)
    change r ≤ (L 4).card+(a+m) at paid
    omega
  by_cases pair : a+m=2
  · let B := L 1 ∪ L 2
    have bsize : B.card = r+(L 2).card := by
      rw [show B=L 1 ∪ L 2 from rfl,card_union_of_disjoint (ShapeClimbRoot.layer_disjoint (by decide : 1 < 2)),first]
    have size : B.card+(L 3).card ≤ 3*r+2 := by omega
    have mult := Nat.mul_le_mul_right B.card (show 3 ≤ r-3 by omega)
    have paid := LayerPrefixDegreeSum.full (B:=B) (Z:=L 3) (F:=L 4) (d:=3) (c:=4) X.free
      (by omega) (ball_all r (by omega)) (by decide) (union_subset (sub 1) (sub 2)) (sub 3) X.degree (by
        intro x xm
        rcases mem_union.mp xm with xp | xw
        · exact (pk x xp).trans subset_union_left
        · simpa only [B,union_assoc] using wk x xw) (by
        intro x xz
        simpa only [B,union_assoc] using zk x xz) (by omega) (by simp only [Nat.reduceSub,Nat.one_mul]; omega)
    omega
  have thin {t} (zfree : QFree X.D (L 3) t)
      (window : (L 1).card+(L 2).card+((L 3).card-(r-2)) ≤ 2*r+3) :
      r ≤ (L 4).card+1+((L 3).card-t) := by
    apply LayerThirdPayment.test (c:=4) X.free zfree (by omega) (by decide) (sub 1) (sub 2) (sub 3) X.degree pk wk zk
    · omega
    · have h := Nat.mul_le_mul_right r (show 6 ≤ r-2 by omega)
      change (4-2)*((L 1).card+(L 2).card+((L 3).card-(r-2))) < (r-2)*(L 1).card
      rw [first]
      omega
  by_cases wide : a=1
  · have zero : m=0 := by omega
    have price := thin (X.free.mono_set (sub 3)) (by omega)
    change r ≤ (L 4).card+1+m at price
    omega
  have zero : a=0 := by omega
  have flat : (L 2).card=r := by omega
  have H := frame X reg large u root flat
  change ClaudeTsmall.DiagH X.D X.V L r r 3 u at H
  by_cases narrow : (L 3).card ≤ r
  · obtain ⟨z,zz,pays⟩ := ClaudeTsmall.cv_diag_full L X.free sub (by omega) le_rfl (by decide : 2 ≤ 3)
      (by omega) H.depth H.size narrow (ShapeClimbRoot.layer_disjoint (by decide : 2 < 3))
      H.quota H.step (fun _ zm => ShapeClimbRoot.parent_mem root (by decide : 1 ≤ 2) zm)
    have price := (X.degree z (sub 3 zz)).trans (card_le_card pays)
    change r ≤ (L 4).card at price
    omega
  have extra : m=1 := by dsimp [m] at *; omega
  have width : (L 3).card=r+1 := by omega
  by_cases acyclic : QFree X.D (L 3) (r+1)
  · have price := thin acyclic (by omega)
    omega
  have minZ (z) (zz : z ∈ L 3) : 1 ≤ (outN X.D (L 3) z).card := by
    by_contra! low
    apply acyclic (qfree_succ_of_sink (X.free.mono_set (sub 3)) width zz ?_)
    intro y yz zy
    have count := card_pos.mpr (show (outN X.D (L 3) z).Nonempty from ⟨y,mem_outN.mpr ⟨yz,zy⟩⟩)
    omega
  have clean := circle_keep H large width minZ pk zk
  have exactRow := (dt_reg (by omega : 1 ≤ r) (ball_q_one r (by omega)) (X.free.mono_set (sub 3))
    minZ (by simpa using width)).1
  obtain ⟨z,zz⟩ := card_pos.mp (show 0 < (L 3).card by omega)
  have inc : outN X.D X.V z ⊆ outN X.D (L 3) z ∪ L 4 := fun y yh =>
    (mem_union.mp (clean z zz yh)).elim (fun yz => mem_union_left _ (mem_outN.mpr ⟨yz,(mem_outN.mp yh).2⟩))
      (mem_union_right _)
  have count := (X.degree z (sub 3 zz)).trans ((card_le_card inc).trans (card_union_le ..))
  have one : (outN X.D (L 3) z).card=1 := exactRow z zz
  omega

end LeanCH.BR.LayerDiagonalPayment

#print axioms LeanCH.BR.LayerDiagonalPayment.frame
#print axioms LeanCH.BR.LayerDiagonalPayment.middle
#print axioms LeanCH.BR.LayerDiagonalPayment.circle_keep
#print axioms LeanCH.BR.LayerDiagonalPayment.second
#print axioms LeanCH.BR.LayerDiagonalPayment.third
