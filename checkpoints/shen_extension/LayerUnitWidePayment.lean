import checkpoints.shen_extension.LayerWindowManyTails
import checkpoints.shen_extension.LayerWindowPayment
import checkpoints.shen_extension.R10WideTail

namespace LeanCH.BR.LayerUnitWidePayment
open Finset BRq2 BRq3 BR45 LayerWindowReach

/-- Payment after charging an isolated set of at most one label in the preceding shell. -/
theorem of_erasure {D : CH.Digraph} {V E P W Z F S : Finset ℕ} {q r d : ℕ}
    (free : QFree D V q) (large : 5 ≤ r) (rq : r ≤ q)
    (budget : q / 2 + d+3 ≤ q) (es : E ⊆ V) (ps : P ⊆ V) (ws : W ⊆ V) (zs : Z ⊆ V)
    (pw : P.card ≤ r) (ww : W.card = r + 1) (zw : Z.card ≤ r)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W)
    (sw : S ⊆ W) (one : S.card ≤ 1) (time : (W \ S).card + 1 ≤ q)
    (fast : (W \ S).card ≤ (q / 2 - 1) * 3)
    (closed : ∀ v ∈ W \ S, outN D V v ⊆ (W \ S) ∪ Z)
    (zk : ∀ v ∈ Z, outN D V v ⊆ (E ∪ W) ∪ (Z ∪ F))
    (advance : ∀ x ∈ E, ∃ p ∈ P, ∃ n, n ≤ d ∧ Walk D V x p n)
    (uniquePred : ∀ z ∈ Z, ∀ x ∈ E, D z x = true → ∀ a ∈ W, ∀ b ∈ W,
      D a z = true → D b z = true → a = b) : r ≤ F.card+1 := by
  classical
  let A := W \ S
  let T := Z.filter fun z => (outN D E z).Nonempty
  let G := F ∪ S
  have aw : A ⊆ W := sdiff_subset
  have av := aw.trans ws
  have pd (v) (vp : v ∈ P) := degree v (ps vp)
  have size : A.card + S.card = W.card := card_sdiff_add_card_eq_card sw
  change A.card+1 ≤ q at time
  have ak (v) (va : v ∈ A) : outN D V v ⊆ A ∪ Z := closed v va
  have fan {b} (ba : b ∈ A) (sink : ∀ y ∈ A, ¬D b y = true) : Z = outN D V b := by
    have incl : outN D V b ⊆ Z := fun y hy =>
      (mem_union.mp (ak b ba hy)).resolve_left (fun ya => sink y ya (mem_outN.mp hy).2)
    exact (eq_of_subset_of_card_le incl (zw.trans (degree b (av ba)))).symm
  obtain ⟨s,sa,sink⟩ := exists_sink (free.mono_set av) (card_pos.mp (by omega)) (by omega)
  have sf := fan sa sink
  have width : Z.card = r := le_antisymm zw (by rw [sf]; exact degree s (av sa))
  have noReturn {a z} (aa : a ∈ A) (zz : z ∈ Z) (za : D z a = true) : False := by
    obtain ⟨b,ba,stop,m,room,path⟩ := reach_sink_of_card (free.mono_set av) (by omega) aa
    have edge := (mem_outN.mp ((fan ba stop) ▸ zz)).2
    exact free a (m+2) (by omega) (by omega) (((path.mono av).snoc (zs zz) edge).snoc (av aa) za)
  have tz : T ⊆ Z := filter_subset _ _
  have bound := LayerWindowManyTails.private_tail_cap (free.mono_set av) (by omega)
    (show 2 ≤ A.card by omega) tz (fun v va => degree v (av va)) ak (by
      intro t ht a aa b ba at' bt
      obtain ⟨_,p,ph⟩ := mem_filter.mp ht
      exact uniquePred t (tz ht) p (mem_outN.mp ph).1 (mem_outN.mp ph).2 a (aw aa) b (aw ba) at' bt)
  have cap : T.card ≤ 1 := by omega
  have keep (z) (zz : z ∈ Z) (clean : z ∉ T) : outN D V z ⊆ Z ∪ G := by
    intro y hy
    have edge := (mem_outN.mp hy).2
    rcases mem_union.mp (zk z zz hy) with old | forward
    · rcases mem_union.mp old with yp | yw
      · exact (clean (mem_filter.mpr ⟨zz,y,mem_outN.mpr ⟨yp,edge⟩⟩)).elim
      · have sy : y ∈ S := by
          by_contra no
          exact noReturn (mem_sdiff.mpr ⟨yw,no⟩) zz edge
        exact mem_union_right _ (mem_union_right _ sy)
    · exact (mem_union.mp forward).elim (fun yz => mem_union_left _ yz) (fun yf => mem_union_right _ (mem_union_left _ yf))
  by_contra! unpaid
  have sg := card_union_le F S
  have short : G.card < r := by change (F ∪ S).card < r; omega
  by_cases live : T.Nonempty
  · obtain ⟨t,ht⟩ := live
    obtain ⟨_,x,xh⟩ := mem_filter.mp ht
    obtain ⟨p,pp,j,jd,xp⟩ := advance x (mem_outN.mp xh).1
    have tx := (mem_outN.mp xh).2
    have zz := tz ht
    have st := (mem_outN.mp (sf ▸ zz)).2
    have base : (seen D V t A 1).Nonempty := ⟨s,mem_inter.mpr ⟨sa,
      ball_step (self_mem_ball (k:=0) (D:=fun a b => D b a) (zs zz)) (av sa) st⟩⟩
    obtain ⟨two,three⟩ := three_near (by omega : 3 ≤ Z.card) (free.mono_set zs) zs
      (by omega) zz short (fun v h => degree v (zs h))
      (fun v vz ne => keep v vz (fun vt => ne (card_le_one.mp cap v vt t ht)))
    have allA := fill_at (g:=3) (by omega : 2 ≤ q/2) (free.mono_set av) av
      (by omega) fast (by omega) base two three (fun v h => degree v (av h)) ak
    let R := fun i => ball (fun a b => D b a) V t i
    have reached {a} (aa : a ∈ A) : a ∈ R (q/2) := (mem_inter.mp (allA aa)).2
    have next {i a b} (va : a ∈ V) (ab : D a b = true) (near : b ∈ R i) : a ∈ R (i+1) :=
      ball_step near va ab
    obtain ⟨b,bp,stop⟩ := exists_sink (free.mono_set ps) ⟨p,pp⟩ (by omega)
    have bHits : ∃ a ∈ A, D b a = true := by
      by_contra! no
      have only : outN D V b ⊆ S := by
        intro y hy
        have edge := (mem_outN.mp hy).2
        have yw := (mem_union.mp (pk b bp hy)).resolve_left (fun yp => stop y yp edge)
        by_contra notS
        simp [no y (mem_sdiff.mpr ⟨yw,notS⟩)] at edge
      have few := (pd b bp).trans (card_le_card only)
      omega
    obtain ⟨a,aa,ba⟩ := bHits
    have bnear := next (ps bp) ba (reached aa)
    have pnear : p ∈ R (q/2+2) := by
      by_cases hits : ∃ x ∈ A, D p x = true
      · obtain ⟨x,xa,px⟩ := hits
        exact ball_mono_radius (by omega : q/2+1 ≤ q/2+2) (next (ps pp) px (reached xa))
      · have pb : D p b = true := by
          by_contra absent
          have ne : p ≠ b := fun eq => hits ⟨a,aa,eq ▸ ba⟩
          have only : outN D V p ⊆ ((P.erase p).erase b) ∪ S := by
            intro y hy
            have edge := (mem_outN.mp hy).2
            rcases mem_union.mp (pk p pp hy) with yp | yw
            · apply mem_union_left
              exact mem_erase.mpr ⟨fun eq => absent (eq ▸ edge),
                mem_erase.mpr ⟨fun eq => loopfree free (by omega) (ps pp) (eq ▸ edge),yp⟩⟩
            · apply mem_union_right
              by_contra no
              exact hits ⟨y,mem_sdiff.mpr ⟨yw,no⟩,edge⟩
          have few := (pd p pp).trans ((card_le_card only).trans (card_union_le ..))
          have ep := card_erase_add_one pp
          have eb := card_erase_add_one (mem_erase.mpr ⟨ne.symm,bp⟩ : b ∈ P.erase p)
          omega
        exact next (ps pp) pb bnear
    obtain ⟨_,m,room,path⟩ := mem_ball.mp pnear
    have back := xp.append (path.reverse_of_mem (zs zz))
    exact free t (j+m+1) (by omega) (by omega) (.step (es (mem_outN.mp xh).1) tx back)
  · obtain ⟨b,bz,stop⟩ := exists_sink (free.mono_set zs) (card_pos.mp (by omega)) (by omega)
    have only : outN D V b ⊆ G := fun y hy => (mem_union.mp (keep b bz
      (fun bt => live ⟨b,bt⟩) hy)).resolve_left (fun yz => stop y yz (mem_outN.mp hy).2)
    exact short.not_ge ((degree b (zs bz)).trans (card_le_card only))

/-- In a unit-wide window the extra vertex pays for all back arcs if each deep
target can advance to the last flat layer within the indicated clock. -/
theorem window {D : CH.Digraph} {V E P W Z F : Finset ℕ} {q r d : ℕ}
    (free : QFree D V q) (large : 5 ≤ r) (slack : r + 2 ≤ q)
    (budget : q / 2 + d+3 ≤ q) (es : E ⊆ V) (ps : P ⊆ V) (ws : W ⊆ V) (zs : Z ⊆ V)
    (pw : P.card ≤ r) (ww : W.card = r + 1) (zw : Z.card ≤ r)
    (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (pk : ∀ v ∈ P, outN D V v ⊆ P ∪ W)
    (wk : ∀ v ∈ W, outN D V v ⊆ P ∪ (W ∪ Z))
    (zk : ∀ v ∈ Z, outN D V v ⊆ (E ∪ W) ∪ (Z ∪ F))
    (advance : ∀ x ∈ E, ∃ p ∈ P, ∃ n, n ≤ d ∧ Walk D V x p n)
    (uniquePred : ∀ z ∈ Z, ∀ x ∈ E, D z x = true → ∀ a ∈ W, ∀ b ∈ W,
      D a z = true → D b z = true → a = b) : r ≤ F.card+1 := by
  classical
  let S := W.filter fun w => (outN D P w).Nonempty
  let A := W \ S
  have sw : S ⊆ W := filter_subset _ _
  have aw : A ⊆ W := sdiff_subset
  have pd (v) (vp : v ∈ P) := degree v (ps vp)
  have one : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro v vh w wh
    obtain ⟨vw,p,ph⟩ := mem_filter.mp vh
    obtain ⟨ww',b,bh⟩ := mem_filter.mp wh
    exact R10WideTail.one_tail free ps ws pw ww.le slack pd pk vw ww' (mem_outN.mp ph).1
      (mem_outN.mp bh).1 (mem_outN.mp ph).2 (mem_outN.mp bh).2
  have size : A.card + S.card = W.card := card_sdiff_add_card_eq_card sw
  have ak (v) (va : v ∈ A) : outN D V v ⊆ A ∪ Z := by
    intro y hy
    have vy := (mem_outN.mp hy).2
    have outside : y ∉ P := fun yp => (mem_sdiff.mp va).2 (mem_filter.mpr
      ⟨aw va,y,mem_outN.mpr ⟨yp,vy⟩⟩)
    rcases mem_union.mp ((mem_union.mp (wk v (aw va) hy)).resolve_left outside) with yw | yz
    · apply mem_union_left
      apply mem_sdiff.mpr
      refine ⟨yw,?_⟩
      intro sy
      obtain ⟨_,p,hp⟩ := mem_filter.mp sy
      exact R10WideTail.tail_source free ps ws pw ww.le slack pd pk yw (mem_outN.mp hp).1
        (mem_outN.mp hp).2 (aw va) vy
    · exact mem_union_right _ yz
  exact of_erasure free large (by omega) budget es ps ws zs pw ww zw degree pk sw one
    (by change A.card+1 ≤ q; omega) (by change A.card ≤ (q/2-1)*3; omega) ak zk advance uniquePred

/-- Law U for a flat prefix, one unit-wide shell below the top, and a top
of width at most the outdegree, at every depth up to the half radius. -/
theorem on_source {q r : ℕ} (X : ShenMinimumOrder.Source q r)
    (large : 5 ≤ r) (u : ℕ) (root : u ∈ X.V) (slack : r + 2 ≤ q)
    (k : ℕ) (height : 3 ≤ k) (half : k ≤ (q + 1) / 2) :
    let L := fun i => DotTwoPassShellTransport.layer X.D X.V i u
    (∀ i, 1 ≤ i → i+1 < k → (L i).card = r) →
    (L (k-1)).card = r+1 → (L k).card ≤ r → r ≤ (L (k+1)).card+1 := by
  classical
  intro L flat wide narrow
  let E := (range (k-1)).biUnion L
  have sub (i : ℕ) : L i ⊆ X.V := fun _ hx => ball_subset (ShapeClimbRoot.mem_layer.mp hx).1
  have es : E ⊆ X.V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact sub i xi
  have dep (i : ℕ) (_ : i ≤ k) (x) (xi : x ∈ L i) : Walk X.D X.V u x i := by
    obtain ⟨xb,no⟩ := ShapeClimbRoot.mem_layer.mp xi
    obtain ⟨xv,j,ji,path⟩ := mem_ball.mp xb
    by_cases same : j = i
    · simpa only [same] using path
    · exact (no (mem_ball.mpr ⟨xv,j,by omega,path⟩)).elim
  have heads (i : ℕ) (i1 : 1 ≤ i) (ik : i ≤ k) (v) (vi : v ∈ L i) (x) (xh : x ∈ outN X.D X.V v) :
      ∃ j, j ≤ i+1 ∧ x ∈ L j := by
    obtain ⟨j,_,bound,xj⟩ := ShapeClimbRoot.head_mem X.free root i1 (by omega) vi xh
    exact ⟨j,bound,xj⟩
  have keep := R10WideTail.noBack_lt (k:=k-1) L X.free sub (by omega) (by omega)
    (fun i hi => dep i (by omega)) (fun i h1 hi => flat i h1 (by omega))
    (fun i _ _ v hv => X.degree v (sub i hv)) (fun i hi hi' => heads i hi (by omega))
  have prev : k-2+1 = k-1 := by omega
  have top : k-1+1 = k := by omega
  have wkLow := R10WideTail.top_back_low (k:=k-1) L X.free sub slack (by omega)
    (fun i hi => dep i (by omega)) (fun i h1 hi => flat i h1 (by omega))
    (fun i _ _ v hv => X.degree v (sub i hv)) (fun i hi hi' => heads i hi (by omega))
    (by
      intro w hw
      have pred := ShapeClimbRoot.parent_mem (i:=k-2) root (by omega)
        (show w ∈ L (k-2+1) by rwa [prev])
      simpa only [show k-1-1 = k-2 by omega] using pred)
  have next {i v} (pos : 1 ≤ i) (ik : i < k-2) (vi : v ∈ L i) :
      ∃ w ∈ L (i+1), X.D v w = true := by
    by_contra! no
    have few : outN X.D X.V v ⊆ (L i).erase v := by
      intro y hy
      have edge := (mem_outN.mp hy).2
      refine mem_erase.mpr ⟨fun eq => loopfree X.free (by omega) (sub i vi) (eq ▸ edge),?_⟩
      exact (mem_union.mp (keep i pos (by omega) v vi hy)).resolve_right (fun yn => by
        simp [no y yn] at edge)
    have small := (X.degree v (sub i vi)).trans (card_le_card few)
    have erase := card_erase_add_one vi
    have width := flat i pos (by omega)
    omega
  have advance (j n : ℕ) (j1 : 1 ≤ j) (endAt : j+n = k-2) (x) (xj : x ∈ L j) :
      ∃ p ∈ L (k-2), Walk X.D X.V x p n := by
    induction n generalizing j x with
    | zero =>
      have eq : j = k-2 := by omega
      exact ⟨x,eq ▸ xj,.refl x⟩
    | succ n ih =>
      obtain ⟨y,yn,xy⟩ := next j1 (by omega) xj
      obtain ⟨p,pp,path⟩ := ih (j+1) (by omega) (by omega) y yn
      exact ⟨p,pp,.step (sub _ yn) xy path⟩
  apply window X.free large slack (d:=k-3) (by omega) es (sub (k-2)) (sub (k-1)) (sub k)
    (flat (k-2) (by omega) (by omega)).le wide narrow X.degree
  · intro v hv
    simpa only [prev] using keep (k-2) (by omega) (by omega) v hv
  · intro w wh x xh
    obtain ⟨j,jk,xj⟩ := heads (k-1) (by omega) (by omega) w wh x xh
    have lo : k-2 ≤ j := by
      by_contra! low
      exact wkLow w wh j (by omega) x xj (mem_outN.mp xh).2
    rcases (show j = k-2 ∨ j = k-1 ∨ j = k by omega) with a | a | a <;> subst j
    · exact mem_union_left _ xj
    · exact mem_union_right _ (mem_union_left _ xj)
    · exact mem_union_right _ (mem_union_right _ xj)
  · intro z zh x xh
    obtain ⟨j,jk,xj⟩ := heads k (by omega) le_rfl z zh x xh
    rcases (show j < k-1 ∨ j = k-1 ∨ j = k ∨ j = k+1 by omega) with low | a | a | a
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_range.mpr low,xj⟩))
    · exact mem_union_left _ (mem_union_right _ (a ▸ xj))
    · exact mem_union_right _ (mem_union_left _ (a ▸ xj))
    · exact mem_union_right _ (mem_union_right _ (a ▸ xj))
  · intro x xe
    obtain ⟨j,jh,xj⟩ := mem_biUnion.mp xe
    have low := mem_range.mp jh
    have pos : 1 ≤ j := by
      by_contra! no
      have eq : j = 0 := by omega
      subst j
      exact (ShapeClimbRoot.mem_layer.mp xj).2 (ShapeClimbRoot.mem_layer.mp xj).1
    obtain ⟨p,pp,path⟩ := advance j (k-2-j) pos (by omega) x xj
    exact ⟨p,pp,k-2-j,by omega,path⟩
  · intro z zh x xe zx a aw b bw az bz
    obtain ⟨j,jh,xj⟩ := mem_biUnion.mp xe
    have low := mem_range.mp jh
    exact R10WideTail.deep_pred_unique L X.free sub slack height (by omega) dep flat wide
      (fun i _ _ v hv => X.degree v (sub i hv)) (fun i hi hi' => heads i hi (by omega))
      (sub k zh) (by omega) xj zx aw bw az bz

end LeanCH.BR.LayerUnitWidePayment

#print axioms LeanCH.BR.LayerUnitWidePayment.window
#print axioms LeanCH.BR.LayerUnitWidePayment.on_source
