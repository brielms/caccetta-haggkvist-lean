import checkpoints.triangle_arbitrary_20261202.deletion.BlockerTriples

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

/-- On a set one vertex above the bound, restore a vertex hit by all tight
rows and erase two of its non-neighbours with no common parent in the set. -/
theorem restore_two {D : CH.Digraph} {W R : Finset ℕ} {q r t p b c : ℕ}
    (rw' : R⊆W) (order : R.card=q*t+1) (qp : 0<q) (tp : 0<t) (tr : t<r)
    (pw : p∈W) (fresh : p∉R) (pf : t≤(outN D R p).card)
    (floor : ∀ x∈R, t≤(outN D R x).card)
    (tight : ∀ x∈R, (outN D R x).card=t → D x p=true)
    (br : b∈R) (cr : c∈R) (ne : b≠c) (pb : D p b≠true) (pc : D p c≠true)
    (no : ∀ x∈R, (outN D R x).card+(if D x p=true then 1 else 0)=t+1 →
      D x b=true → D x c≠true) : DensePart D W q r := by
  classical
  let K := (R.erase b).erase c
  let V := insert p K
  have ce : c ∈ R.erase b := mem_erase.mpr ⟨ne.symm,cr⟩
  have kr : K⊆R := (erase_subset ..).trans (erase_subset ..)
  have size : V.card=q*t := by
    dsimp [V,K]
    rw [card_insert_of_notMem (fun h => fresh (kr h)),card_erase_of_mem ce,
      card_erase_of_mem br,order]
    have pos := Nat.mul_pos qp tp
    omega
  have row (x : ℕ) : (outN D K x).card + (if D x b=true then 1 else 0) +
      (if D x c=true then 1 else 0) = (outN D R x).card := by
    have h := delete_count (D:=D) ce x
    have j := delete_count (D:=D) br x
    change (outN D K x).card + _ = _ at h
    omega
  have restore (x : ℕ) : (outN D V x).card =
      (outN D K x).card + (if D x p=true then 1 else 0) := by
    have h := delete_count (D:=D) (mem_insert_self p K) x
    rw [erase_insert (fun m => fresh (kr m))] at h
    exact h.symm
  have w := card_le_card rw'
  refine ⟨V,insert_subset pw (kr.trans rw'),⟨p,mem_insert_self ..⟩,by omega,t,tp,tr,size.le,?_⟩
  intro x xv
  rw [restore]
  have h := row x
  rcases mem_insert.mp xv with rfl | xk
  · simp [pb,pc] at h
    omega
  · have xr := kr xk
    have low := floor x xr
    have funded : t+1 ≤ (outN D R x).card+(if D x p=true then 1 else 0) := by
      by_cases eq : (outN D R x).card=t
      · simp [eq,tight x xr eq]
      · omega
    have bound (v : ℕ) : (if D x v=true then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have h₁ := bound b
    have h₂ := bound c
    by_contra! fail
    have xb : D x b=true := by
      by_contra off
      simp only [off,ite_false] at h
      omega
    have xc : D x c=true := by
      by_contra off
      simp only [off,ite_false] at h
      omega
    exact no x xr (by omega) xb xc

/-- A pair that dominates the covering parents has no common parent in R.
Any proposed common parent itself has a covering parent, closing a digon or triangle. -/
theorem dominating_pair_misses {D : CH.Digraph} {R B : Finset ℕ} {b c : ℕ}
    (safe : QFree D R 3) (sub : B⊆R) (br : b∈R) (cr : c∈R)
    (cover : ∀ x∈R, ∃ h∈B, D h x=true)
    (dom : ∀ h∈B, h=b ∨ h=c ∨ D b h=true ∨ D c h=true) :
    ∀ x∈R, D x b=true → D x c≠true := by
  intro x xr xb xc
  obtain ⟨h,hb,hx⟩ := cover x xr
  rcases dom h hb with rfl | rfl | bh | ch
  · exact digonfree safe (by decide) xr (sub hb) xb hx
  · exact digonfree safe (by decide) xr (sub hb) xc hx
  · exact safe h 3 (by decide) (by decide) (.step xr hx (.step br xb (.step (sub hb) bh (.refl _))))
  · exact safe h 3 (by decide) (by decide) (.step xr hx (.step cr xc (.step (sub hb) ch (.refl _))))

/-- Four covering parents admit a dominating pair. The first four labels on
a backwards path are distinct by the exclusions of loops, digons and triangles. -/
theorem four_parent_pair {D : CH.Digraph} {B : Finset ℕ} (safe : QFree D B 3)
    (live : B.Nonempty) (four : B.card≤4) (parents : ∀ y∈B, ∃ x∈B, D x y=true) :
    ∃ b∈B, ∃ c∈B, b≠c ∧ ∀ h∈B, h=b ∨ h=c ∨ D b h=true ∨ D c h=true := by
  classical
  obtain ⟨v,vb⟩ := live
  obtain ⟨c,cb,cv⟩ := parents v vb
  obtain ⟨u,ub,uc⟩ := parents c cb
  obtain ⟨b,bb,bu⟩ := parents u ub
  have cv' : c≠v := fun eq => loopfree safe (by decide) vb (eq ▸ cv)
  have uc' : u≠c := fun eq => loopfree safe (by decide) cb (eq ▸ uc)
  have bu' : b≠u := fun eq => loopfree safe (by decide) ub (eq ▸ bu)
  have uv : u≠v := fun eq => digonfree safe (by decide) cb vb cv (eq ▸ uc)
  have bc : b≠c := fun eq => digonfree safe (by decide) ub cb uc (eq ▸ bu)
  have bv : b≠v := fun eq => safe v 3 (by decide) (by decide)
    (.step ub (eq ▸ bu) (.step cb uc (.step vb cv (.refl _))))
  have all : ({b,u,c,v} : Finset ℕ)=B := by
    apply eq_of_subset_of_card_le (by simp [insert_subset_iff,bb,ub,cb,vb])
    simpa [bu',bc,bv,uc',uv,cv'] using four
  refine ⟨b,bb,c,cb,bc,?_⟩
  intro h hb
  rw [←all] at hb
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> tauto



/-- The heads of the restored vertex cannot hit its parents. If too many
such parents lie in R, these heads are themselves a smaller dense set. -/
theorem bank_width {D : CH.Digraph} {R W B : Finset ℕ} {p t r : ℕ}
    (safe : QFree D W 3) (rw' : R⊆W) (br : B⊆R) (pw : p∈W)
    (bp : ∀ b∈B, D b p=true) (size : R.card=3*t+1)
    (heads : (outN D R p).card=t) (floor : ∀ x∈R, t≤(outN D R x).card)
    (tp : 0<t) (tr : t<r) :
    DensePart D W 3 r ∨ B.card ≤ t+1+(t-1)/3 := by
  classical
  let H := outN D R p
  let K := R \ (B∪H)
  have hr : H⊆R := outN_subset
  have di : Disjoint B H := disjoint_left.mpr fun b hb hh =>
    digonfree safe (by decide) pw (rw' (br hb)) (mem_outN.mp hh).2 (bp b hb)
  have mass := card_sdiff_add_card_eq_card (union_subset br hr)
  rw [card_union_of_disjoint di] at mass
  change K.card+(B.card+H.card)=R.card at mass
  change H.card=t at heads
  let d := (t-1)/3+1
  by_cases low : ∃ x∈H, (outN D H x).card<d
  · obtain ⟨x,xh,small⟩ := low
    have row := floor x (hr xh)
    have sub : outN D R x ⊆ outN D H x ∪ K := by
      intro y hy
      obtain ⟨yr,xy⟩ := mem_outN.mp hy
      by_cases yh : y∈H
      · exact mem_union_left _ (mem_outN.mpr ⟨yh,xy⟩)
      apply mem_union_right _ (mem_sdiff.mpr ⟨yr,?_⟩)
      intro h
      have yb := (mem_union.mp h).resolve_right yh
      exact safe p 3 (by decide) (by decide)
        (.step (rw' (hr xh)) (mem_outN.mp xh).2 (.step (rw' yr) xy (.step pw (bp y yb) (.refl _))))
    have bound := (card_le_card sub).trans (card_union_le ..)
    dsimp [d] at small
    exact Or.inr (by omega)
  push Not at low
  have cardW := card_le_card rw'
  refine Or.inl ⟨H,hr.trans rw',card_pos.mp (by omega),by omega,d,?_,?_,?_,low⟩ <;>
    dsimp [d] <;> omega

/-- The tight rows that can obstruct deletion of a third vertex. -/
def commonBank (D : CH.Digraph) (U : Finset ℕ) (a p t : ℕ) :=
  ((U.erase a).erase p).filter (fun x => (outN D U x).card=t+2 ∧ D x a=true ∧ D x p=true)

/-- Covering every pair through b in a set of order 2t+1 needs three
suppliers if one of the suppliers hitting b has at most t heads in the set. -/
theorem three_suppliers {D : CH.Digraph} {X Q : Finset ℕ} {t b : ℕ}
    (size : X.card=2*t+1) (bx : b∈X)
    (cap : ∀ x∈Q, (outN D X x).card≤t+1)
    (short : ∃ g∈Q, D g b=true ∧ (outN D X g).card≤t)
    (pairs : ∀ c∈X, b≠c → ∃ x∈Q, D x b=true ∧ D x c=true) :
    3≤(inN D Q b).card := by
  classical
  obtain ⟨g,gq,gb,small⟩ := short
  let Z := X \ outN D X g
  let A := (inN D Q b).erase g
  have gi : g∈inN D Q b := mem_inN.mpr ⟨gq,gb⟩
  have sum := card_sdiff_add_card_eq_card (show outN D X g⊆X from outN_subset)
  change Z.card+(outN D X g).card=X.card at sum
  have bo : b∉Z := fun h => (mem_sdiff.mp h).2 (mem_outN.mpr ⟨bx,gb⟩)
  have grants (c) (cz : c∈Z) : ∃ x∈A, D x c=true := by
    obtain ⟨cx,cg⟩ := mem_sdiff.mp cz
    obtain ⟨x,xq,xb,xc⟩ := pairs c cx (fun eq => bo (eq.symm ▸ cz))
    have ne : x≠g := fun eq => cg (mem_outN.mpr ⟨cx,eq ▸ xc⟩)
    exact ⟨x,mem_erase.mpr ⟨ne,mem_inN.mpr ⟨xq,xb⟩⟩,xc⟩
  obtain ⟨c,cz⟩ := card_pos.mp (show 0<Z.card by omega)
  obtain ⟨h,ha,_⟩ := grants c cz
  have hi := mem_inN.mp (mem_of_mem_erase ha)
  have bound := cap h hi.1
  by_contra! few
  have ac : A.card≤1 := by dsimp [A]; rw [card_erase_of_mem gi]; omega
  have sub : insert b Z ⊆ outN D X h := by
    apply insert_subset (mem_outN.mpr ⟨bx,hi.2⟩)
    intro z hz
    obtain ⟨x,xa,xz⟩ := grants z hz
    have eq : x=h := card_le_one.mp ac x xa h ha
    exact mem_outN.mpr ⟨(mem_sdiff.mp hz).1,eq ▸ xz⟩
  have n := card_le_card sub
  rw [card_insert_of_notMem bo] at n
  omega

/-- After restoring p, every pair among its 2t+1 missed labels must have a
common parent at exactly the new floor. Count all partners of each label:
at least three distinct exact-degree parents are necessary. -/
theorem restore_pair_cover {D : CH.Digraph} {W R : Finset ℕ} {r t p : ℕ}
    (rw' : R⊆W) (size : R.card=3*t+1) (tp : 0<t) (tr : t<r)
    (pw : p∈W) (fresh : p∉R) (heads : (outN D R p).card=t)
    (floor : ∀ x∈R, t≤(outN D R x).card)
    (paid : ∀ x∈R, (outN D R x).card=t → D x p=true)
    (cover : ∀ y∈R, ∃ x∈R, (outN D R x).card=t ∧ D x y=true) :
    let X := R \ outN D R p
    let Q := R.filter (fun x => (outN D R x).card+(if D x p=true then 1 else 0)=t+1)
    DensePart D W 3 r ∨ (X.card=2*t+1 ∧
      (∀ b∈X, ∀ c∈X, b≠c → ∃ x∈Q, D x b=true ∧ D x c=true) ∧
      ∀ b∈X, 3≤(inN D Q b).card) := by
  classical
  intro X Q
  by_cases dense : DensePart D W 3 r
  · exact Or.inl dense
  have xr : X ⊆ R := sdiff_subset
  have sizeX := card_sdiff_add_card_eq_card (show outN D R p ⊆ R from outN_subset)
  change X.card+(outN D R p).card=R.card at sizeX
  have width : X.card=2*t+1 := by omega
  have misses (b) (bx : b∈X) : D p b≠true := fun h => (mem_sdiff.mp bx).2 (mem_outN.mpr ⟨xr bx,h⟩)
  have joint (b) (bx : b∈X) (c) (cx : c∈X) (ne : b≠c) :
      ∃ x∈Q, D x b=true ∧ D x c=true := by
    by_contra! none
    apply dense
    apply restore_two rw' size (by decide) tp tr pw fresh heads.ge floor paid
      (xr bx) (xr cx) ne (misses b bx) (misses c cx)
    exact fun x xm h => none x (mem_filter.mpr ⟨xm,h⟩)
  have mono (y : ℕ) : (outN D X y).card ≤ (outN D R y).card :=
    card_le_card fun _ h => mem_outN.mpr ⟨xr (mem_outN.mp h).1,(mem_outN.mp h).2⟩
  refine Or.inr ⟨width,joint,?_⟩
  intro b bx
  apply three_suppliers width bx _ _ (joint b bx)
  · intro y yq
    have h := (mem_filter.mp yq).2
    have v := mono y
    omega
  · obtain ⟨g,gr,small,gb⟩ := cover b (xr bx)
    have gq : g∈Q := mem_filter.mpr ⟨gr,by simp [small,paid g gr small]⟩
    exact ⟨g,gq,gb,(mono g).trans small.le⟩


/-- In a failed reduction every pair in the common bank needs an exact-degree
common predecessor after restoring p, and a bank member missed by that pair.
In particular a bank of four always yields a reduction. -/
theorem bank_or_reduction {D : CH.Digraph} {W U : Finset ℕ} {r t a p : ℕ}
    (safe : QFree D W 3) (uw : U⊆W) (size : U.card=3*(t+1)) (pos : 0<t) (tr : t<r)
    (au : a∈U) (pu : p∈U.erase a) (weak : (outN D U a).card<t+1)
    (tight : (outN D U p).card=t+1) (parent : D p a=true) :
    let R := (U.erase a).erase p
    let B := commonBank D U a p t
    LowTriple D U (t+1) ∨ DensePart D W 3 r ∨
      (5≤B.card ∧ B.card≤t+1+(t-1)/3 ∧ (∀ y∈R, ∃ x∈B, D x y=true) ∧
       (∀ b∈B, ∀ c∈B, b≠c →
         (∃ x∈R, (outN D R x).card+(if D x p=true then 1 else 0)=t+1 ∧
           D x b=true ∧ D x c=true) ∧
         ∃ h∈B, h≠b ∧ h≠c ∧ D b h≠true ∧ D c h≠true) ∧
       let X := R \ outN D R p
       let Q := R.filter (fun x => (outN D R x).card+(if D x p=true then 1 else 0)=t+1)
       X.card=2*t+1 ∧ (∀ b∈X, ∀ c∈X, b≠c → ∃ x∈Q, D x b=true ∧ D x c=true) ∧
         ∀ b∈X, 3≤(inN D Q b).card) := by
  classical
  intro R B
  rcases common_parents_or_transfer uw size pos tr au pu weak tight parent with
    early | dense | ⟨rs,floor,paid,sourceCover⟩
  · exact Or.inl early
  · exact Or.inr (Or.inl dense)
  by_cases dense : DensePart D W 3 r
  · exact Or.inr (Or.inl dense)
  have rw' : R⊆W := (erase_subset ..).trans ((erase_subset ..).trans uw)
  have br : B⊆R := filter_subset _ _
  have pw := uw (mem_of_mem_erase pu)
  have fresh : p∉R := notMem_erase _ _
  have pf : (outN D R p).card=t := by
    have h := delete_count (D:=D) au p
    have j := delete_count (D:=D) pu p
    simp only [parent,ite_true] at h
    simp [loopfree safe (by decide) pw] at j
    change (outN D ((U.erase a).erase p) p).card=t
    omega
  have cover (y) (yr : y∈R) : ∃ x∈B, D x y=true := by
    obtain ⟨x,xr,old,xa,xp,xy⟩ := sourceCover y yr
    exact ⟨x,mem_filter.mpr ⟨xr,old,xa,xp⟩,xy⟩
  have misses (b) (bb : b∈B) : D p b≠true := fun pb =>
    digonfree safe (by decide) pw (rw' (br bb)) pb (mem_filter.mp bb).2.2.2
  have joint (b) (bb : b∈B) (c) (cb : c∈B) (ne : b≠c) :
      ∃ x∈R, (outN D R x).card+(if D x p=true then 1 else 0)=t+1 ∧ D x b=true ∧ D x c=true := by
    by_contra! none
    exact dense (restore_two rw' rs (by decide) pos tr pw fresh pf.ge floor paid
      (br bb) (br cb) ne (misses b bb) (misses c cb) none)
  have gap (b) (bb : b∈B) (c) (cb : c∈B) (ne : b≠c) :
      ∃ h∈B, h≠b ∧ h≠c ∧ D b h≠true ∧ D c h≠true := by
    by_contra! none
    have dom (h) (hb : h∈B) : h=b ∨ h=c ∨ D b h=true ∨ D c h=true := by
      by_cases h₁ : h=b
      · exact Or.inl h₁
      by_cases h₂ : h=c
      · exact Or.inr (Or.inl h₂)
      by_cases h₃ : D b h=true
      · exact Or.inr (Or.inr (Or.inl h₃))
      exact Or.inr (Or.inr (Or.inr (none h hb h₁ h₂ h₃)))
    obtain ⟨x,xr,_,xb,xc⟩ := joint b bb c cb ne
    exact dominating_pair_misses (safe.mono_set rw') br (br bb) (br cb) cover dom x xr xb xc
  have large : 5≤B.card := by
    by_contra! small
    obtain ⟨y,yr⟩ := card_pos.mp (show 0<R.card by change R.card=3*t+1 at rs; omega)
    obtain ⟨x,xb,_⟩ := cover y yr
    obtain ⟨b,bb,c,cb,ne,dom⟩ := four_parent_pair (safe.mono_set (br.trans rw'))
      ⟨x,xb⟩ (by omega) (fun u ub => cover u (br ub))
    obtain ⟨h,hb,h₁,h₂,h₃,h₄⟩ := gap b bb c cb ne
    exact (dom h hb).elim h₁ (fun other => other.elim h₂ (fun ed => ed.elim h₃ h₄))
  have upper := (bank_width safe rw' br pw (fun b bb => (mem_filter.mp bb).2.2.2) rs pf floor pos tr).resolve_left dense
  have smallCover (y) (yr : y∈R) : ∃ x∈R, (outN D R x).card=t ∧ D x y=true := by
    obtain ⟨x,xb,xy⟩ := cover y yr
    obtain ⟨xr,old,xa,xp⟩ := mem_filter.mp xb
    have ca := delete_count (D:=D) au x
    have cp := delete_count (D:=D) pu x
    simp only [xa,xp,ite_true] at ca cp
    exact ⟨x,xr,by change (outN D ((U.erase a).erase p) x).card=t; omega,xy⟩
  have incidence := (restore_pair_cover rw' rs pos tr pw fresh pf floor paid smallCover).resolve_left dense
  exact Or.inr (Or.inr ⟨large,upper,cover,
    fun b bb c cb ne => ⟨joint b bb c cb ne,gap b bb c cb ne⟩,incidence⟩)


/-- Choose any split with a side of size 3(t+1), for t between one and three.
If it stalls, either a lower-degree dense part exists or one side can transfer
three rows that all began at or below quota. The other degree is arbitrary. -/
theorem settled_transfer {D : CH.Digraph} {W S : Finset ℕ} {t e : ℕ}
    (safe : QFree D W 3) (tp : 0<t) (small : t≤3) (ep : 0<e)
    (order : W.card=3*(t+1+e)) (sw : S⊆W) (ss : S.card=3*(t+1))
    (rows : ∀ x∈W, t+1+e≤(outN D W x).card) :
    DensePart D W 3 (t+1+e) ∨ ∃ T ⊆ W, T.card=3*(t+1) ∧ Exchanges D W (t+1) e S T ∧
      (LowTriple D T (t+1) ∨ LowTriple D (W \ T) e) := by
  classical
  obtain dense | ⟨T,tw,sz,path,⟨a,atT,wa⟩,⟨b,bu,wb⟩,_,blocked⟩ :=
    settle (q:=3) (by decide) (by omega) ep order sw ss rows
  · exact Or.inl dense
  have two := blocked a atT wa b bu wb
  by_cases h : (guards D T (t+1) a b).Nonempty
  · obtain ⟨p,pg⟩ := h
    obtain ⟨pt,tight,pa,_⟩ := mem_filter.mp pg
    have ne : p≠a := fun eq => loopfree safe (by decide) (tw atT) (eq ▸ pa)
    rcases bank_or_reduction (r:=t+1+e) safe tw sz tp (by omega) atT
        (mem_erase.mpr ⟨ne,pt⟩) wa tight pa with move | dense | ⟨lo,hi,_⟩
    · exact Or.inr ⟨T,tw,sz,path,Or.inl move⟩
    · exact Or.inl dense
    · omega
  rw [not_nonempty_iff_eq_empty.mp h,empty_union] at two
  obtain ⟨p,pg,x,xg,ne⟩ := one_lt_card.mp (show 1<(guards D (W \ T) e b a).card by omega)
  obtain ⟨pu,pt,pb,_⟩ := mem_filter.mp pg
  obtain ⟨xu,xt,xb,_⟩ := mem_filter.mp xg
  exact Or.inr ⟨T,tw,sz,path,Or.inr
    (two_parents_move (safe.mono_set sdiff_subset) bu pu xu ne wb pt xt pb xb)⟩


end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.restore_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.restore_two

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.restore_pair_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.restore_pair_cover

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.bank_or_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.bank_or_reduction

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.settled_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.settled_transfer
