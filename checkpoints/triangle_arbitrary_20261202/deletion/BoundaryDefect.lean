import checkpoints.triangle_arbitrary_20261202.deletion.MergedDonor
import checkpoints.triangle_arbitrary_20261202.deletion.DirectedTransfer
import LeanCH.BR.BRWeightedPressureFrontier
import LeanCH.BR.BRSubstitutionWalk
import checkpoints.shen_extension.BoundaryDebtColumns
import checkpoints.shen_extension.RootRegularBridge

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

/-- Replace h by a two-vertex directed path with the external incidences of
h. Only the arc from the original to the copy lies inside a fibre. -/
theorem ordered_copy {D : CH.Digraph} {V : Finset ℕ} {q d h v : ℕ}
    (safe : QFree D V q) (qp : 0<q) (hv : h∈V) (fresh : v∉V)
    (paid : ∀ x∈V, d≤(outN D V x).card+(if D x h=true then 1 else 0)) :
    ∃ E : CH.Digraph, QFree E (insert v V) q ∧
      (∀ x∈insert v V, d≤(outN E (insert v V) x).card) ∧
      d<(outN E (insert v V) h).card := by
  classical
  let S := insert v V
  let f (x : ℕ) := if x=v then h else x
  let E : CH.Digraph := fun x y => if x=h ∧ y=v then true else D (f x) (f y)
  have ne {x} (xv : x∈V) : x≠v := fun eq => fresh (eq ▸ xv)
  have old {x} (xv : x∈V) : f x=x := by simp [f,ne xv]
  have fp : f v=h := by simp [f]
  have onto (x) (xs : x∈S) : f x∈V := by
    rcases mem_insert.mp xs with rfl | xv
    · simpa only [fp] using hv
    · simpa only [old xv] using xv
  have clean : QFree E S q := by
    refine qfree_of_quotient_blocks f onto ?_ safe ?_
    · intro x y _ hit
      by_cases inside : x=h ∧ y=v
      · obtain ⟨rfl,rfl⟩ := inside
        exact Or.inl ((old hv).trans fp.symm)
      · exact Or.inr (by simpa [E,inside] using hit)
    · intro i
      apply qfree_of_bounded_modular_steps (d:=1) (N:=q+1) (by omega)
        (fun x => if x=v then 1 else 0)
      intro x hx y hy edge
      obtain ⟨xs,fx⟩ := mem_filter.mp hx
      obtain ⟨_,fy⟩ := mem_filter.mp hy
      have same := fx.trans fy.symm
      have off := loopfree safe qp (onto x xs)
      have inside : x=h ∧ y=v := by
        by_contra missed
        exact off (by simpa [E,missed,←same] using edge)
      obtain ⟨rfl,rfl⟩ := inside
      exact ⟨1,by decide,le_rfl,by simp [ne hv]; rfl⟩
  have base (x : ℕ) : outN E V x=outN D V (f x) := by
    ext y
    simp only [mem_outN]
    exact and_congr_right (fun yv => by simp [E,ne yv,old yv])
  have count (x : ℕ) := delete_count (D:=E) (mem_insert_self v V) x
  simp only [erase_insert fresh,base] at count
  have hpay := paid h hv
  simp [loopfree safe qp hv] at hpay
  have more : d<(outN E S h).card := by
    have c := count h
    have arc : E h v=true := by simp [E]
    simp only [arc,ite_true,old hv] at c
    change d<(outN E (insert v V) h).card
    omega
  refine ⟨E,clean,?_,more⟩
  intro x xs
  rcases mem_insert.mp xs with rfl | xv
  · have c := count x
    rw [fp] at c
    omega
  · by_cases eq : x=h
    · exact eq ▸ more.le
    have c := count x
    simp only [E,eq,false_and,ite_false,old xv,fp] at c
    exact c ▸ paid x xv

/-- Boundary regularity at the very same degree excludes this shortage.
There is no increase of the induction degree or rational rescaling. -/
theorem no_double_head_of_boundary {D : CH.Digraph} {V : Finset ℕ} {q d h : ℕ}
    (safe : QFree D V q) (qp : 0<q) (boundary : Compose.Boundary.BoundaryRegular q d)
    (size : V.card=q*d) (hv : h∈V)
    (paid : ∀ x∈V, d≤(outN D V x).card+(if D x h=true then 1 else 0)) : False := by
  let v := V.sup id+1
  have fresh : v∉V := fun m => (Nat.not_succ_le_self _) (le_sup (f:=id) m)
  obtain ⟨E,ok,floor,high⟩ := ordered_copy safe qp hv fresh paid
  exact WeightedSD.boundary_regular_no_excess qp boundary ok
    (by rw [card_insert_of_notMem fresh,size]) floor (mem_insert_of_mem hv) high

/-- Under the preceding boundary-regularity rung the exceptional branch
disappears: every three-mark complement itself supplies a funded triple. -/
theorem three_marks_of_boundary {D : CH.Digraph} {W T : Finset ℕ} {t : ℕ}
    (safe : QFree D W 3) (pos : 0<t) (order : W.card=3*(t+2)) (regular : OutEq (t+2) D W)
    (tw : T⊆W) (three : T.card=3)
    (boundary : Compose.Boundary.BoundaryRegular 3 (t+1)) :
    LowTriple D (W \ T) (t+1) := by
  have prior : BypassRepair.NoHost 3 (t+1) := RetainedShortfall.host_of_regular
    (RootRegularBridge.inRegular_of_boundaryRegular (by decide) boundary) (by omega)
  rcases single_defect_child safe pos order regular tw three prior with path |
    ⟨b,_,z,zt,a,_,size,_,short,other,_⟩
  · exact path
  let S := insert z ((W \ T).erase b)
  have sw : S⊆W := insert_subset (tw zt) ((erase_subset ..).trans sdiff_subset)
  change (outN D S a).card=t at short
  obtain ⟨h,edge⟩ := card_pos.mp (show 0<(outN D S a).card from short ▸ pos)
  apply False.elim (no_double_head_of_boundary (safe.mono_set sw) (by decide) boundary size
    (mem_outN.mp edge).1 ?_)
  intro x xs
  by_cases eq : x=a
  · subst x
    simp [short,(mem_outN.mp edge).2]
  · exact (other x xs eq).trans (Nat.le_add_right ..)


/-- A failed directed transfer on an arbitrary split yields a specific dense
candidate. Every head of u is on T and its entire row lies on T together
with one extra label. The bound records the full cost of this one label. -/
theorem stalled_heads {D : CH.Digraph} {W T : Finset ℕ} {r t : ℕ}
    (safe : QFree D W 3) (pos : 0<t) (floorW : ∀ x∈W, r≤(outN D W x).card)
    (us : (W \ T).card=3*(t+1))
    (prior : BypassRepair.NoHost 3 (t+1)) (boundary : Compose.Boundary.BoundaryRegular 3 t) :
    LowTriple D (W \ T) (t+1) ∨
    ∃ u∈W \ T, outN D W u⊆T ∧
      ∀ x∈outN D W u, r+(outN D W u).card ≤ (outN D (outN D W u) x).card+T.card+1 := by
  classical
  let U := W \ T
  have uw : U⊆W := sdiff_subset
  change U.card=3*(t+1) at us
  by_cases move : LowTriple D U (t+1)
  · exact Or.inl move
  obtain ⟨a,au,b,bu,wa,wb,_,_⟩ := (two_weak_union (safe.mono_set uw) pos us prior).resolve_left move
  let R := (U.erase a).erase b
  have rs : R.card=3*t+1 := by
    dsimp [R]; rw [card_erase_of_mem bu,card_erase_of_mem au]; omega
  have sub : R⊆W := ((erase_subset ..).trans (erase_subset ..)).trans uw
  have clean := safe.mono_set sub
  obtain ⟨floor,_,back⟩ := weak_core move au bu wa wb
  have eqs := WeightedSD.boundary_regular_out_on_set boundary clean
    (fun x hx => loopfree clean (by decide) hx) rs floor
  have both (x) (xu : x∈U) (xa : x≠a) (xb : x≠b) : D x a=true ∧ D x b=true := by
    have xr : x∈R := mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,xu⟩⟩
    exact back x xr (eqs x xr)
  have chosen : ∃ u∈U, ∃ v∈U, D u v≠true ∧ ∀ x∈U, x≠u → x≠v → D x u=true := by
    by_cases ab : D a b=true
    · exact ⟨b,mem_of_mem_erase bu,a,au,digonfree safe (by decide) (uw au)
        (uw (mem_of_mem_erase bu)) ab,fun x xu xb xa => (both x xu xa xb).2⟩
    · exact ⟨a,au,b,mem_of_mem_erase bu,ab,fun x xu xa xb => (both x xu xa xb).1⟩
  obtain ⟨u,uu,v,vu,uv,parents⟩ := chosen
  let H := outN D W u
  have ht : H⊆T := by
    intro x hx
    obtain ⟨xw,ux⟩ := mem_outN.mp hx
    by_contra xt
    have xu : x∈U := mem_sdiff.mpr ⟨xw,xt⟩
    have neq : x≠u := fun e => loopfree safe (by decide) (uw uu) (e ▸ ux)
    have nev : x≠v := fun e => uv (e ▸ ux)
    exact digonfree safe (by decide) (uw uu) xw ux (parents x xu neq nev)
  have confined (x) (xh : x∈H) : outN D W x⊆insert v T := by
    intro y hy
    obtain ⟨yw,xy⟩ := mem_outN.mp hy
    obtain ⟨xw,ux⟩ := mem_outN.mp xh
    by_contra outside
    have yt : y∉T := fun h => outside (mem_insert_of_mem h)
    have yv : y≠v := fun e => outside (e ▸ mem_insert_self ..)
    have yu : y≠u := fun e => digonfree safe (by decide) (uw uu) xw ux (e ▸ xy)
    exact safe u 3 (by decide) (by decide) (.step xw ux (.step yw xy
      (.step (uw uu) (parents y (mem_sdiff.mpr ⟨yw,yt⟩) yu yv) (.refl _))))
  refine Or.inr ⟨u,uu,ht,?_⟩
  intro x xh
  have hw : H⊆W := outN_subset
  have split := card_outN_union (D:=D) (show Disjoint H (W \ H) from disjoint_sdiff) x
  rw [union_sdiff_of_subset hw] at split
  have rest : outN D (W \ H) x⊆(insert v T) \ H := by
    intro y hy
    obtain ⟨ym,xy⟩ := mem_outN.mp hy
    obtain ⟨yw,off⟩ := mem_sdiff.mp ym
    exact mem_sdiff.mpr ⟨confined x xh (mem_outN.mpr ⟨yw,xy⟩),off⟩
  have cap := card_le_card rest
  have sum := card_sdiff_add_card_eq_card (ht.trans (subset_insert v T))
  rw [card_insert_of_notMem (mem_sdiff.mp vu).2] at sum
  have pay := floorW x (hw xh)
  change r+H.card≤(outN D H x).card+T.card+1
  omega

/-- In the numerical range below, stalled transfer produces an actual
smaller dense set, namely the whole outgoing neighbourhood of a survivor. -/
theorem stalled_or_dense {D : CH.Digraph} {W T : Finset ℕ} {r t : ℕ}
    (safe : QFree D W 3) (pos : 0<t) (floorW : ∀ x∈W, r≤(outN D W x).card)
    (us : (W \ T).card=3*(t+1))
    (prior : BypassRepair.NoHost 3 (t+1)) (boundary : Compose.Boundary.BoundaryRegular 3 t)
    (budget : 3*T.card+3≤5*r) :
    LowTriple D (W \ T) (t+1) ∨ DensePart D W 3 r := by
  rcases stalled_heads safe pos floorW us prior boundary with path | ⟨u,uu,ht,rows⟩
  · exact Or.inl path
  let H := outN D W u
  have uw := (mem_sdiff.mp uu).1
  have hs : r≤H.card := floorW u uw
  have inside : H⊆W.erase u := fun x hx => mem_erase.mpr ⟨fun eq =>
    loopfree safe (by decide) uw (eq ▸ (mem_outN.mp hx).2),outN_subset hx⟩
  have proper := card_le_card inside
  rw [card_erase_of_mem uw] at proper
  have live := card_pos.mpr (show W.Nonempty from ⟨u,uw⟩)
  have fit := card_le_card ht
  change H.card≤T.card at fit
  let k := r+H.card-(T.card+1)
  have kp : 0<k := by dsimp [k]; omega
  have kr : k<r := by dsimp [k]; omega
  have count : H.card≤3*k := by dsimp [k]; omega
  exact Or.inr ⟨H,outN_subset,card_pos.mp (by omega),by omega,k,kp,kr,count,
    fun x hx => Nat.sub_le_iff_le_add.mpr (by have l := rows x hx; change r+H.card≤(outN D H x).card+T.card+1 at l; omega)⟩


/-- Follow the losses after a funded batch. If every formerly deficient row
is repaired, the remaining blockers are old exact-quota rows which send no
edges to the batch. For every candidate head one of them also misses it. -/
theorem funded_blockers {D : CH.Digraph} {T C : Finset ℕ} {q d : ℕ}
    (qp : 0<q) (safe : QFree D (T∪C) q) (dis : Disjoint T C)
    (size : (T∪C).card=q*(d+1)) (boundary : Compose.Boundary.BoundaryRegular q (d+1))
    (arrivals : ∀ x∈C, d+1≤(outN D (T∪C) x).card) :
    (∃ x∈T, (outN D T x).card<d ∧ (outN D (T∪C) x).card<d+1) ∨
      ∀ h∈T∪C, ∃ x∈T, (outN D T x).card=d ∧ outN D C x=∅ ∧ D x h≠true := by
  classical
  by_cases fail : ∃ x∈T, (outN D T x).card<d ∧ (outN D (T∪C) x).card<d+1
  · exact Or.inl fail
  right
  intro h hh
  by_contra! every
  apply no_double_head_of_boundary safe qp boundary size hh
  intro x xs
  rcases mem_union.mp xs with xt | xc
  · by_cases paid : d+1≤(outN D (T∪C) x).card
    · exact paid.trans (Nat.le_add_right ..)
    have old : d≤(outN D T x).card := by
      by_contra! low
      exact fail ⟨x,xt,low,Nat.lt_of_not_ge paid⟩
    have split := card_outN_union (D:=D) dis x
    have eq : (outN D T x).card=d := by omega
    have zero : outN D C x=∅ := card_eq_zero.mp (by omega)
    rw [every x xt eq zero]
    simp only [ite_true]
    omega
  · exact (arrivals x xc).trans (Nat.le_add_right ..)


/-- A transfer which repairs every old shortage forces a different return
batch. Two of its labels are old blockers, and the first may be required
to miss any specified head. At most one arrival belongs to the return batch. -/
theorem funded_return {D : CH.Digraph} {T C : Finset ℕ} {d : ℕ}
    (pos : 0<d) (safe : QFree D (T∪C) 3) (dis : Disjoint T C)
    (size : (T∪C).card=3*(d+1)) (boundary : Compose.Boundary.BoundaryRegular 3 (d+1))
    (arrivals : ∀ x∈C, d+1≤(outN D (T∪C) x).card)
    (repair : ∀ x∈T, (outN D T x).card<d → d+1≤(outN D (T∪C) x).card) :
    ∀ h∈T∪C, ∃ a∈T, ∃ b∈T, a≠b ∧ D a h≠true ∧
      (outN D (T∪C) a).card=d ∧ (outN D (T∪C) b).card=d ∧
      ∃ x∈((T∪C).erase a).erase b, (outN D (T∪C) x).card≤d+1 ∧
        (outN D (((T∪C).erase a).erase b) x).card<d+1 := by
  have blockers := (funded_blockers (by decide) safe dis size boundary arrivals).resolve_left (by
    rintro ⟨x,xt,weak,low⟩
    exact (not_lt_of_ge (repair x xt weak)) low)
  intro h hh
  obtain ⟨a,atT,wa,offa,miss⟩ := blockers h hh
  obtain ⟨k,ak⟩ := card_pos.mp (show 0<(outN D T a).card from wa ▸ pos)
  obtain ⟨b,bt,wb,offb,mb⟩ := blockers k (mem_union_left C (outN_subset ak))
  have ab : a≠b := fun eq => mb (eq ▸ (mem_outN.mp ak).2)
  have count (x) (low : (outN D T x).card=d) (none : outN D C x=∅) :
      (outN D (T∪C) x).card=d := by rw [card_outN_union (D:=D) dis,low,none,card_empty,Nat.add_zero]
  have pa := count a wa offa
  have pb := count b wb offb
  have prior : BypassRepair.NoHost 3 (d+1) := RetainedShortfall.host_of_regular
    (RootRegularBridge.inRegular_of_boundaryRegular (by decide) boundary) (by omega)
  exact ⟨a,atT,b,bt,ab,miss,pa,pb,return_two_blockers safe (by decide) pos size.le prior
    (mem_union_left _ atT) (mem_union_left _ bt) ab pa pb⟩

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.ordered_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.ordered_copy

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.no_double_head_of_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.no_double_head_of_boundary

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.three_marks_of_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.three_marks_of_boundary

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.stalled_or_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.stalled_or_dense

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.funded_blockers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.funded_blockers

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.funded_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.funded_return
