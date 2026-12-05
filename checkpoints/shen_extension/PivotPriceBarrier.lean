import checkpoints.shen_extension.SharedArcPivotGate

namespace LeanCH.BR.Closure.PivotPriceBarrier
open Finset BRq2 BRq3 BR45 WeightedSD ShortestCycleWeights SharedArcPivotGate

/-- Labels outside the gaining heads whose native score strictly exceeds the
mass of the puncture, at exactly the proposed edit prices. -/
def donors (q : ℕ) (D : CH.Digraph) (U H : Finset ℕ) (w : ℕ → ℚ) :=
  U.filter (fun i => i ∉ H ∧ mass U w < WeightedSD.row q D U w i)

/-- Directed paths shorter than the cutoff meet the gaining heads, or meet a
specified set of removed rows, for the first time along a native prefix. -/
private theorem first_hit {D E : CH.Digraph} {U H B : Finset ℕ}
    (keep : ∀ i ∈ U, i ∉ H → i ∉ B → ∀ j ∈ U, D i j = true → E i j = true)
    {i j k} (iu : i ∈ U) (p : Walk D U i j k) (jh : j ∈ H) :
    (∃h ∈ H,∃l ≤ k,Walk E U i h l) ∨ (∃b ∈ B,∃l ≤ k,Walk D U i b l) := by
  induction p with
  | refl => exact Or.inl ⟨_,jh,0,le_rfl,.refl _⟩
  | @step i v j k vm iv path ih =>
    by_cases head : i ∈ H
    · exact Or.inl ⟨i,head,0,Nat.zero_le _,.refl _⟩
    by_cases debit : i ∈ B
    · exact Or.inr ⟨i,debit,0,Nat.zero_le _,.refl _⟩
    rcases ih vm jh with ⟨h,hh,l,le,old⟩|⟨b,bm,l,le,hit⟩
    · exact Or.inl ⟨h,hh,l+1,by omega,.step vm (keep i iu head debit v vm iv) old⟩
    · exact Or.inr ⟨b,bm,l+1,by omega,.step vm iv hit⟩

private theorem outside_sub {D : CH.Digraph} {a T H U i} (off : i ∉ H) :
    outN (edit D a T H) U i ⊆ outN D U i := by
  intro j jm
  obtain ⟨ju,ed⟩ := mem_outN.mp jm
  simp [edit,cutMany,off] at ed
  exact mem_outN.mpr ⟨ju,by tauto⟩

theorem keep_at_low {q D U a T H w} (qp : 0 < q) (pos : ∀ j ∈ U, 0 < w j)
    (weak : ∀ i ∈ U, mass U w ≤ WeightedSD.row q (edit D a T H) U w i)
    {i} (iu : i ∈ U) (off : i ∉ H) (low : i ∉ donors q D U H w) :
    ∀ j ∈ U,D i j=true → edit D a T H i j=true := by
  have sub := outside_sub (D:=D) (a:=a) (T:=T) (U:=U) off
  have before : WeightedSD.row q D U w i ≤ mass U w :=
    le_of_not_gt (fun hi => low (mem_filter.mpr ⟨iu,off,hi⟩))
  have order := before.trans (weak i iu)
  simp only [WeightedSD.row,outW_eq_mass,add_le_add_iff_left] at order
  have priced := (mul_le_mul_iff_right₀ (show (0:ℚ)<q by exact_mod_cast qp)).mp order
  have same := positive_mass_eq_subset sub (fun j jm=>pos j (outN_subset jm))
    (le_antisymm (mass_mono sub (fun j jm=>(pos j (outN_subset jm)).le)) priced)
  intro j ju ij
  exact (mem_outN.mp (same ▸ (mem_outN.mpr ⟨ju,ij⟩))).2

/-- At a saturated puncture every installed parent has a strict donor outside
the gaining heads within q-1 native steps, at the proposed prices. -/
theorem reachable_donor {q n} (X : Model q n) (three : 3 ≤ q) (a : X.V) {T H : Finset ℕ} {w}
    (ts : T ⊆ inN X.D (X.V.erase a.val) a) (hs : H ⊆ outN X.D (X.V.erase a.val) a)
    (absent : ∀ t ∈ T, ∀ h ∈ H, X.D t h = false) (live : H.Nonempty)
    (sat : BRsub.Sat q X.D (X.V.erase a.val)) (pos : ∀ i ∈ X.V.erase a.val, 0 < w i)
    (weak : ∀ i ∈ X.V.erase a.val, mass (X.V.erase a.val) w ≤ WeightedSD.row q
      (edit X.D a T H) (X.V.erase a.val) w i) {t} (tm : t ∈ T) :
    ∃b ∈ donors q X.D (X.V.erase a.val) H w, b ∈ ball X.D (X.V.erase a.val) t (q-1) := by
  let U := X.V.erase a.val
  have tu : t ∈ U := (mem_inN.mp (ts tm)).1
  obtain ⟨h,hm⟩ := live
  have hu := outN_subset (hs hm)
  have notBack : X.D h t ≠ true := fun ht => X.free a 3 (by decide) three
    (.step (mem_of_mem_erase hu) (mem_outN.mp (hs hm)).2
      (.step (mem_of_mem_erase tu) ht (.step a.property (mem_inN.mp (ts tm)).2 (.refl _))))
  obtain ⟨_,k,le,path⟩ := mem_ball.mp (sat t tu h hu notBack)
  have safe := rectangle_safe (by omega : 2 ≤ q) X.free a.property (ts.trans (filter_subset _ _))
    (hs.trans outN_subset) (fun i im=>(mem_inN.mp (ts im)).2) (fun i im=>(mem_outN.mp (hs im)).2) absent
  rcases first_hit (B:=donors q X.D U H w) (fun i iu off low => keep_at_low (by omega) pos weak iu off low)
    tu path hm with ⟨j,jm,l,ll,old⟩|⟨j,jm,l,ll,hit⟩
  · have inserted : edit X.D a T H j t=true := by simp [edit,jm,tm]
    exact (safe t (l+1) (by omega) (by omega) (old.snoc tu inserted)).elim
  · exact ⟨j,jm,mem_ball.mpr ⟨(mem_filter.mp jm).1,l,ll.trans le,hit⟩⟩

#print axioms keep_at_low
#print axioms reachable_donor
/-- After excluding the strict donors outside H, no short native path from
a remaining t can enter H. This assertion concerns every such path. -/
theorem donor_cut {q n} (X : Model q n) (two : 2 ≤ q) (a : X.V) {T H : Finset ℕ} {w}
    (ts : T ⊆ inN X.D (X.V.erase a.val) a) (hs : H ⊆ outN X.D (X.V.erase a.val) a)
    (absent : ∀ t ∈ T, ∀ h ∈ H, X.D t h = false) (pos : ∀ i ∈ X.V.erase a.val, 0 < w i)
    (weak : ∀ i ∈ X.V.erase a.val, mass (X.V.erase a.val) w ≤ WeightedSD.row q
      (edit X.D a T H) (X.V.erase a.val) w i) {t h k} (tm : t ∈ T) (hm : h ∈ H)
    (off : t ∉ donors q X.D (X.V.erase a.val) H w) (short : k < q) :
    ¬Walk X.D (X.V.erase a.val \ donors q X.D (X.V.erase a.val) H w) t h k := by
  let U := X.V.erase a.val
  let W := U \ donors q X.D U H w
  have tu := (mem_inN.mp (ts tm)).1
  have tw : t ∈ W := mem_sdiff.mpr ⟨tu,off⟩
  have safe := rectangle_safe two X.free a.property (ts.trans (filter_subset _ _))
    (hs.trans outN_subset) (fun i im=>(mem_inN.mp (ts im)).2) (fun i im=>(mem_outN.mp (hs im)).2) absent
  intro path
  rcases first_hit (U:=W) (B:=∅) (fun i iu notHead _ j ju ij =>
    keep_at_low (by omega) pos weak (mem_sdiff.mp iu).1 notHead (mem_sdiff.mp iu).2 j (mem_sdiff.mp ju).1 ij)
    tw path hm with ⟨j,jm,l,le,old⟩|⟨b,bm,_⟩
  · have inserted : edit X.D a T H j t=true := by simp [edit,jm,tm]
    exact safe t (l+1) (by omega) (by omega) ((old.mono sdiff_subset).snoc tu inserted)
  · exact notMem_empty b bm

/-- One common price vector must have a native shortfall in H as well as
a native surplus accessible from every installed parent. The edited rows
need only be weakly feasible. -/
theorem signed_prices {q n} (X : Model q n) (three : 3 ≤ q) (small : SmallerSmallRow q X.V.card)
    (a : X.V) {T H : Finset ℕ} {w} (ts : T ⊆ inN X.D (X.V.erase a.val) a)
    (hs : H ⊆ outN X.D (X.V.erase a.val) a) (absent : ∀ t ∈ T, ∀ h ∈ H, X.D t h = false)
    (tl : T.Nonempty) (hl : H.Nonempty) (sat : BRsub.Sat q X.D (X.V.erase a.val))
    (pos : ∀ i ∈ X.V.erase a.val, 0 < w i) (weak : ∀ i ∈ X.V.erase a.val,
      mass (X.V.erase a.val) w ≤ WeightedSD.row q (edit X.D a T H) (X.V.erase a.val) w i) :
    let U := X.V.erase a.val
    (∃h ∈ H,WeightedSD.row q X.D U w h < mass U w) ∧
      ∀t ∈ T,∃b ∈ donors q X.D U H w,b ∈ ball X.D U t (q-1) := by
  intro U
  have reach := fun t tm => reachable_donor X three a ts hs absent hl sat pos weak (t:=t) tm
  refine ⟨?_,reach⟩
  by_contra! none
  have native (i) (iu : i ∈ U) : mass U w ≤ WeightedSD.row q X.D U w i := by
    by_cases head : i ∈ H
    · exact none i head
    apply (weak i iu).trans
    simp only [WeightedSD.row,outW_eq_mass]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (mass_mono (outside_sub head) (fun j jm => (pos j (outN_subset jm)).le)) (Nat.cast_nonneg q)) _
  obtain ⟨t,tm⟩ := tl
  obtain ⟨b,bm,_⟩ := reach t tm
  have equal := positive_feasible_rows_tight_of_smallRow (by omega : 2 ≤ q)
    (small _ _ (card_erase_lt_of_mem a.property) (X.free.mono_set (erase_subset _ _))) w pos native b (mem_filter.mp bm).1
  exact (mem_filter.mp bm).2.2.ne equal.symm

/-- In particular no nonempty rectangle can even weakly fund all rows at
the exact positive native prices supplied by a stopped, saturated puncture. -/
theorem flat_impossible {q n} (X : Model q n) (three : 3 ≤ q) (a : X.V) {T H : Finset ℕ} {w}
    (ts : T ⊆ inN X.D (X.V.erase a.val) a) (hs : H ⊆ outN X.D (X.V.erase a.val) a)
    (absent : ∀ t ∈ T, ∀ h ∈ H, X.D t h = false) (tl : T.Nonempty) (hl : H.Nonempty)
    (sat : BRsub.Sat q X.D (X.V.erase a.val)) (pos : ∀ i ∈ X.V.erase a.val, 0 < w i)
    (flat : ∀ i ∈ X.V.erase a.val, WeightedSD.row q X.D (X.V.erase a.val) w i = mass (X.V.erase a.val) w) :
    ∃i ∈ X.V.erase a.val, WeightedSD.row q (edit X.D a T H) (X.V.erase a.val) w i < mass (X.V.erase a.val) w := by
  by_contra! weak
  obtain ⟨t,tm⟩ := tl
  obtain ⟨b,bm,_⟩ := reachable_donor X three a ts hs absent hl sat pos weak tm
  exact (mem_filter.mp bm).2.2.ne (flat b (mem_filter.mp bm).1).symm

#print axioms donor_cut
#print axioms signed_prices
#print axioms flat_impossible

open FirstPacketBarrier MarkedCyclePeeling SharedArcBarrier SharedArcComponentExchange in
/-- On a stopped fresh arc, the same puncture and the same prices produced by
the pivot alternative reject every nonempty rectangular edit. -/
theorem stopped {q n} (X : Model q n) (three : 3 ≤ q) (small : SmallerSmallRow q X.V.card)
    {F B} (boundary : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (fresh : Fresh X F (a, b))
    (stuck : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V) :
    let U := X.V.erase a.val
    ∃ w : ℕ→ℚ, (∀i ∈ U,0<w i) ∧ mass U w=1 ∧ (∀i ∈ U,WeightedSD.row q X.D U w i=1) ∧
      ∀ T ⊆ inN X.D U a, ∀ H ⊆ outN X.D U a, T.Nonempty → H.Nonempty →
        (∀t ∈ T,∀h ∈ H,X.D t h=false) → ∃ i ∈ U, WeightedSD.row q (edit X.D a T H) U w i<1 := by
  obtain ⟨_,sat,_,w,pos,total,flat⟩ :=
    (SharedArcPivot.alternatives X (by omega) small boundary least multi fresh).resolve_left stuck
  refine ⟨w,pos,total,flat,fun T ts H hs tl hl off => ?_⟩
  have reject := flat_impossible X three a ts hs off tl hl sat pos (fun i im => (flat i im).trans total.symm)
  simpa only [total] using reject

#print axioms stopped

end LeanCH.BR.Closure.PivotPriceBarrier
