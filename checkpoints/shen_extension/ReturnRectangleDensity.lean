import checkpoints.shen_extension.ReturnParentWidth

namespace LeanCH.BR.ReturnRectangles
open Finset BRq2 BRq3 BR45 BRsGen FragmentScoreEquality

private theorem count_arcs (D : CH.Digraph) (A B : Finset ℕ) :
    (∑ a ∈ A, (outN D B a).card) = ∑ b ∈ B, (inN D A b).card := by
  simp only [outN,inN,card_filter]
  rw [sum_comm]

private theorem heads_or_neutral {D U x h} (free : QFree D U 3) (xm : x ∈ U)
    (hh : h ∈ outN D U x) : outN D U h ⊆ outN D (outN D U x) h ∪ outN D (turnInterior D U x) h := by
  intro j hj
  by_cases head : j ∈ outN D U x
  · exact mem_union_left _ (mem_outN.mpr ⟨head,(mem_outN.mp hj).2⟩)
  obtain ⟨hu,xh⟩ := mem_outN.mp hh
  have ne : j ≠ x := fun eq => digonfree free (by decide) xm hu xh (eq ▸ (mem_outN.mp hj).2)
  have np : j ∉ inN D U x := fun pm => free x 3 (by decide) le_rfl
    (.step hu xh (.step (outN_subset hj) (mem_outN.mp hj).2 (.step xm (mem_inN.mp pm).2 (.refl _))))
  have jz : j ∈ turnInterior D U x := mem_sdiff.mpr ⟨outN_subset hj,by
    simpa only [mem_insert,mem_union,not_or] using And.intro ne (And.intro np head)⟩
  exact mem_union_right _ (mem_outN.mpr ⟨jz,(mem_outN.mp hj).2⟩)

/-- Balance on the entire set of heads forces outgoing arcs to the neutral
vertices to pay for the arcs from x and the arcs from parents of x. -/
private theorem flux {D U x} (free : QFree D U 3) (xm : x ∈ U)
    (balance : ∀ i ∈ U, (inN D U i).card = (outN D U i).card) :
    (outN D U x).card + (∑ h ∈ outN D U x, (inN D (inN D U x) h).card) ≤
      ∑ z ∈ turnInterior D U x, (inN D (outN D U x) z).card := by
  let P := inN D U x
  let H := outN D U x
  let Z := turnInterior D U x
  have dis : Disjoint P H := disjoint_left.mpr (fun p pm hm =>
    digonfree free (by decide) xm (outN_subset hm) (mem_outN.mp hm).2 (mem_inN.mp pm).2)
  have xp : x ∉ P := fun hit => loopfree free (by decide) xm (mem_inN.mp hit).2
  have xh : x ∉ H := fun hit => loopfree free (by decide) xm (mem_outN.mp hit).2
  have row (h) (hh : h ∈ H) :
      1+(inN D P h).card+(inN D H h).card ≤ (outN D H h).card+(outN D Z h).card := by
    have ih := mem_outN.mp hh
    have part : insert x (inN D P h ∪ inN D H h) ⊆ inN D U h := by
      intro i im
      rcases mem_insert.mp im with rfl|rest
      · exact mem_inN.mpr ⟨xm,ih.2⟩
      rcases mem_union.mp rest with ip|inH
      · exact mem_inN.mpr ⟨(mem_inN.mp (mem_inN.mp ip).1).1,(mem_inN.mp ip).2⟩
      · exact mem_inN.mpr ⟨outN_subset (mem_inN.mp inH).1,(mem_inN.mp inH).2⟩
    have off : x ∉ inN D P h ∪ inN D H h := by
      intro j
      exact (mem_union.mp j).elim (fun i => xp (mem_inN.mp i).1) (fun i => xh (mem_inN.mp i).1)
    have ilow := card_le_card part
    have separate : Disjoint (inN D P h) (inN D H h) := dis.mono (filter_subset _ _) (filter_subset _ _)
    rw [card_insert_of_notMem off, card_union_of_disjoint separate,
      balance h ih.1] at ilow
    have upper := (card_le_card (heads_or_neutral free xm hh)).trans (card_union_le ..)
    change (outN D U h).card ≤ (outN D H h).card+(outN D Z h).card at upper
    omega
  have allRows := sum_le_sum row
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at allRows
  rw [count_arcs D H H,count_arcs D H Z] at allRows
  change H.card + (∑ h ∈ H, (inN D P h).card) ≤ ∑ z ∈ Z, (inN D H z).card
  omega

def holes (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) :=
  ((inN D U x) ×ˢ (outN D U x)).filter (fun ph => D ph.1 ph.2 ≠ true)

def rectangle (D : CH.Digraph) (U : Finset ℕ) (x z : ℕ) :=
  outN D (inN D U x) z ×ˢ inN D (outN D U x) z

theorem covered {D U x} (turns : TurnTable D U x) :
    holes D U x = (turnInterior D U x).biUnion (rectangle D U x) := by
  ext ph
  constructor
  · intro hit
    obtain ⟨banks,miss⟩ := mem_filter.mp hit
    obtain ⟨pm,hm⟩ := mem_product.mp banks
    obtain ⟨j,jm,hj,jp⟩ := (turns.entry _ pm _ hm).mp miss
    exact mem_biUnion.mpr ⟨j,jm,mem_product.mpr ⟨mem_outN.mpr ⟨pm,jp⟩,mem_inN.mpr ⟨hm,hj⟩⟩⟩
  · intro hit
    obtain ⟨j,jm,rect⟩ := mem_biUnion.mp hit
    obtain ⟨pj,hj⟩ := mem_product.mp rect
    obtain ⟨pm,jp⟩ := mem_outN.mp pj
    obtain ⟨hm,hj⟩ := mem_inN.mp hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨pm,hm⟩,(turns.entry _ pm _ hm).mpr ⟨j,jm,hj,jp⟩⟩

private theorem complement (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) :
    (holes D U x).card + (∑ h ∈ outN D U x, (inN D (inN D U x) h).card) =
      (inN D U x).card*(outN D U x).card := by
  classical
  let P := inN D U x
  let H := outN D U x
  have split := card_filter_add_card_filter_not (s := P ×ˢ H) (p := fun ph => D ph.1 ph.2 = true)
  have arc : ((P ×ˢ H).filter (fun ph => D ph.1 ph.2 = true)).card =
      ∑ h ∈ H, (inN D P h).card := by
    simp only [card_filter,sum_product,inN]
    rw [sum_comm]
  rw [arc,card_product] at split
  change (((P ×ˢ H).filter (fun ph => D ph.1 ph.2 ≠ true)).card + (∑ h ∈ H, (inN D P h).card)) = P.card*H.card
  exact (Nat.add_comm _ _).trans split

private theorem rectangle_cost {s a d : ℕ} (al : a ≤ s) (dl : d ≤ s) :
    s*a+s*d ≤ d*a+s*s := by
  have suba : s-a+a=s := by omega
  have subd : s-d+d=s := by omega
  nlinarith [congrArg (fun n => n*(s-d)) suba, congrArg (fun n => a*n) subd,
    congrArg (fun n => s*n) subd]

/-- The first bound counts distinct missing cells. The second counts actual
returns and keeps their shared intermediate labels. -/
structure Density (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) : Prop where
  distinct_cells : let s := (outN D U x).card
                   s^3 ≤ (3*s+2)*(holes D U x).card
  labelled_returns : let s := (outN D U x).card
                     s^3 ≤ (2*s+1)*(∑ z ∈ turnInterior D U x, (rectangle D U x z).card)

theorem density {D U x} (free : QFree D U 3) (xm : x ∈ U)
    (balance : ∀ i ∈ U, (inN D U i).card = (outN D U i).card) (turns : TurnTable D U x)
    (room : (turnInterior D U x).card ≤ (outN D U x).card + 2) : Density D U x := by
  let s := (outN D U x).card
  let Z := turnInterior D U x
  let b := (holes D U x).card
  let e := ∑ h ∈ outN D U x, (inN D (inN D U x) h).card
  let a (z) := (inN D (outN D U x) z).card
  let d (z) := (outN D (inN D U x) z).card
  let T := ∑ z ∈ Z, (rectangle D U x z).card
  have f : s+e ≤ ∑ z ∈ Z, a z := flux free xm balance
  have g := flux free.reverse xm (D := fun i j => D j i) (fun i hi => (balance i hi).symm)
  have flipZ : turnInterior (fun i j => D j i) U x = Z := by
    change U \ insert x (outN D U x ∪ inN D U x) = U \ insert x (inN D U x ∪ outN D U x)
    rw [union_comm]
  rw [flipZ] at g
  change (inN D U x).card+(∑ p ∈ inN D U x, (outN D (outN D U x) p).card) ≤ ∑ z ∈ Z, d z at g
  rw [balance x xm,count_arcs] at g
  change s+e ≤ _ at g
  have total := complement D U x
  rw [balance x xm] at total
  change b+e=s*s at total
  have localCost (z : ℕ) :
      s*a z+s*d z ≤ (rectangle D U x z).card + s*s := by
    have al := card_le_card (filter_subset _ _ : inN D (outN D U x) z ⊆ outN D U x)
    have dl := card_le_card (outN_subset : outN D (inN D U x) z ⊆ inN D U x)
    rw [balance x xm] at dl
    change a z ≤ s at al
    change d z ≤ s at dl
    change _ ≤ (outN D (inN D U x) z ×ˢ inN D (outN D U x) z).card + s*s
    rw [card_product]
    exact rectangle_cost al dl
  have sumCost := sum_le_sum (s := Z) (fun z _ => localCost z)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at sumCost
  change s*(∑ z ∈ Z, a z)+s*(∑ z ∈ Z, d z) ≤ T+s*(Z.card*s) at sumCost
  rw [show s*(Z.card*s)=Z.card*(s*s) by ring] at sumCost
  change Z.card ≤ s+2 at room
  have bound := Nat.add_le_add (Nat.mul_le_mul_left s f) (Nat.mul_le_mul_left s g)
  have pressure := (bound.trans sumCost).trans (Nat.add_le_add_left (Nat.mul_le_mul_right (s*s) room) T)
  have cov := covered turns
  have small : b ≤ T := by
    change (holes D U x).card ≤ _
    rw [cov]
    exact card_biUnion_le
  have big : T ≤ Z.card*b := by
    calc
      _ ≤ ∑ _z ∈ Z, b := sum_le_sum fun z zm => card_le_card (fun ph hp =>
        cov ▸ mem_biUnion.mpr ⟨z,zm,hp⟩)
      _ = _ := by simp
  have big' := big.trans (Nat.mul_le_mul_right b room)
  constructor
  · change s^3 ≤ (3*s+2)*b
    nlinarith [congrArg (fun n => 2*s*n) total]
  · change s^3 ≤ (2*s+1)*T
    nlinarith [congrArg (fun n => 2*s*n) total,Nat.mul_le_mul_left (2*s) small]

/-- The full outdegree floor forces many arcs out of the head bank:
its internal arcs occupy at most one direction of each unordered pair. -/
private theorem floor_flux {D U t x} (c : OneShortCarrier D U 3 t x)
    (short : (outN D U x).card + 1 = t) :
    let s := (outN D U x).card
    s*s+3*s ≤ 2*(∑ z ∈ turnInterior D U x, (inN D (outN D U x) z).card) := by
  let H := outN D U x
  let Z := turnInterior D U x
  let s := H.card
  let I := ∑ h ∈ H, (outN D H h).card
  let a := ∑ z ∈ Z, (inN D H z).card
  have quota (h) (hh : h ∈ H) : t ≤ (outN D H h).card+(outN D Z h).card :=
    (c.other h (outN_subset hh) (fun eq => loopfree c.free (by decide) c.marked (eq ▸ (mem_outN.mp hh).2))).trans
      ((card_le_card (heads_or_neutral c.free c.marked hh)).trans (card_union_le ..))
  have size := sum_le_sum quota
  simp only [sum_const,smul_eq_mul,sum_add_distrib] at size
  rw [count_arcs D H Z] at size
  change s*t ≤ I+a at size
  have pair (h) (hh : h ∈ H) : (inN D H h).card+(outN D H h).card+1 ≤ s := by
    have hu := outN_subset hh
    have dis : Disjoint (inN D H h) (outN D H h) := disjoint_left.mpr (fun j jm jh =>
      digonfree c.free (by decide) hu (outN_subset (outN_subset jh)) (mem_outN.mp jh).2 (mem_inN.mp jm).2)
    have sub : inN D H h ∪ outN D H h ⊆ H.erase h := by
      intro j jm
      rcases mem_union.mp jm with hit|hit
      · exact mem_erase.mpr ⟨fun eq => loopfree c.free (by decide) hu (eq ▸ (mem_inN.mp hit).2),(mem_inN.mp hit).1⟩
      · exact mem_erase.mpr ⟨fun eq => loopfree c.free (by decide) hu (eq ▸ (mem_outN.mp hit).2),outN_subset hit⟩
    have k := card_le_card sub
    rw [card_union_of_disjoint dis] at k
    have := card_erase_add_one hh
    dsimp [s]
    omega
  have cap := sum_le_sum pair
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at cap
  rw [←count_arcs D H H] at cap
  change I+I+s ≤ s*s at cap
  change s+1=t at short
  change s*s+3*s ≤ 2*a
  nlinarith [congrArg (fun n => s*n) short]

/-- Counting both directions of the quota gives at least one labelled
two-step return per cell of the entire square table, in total. -/
theorem square_returns {D U t x} (c : OneShortCarrier D U 3 t x)
    (bal : ∀ i ∈ U, (inN D U i).card = (outN D U i).card)
    (short : (outN D U x).card + 1 = t) (room : (turnInterior D U x).card ≤ (outN D U x).card + 2) :
    (outN D U x).card^2 ≤ ∑ z ∈ turnInterior D U x, (rectangle D U x z).card := by
  let E : CH.Digraph := fun i j => D j i
  let Z := turnInterior D U x
  let s := (outN D U x).card
  let a (z) := (inN D (outN D U x) z).card
  let d (z) := (outN D (inN D U x) z).card
  have rev : OneShortCarrier E U 3 t x := ⟨c.free.reverse,c.marked,fun i hi ne =>
    (c.other i hi ne).trans_eq (bal i hi).symm,c.remaining⟩
  have back : (outN E U x).card = s := bal x c.marked
  have flipZ : turnInterior E U x = Z := by
    change U \ insert x (outN D U x ∪ inN D U x) = U \ insert x (inN D U x ∪ outN D U x)
    rw [union_comm]
  have f := floor_flux c short
  have g := floor_flux rev (back ▸ short)
  change s*s+3*s ≤ 2*∑ z ∈ Z, a z at f
  dsimp only at g
  rw [flipZ,back] at g
  change s*s+3*s ≤ 2*∑ z ∈ Z, d z at g
  have flows : s*s+3*s ≤ (∑ z ∈ Z, a z)+(∑ z ∈ Z, d z) := by omega
  have cost (z : ℕ) : s*a z+s*d z ≤ (rectangle D U x z).card+s*s := by
    rw [rectangle,card_product]
    apply rectangle_cost
    · exact card_le_card (filter_subset _ _)
    · exact (card_le_card (outN_subset : outN D (inN D U x) z ⊆ inN D U x)).trans_eq (bal x c.marked)
  have allCosts := sum_le_sum (s := Z) (fun z _ => cost z)
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at allCosts
  change Z.card ≤ s+2 at room
  have upper := Nat.mul_le_mul_left s (Nat.mul_le_mul_right s room)
  have times := Nat.mul_le_mul_left s flows
  change s^2 ≤ ∑ z ∈ Z, (rectangle D U x z).card
  nlinarith

/-- This names a single missing cell and two distinct return intermediates. -/
def Repeats (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) : Prop :=
  ∃ ph ∈ holes D U x, ∃ u ∈ turnInterior D U x, ∃ v ∈ turnInterior D U x,
    u ≠ v ∧ ph ∈ rectangle D U x u ∧ ph ∈ rectangle D U x v

theorem repeated_return {D U x} (bound : Density D U x) (turns : TurnTable D U x)
    (small : (2 * (outN D U x).card + 1) * (holes D U x).card < (outN D U x).card ^ 3) :
    Repeats D U x := by
  classical
  by_contra unique
  have dis : (turnInterior D U x : Set ℕ).PairwiseDisjoint (rectangle D U x) := by
    intro u um v vm ne
    apply disjoint_left.mpr
    intro ph pu pv
    exact unique ⟨ph,(covered turns) ▸ mem_biUnion.mpr ⟨u,um,pu⟩,u,um,v,vm,ne,pu,pv⟩
  rw [covered turns,card_biUnion dis] at small
  exact (Nat.not_lt_of_ge bound.labelled_returns) small

/-- Once the exact rectangles through a selected bank of known intermediates
have been paid for, any remaining shortage forces a new large rectangle. -/
theorem outside_rectangle {D U x} (bound : Density D U x) {K : Finset ℕ}
    (sub : K ⊆ turnInterior D U x) {b : ℕ}
    (short : (2 * (outN D U x).card + 1)*
      ((∑ z ∈ K, (rectangle D U x z).card) + ((turnInterior D U x).card - K.card) * b)
        < (outN D U x).card ^ 3) :
    ∃ z ∈ turnInterior D U x \ K, b < (rectangle D U x z).card := by
  by_contra! low
  have pay := sum_le_sum low
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at pay
  have allR := sum_sdiff sub (f := fun z => (rectangle D U x z).card)
  have cap := Nat.add_le_add_left pay (∑ z ∈ K, (rectangle D U x z).card)
  rw [add_comm] at allR
  rw [allR] at cap
  exact (Nat.not_lt_of_ge (bound.labelled_returns.trans (Nat.mul_le_mul_left _ cap))) short

/-- One present cell forces a repeated return in some missing cell. -/
theorem repeat_of_arc {D U x} (turns : TurnTable D U x)
    (balance : (inN D U x).card = (outN D U x).card)
    (sq : (outN D U x).card ^ 2 ≤ ∑ z ∈ turnInterior D U x, (rectangle D U x z).card)
    {p h} (pm : p ∈ inN D U x) (hm : h ∈ outN D U x) (arc : D p h = true) :
    Repeats D U x := by
  classical
  have holes_lt : (holes D U x).card < ((inN D U x) ×ˢ (outN D U x)).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _,fun eq => by
        have hit : (p,h) ∈ holes D U x := eq ▸ mem_product.mpr ⟨pm,hm⟩
        exact (mem_filter.mp hit).2 arc⟩)
  rw [card_product,balance,←pow_two] at holes_lt
  by_contra unique
  have dis : (turnInterior D U x : Set ℕ).PairwiseDisjoint (rectangle D U x) :=
    fun u um v vm ne => disjoint_left.mpr (fun ph pu pv =>
      unique ⟨ph,(covered turns) ▸ mem_biUnion.mpr ⟨u,um,pu⟩,u,um,v,vm,ne,pu,pv⟩)
  rw [covered turns,card_biUnion dis] at holes_lt
  exact (Nat.not_lt_of_ge sq) holes_lt

@[aesop safe forward (immediate := [cell, flat, carrier, turns]) (rule_sets := [CHGraphFamilies])]
theorem on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : BypassBankReplay.Cell}
    (cell : BypassBankReplay.Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r - 1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r - 1) m.x)
    (turns : TurnTable X.D (X.V \ m.bank) m.x) :
    Density X.D (X.V \ m.bank) m.x := by
  have cut := flat.cutoff_eq
  subst q
  apply density carrier.free cell.xu flat.balanced turns
  let U := X.V \ m.bank
  have eq : turnInterior X.D U m.x = BoundaryTightParentReach.neutral X.D U m.x := by
    ext i
    simp [turnInterior,BoundaryTightParentReach.neutral]
    tauto
  have part := BoundaryTightParentReach.partition_card carrier.free (by decide) cell.xu
  change (inN X.D U m.x).card+(outN X.D U m.x).card+
    (BoundaryTightParentReach.neutral X.D U m.x).card+1=U.card at part
  rw [flat.balanced _ cell.xu,←eq] at part
  change (outN X.D U m.x).card+(outN X.D U m.x).card+(turnInterior X.D U m.x).card+1=U.card at part
  have room := room_of_bank cell rfl
  have defect := cell.deficit
  change U.card ≤ 3*(r-1) at room
  change (outN X.D U m.x).card+1=r-1 at defect
  change (turnInterior X.D U m.x).card ≤ (outN X.D U m.x).card+2
  omega

structure Recurrence (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) : Prop where
  square : (outN D U x).card^2 ≤ ∑ z ∈ turnInterior D U x, (rectangle D U x z).card
  repeated : Repeats D U x

@[aesop safe forward (immediate := [cell, flat, carrier, cross, turns]) (rule_sets := [CHGraphFamilies])]
theorem recurrence_on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : BypassBankReplay.Cell}
    (cell : BypassBankReplay.Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r - 1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r - 1) m.x)
    (cross : CrossedTightParents X.D (X.V \ m.bank) (r - 1) m.x)
    (turns : TurnTable X.D (X.V \ m.bank) m.x) :
    Recurrence X.D (X.V \ m.bank) m.x := by
  have cut := flat.cutoff_eq
  subst q
  have eq : turnInterior X.D (X.V \ m.bank) m.x = BoundaryTightParentReach.neutral X.D (X.V \ m.bank) m.x := by
    ext i; simp [turnInterior,BoundaryTightParentReach.neutral]; tauto
  have part := BoundaryTightParentReach.partition_card carrier.free (by decide) cell.xu
  rw [flat.balanced _ cell.xu,←eq] at part
  have room := room_of_bank cell rfl
  have defect := cell.deficit
  have sq := square_returns carrier flat.balanced defect (by omega)
  obtain ⟨p,pm,_,_,h,hm,_,_,arc,_⟩ := cross
  exact ⟨sq,repeat_of_arc turns (flat.balanced _ cell.xu) sq (mem_filter.mp pm).1 (mem_filter.mp hm).1 arc⟩

attribute [aesop safe forward (immediate := [self]) (rule_sets := [CHGraphFamilies])] Recurrence.repeated

/-- If the chosen crossing is isolated, the repeated cell is elsewhere on
this very table. Its new intermediates need not be outside the seven marks. -/
theorem repeat_elsewhere {D U t x L} (result : Recurrence D U x) (turns : TurnTable D U x)
    (r : CrossedReturnRepair.Routed D U t x L) (isolated : ¬ CrossedReturnRepair.extraReturn D U x L) :
    ∃ ph ∈ holes D U x, ph ≠ (L.b,L.h) ∧ ph ≠ (L.a,L.k) ∧
      ∃ u ∈ turnInterior D U x, ∃ v ∈ turnInterior D U x, u ≠ v ∧
        ph ∈ rectangle D U x u ∧ ph ∈ rectangle D U x v := by
  have inPair {j} (jn : j ∈ turnInterior D U x)
      (arcs : (D L.h j=true ∧ D j L.b=true) ∨ (D L.k j=true ∧ D j L.a=true)) :
      j=L.u ∨ j=L.v := by
    by_contra! outside
    have jm := mem_sdiff.mp jn
    exact isolated ⟨j,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun eq => jm.2 (mem_insert.mpr (Or.inl eq)),jm.1⟩,by simp [outside.1,outside.2]⟩,jn⟩,arcs⟩
  have first {j} (jn : j ∈ turnInterior D U x) (hit : (L.b,L.h) ∈ rectangle D U x j) : j=L.u := by
    obtain ⟨bj,hj⟩ := mem_product.mp hit
    have jb := (mem_outN.mp bj).2
    refine (inPair jn (Or.inl ⟨(mem_inN.mp hj).2,jb⟩)).resolve_right ?_
    rintro rfl
    exact ((turns.entry _ r.parents.2 _ r.heads.2).mpr ⟨_,jn,r.paths.2.1,jb⟩) r.table.2.2.1
  have second {j} (jn : j ∈ turnInterior D U x) (hit : (L.a,L.k) ∈ rectangle D U x j) : j=L.v := by
    obtain ⟨aj,kj⟩ := mem_product.mp hit
    have ja := (mem_outN.mp aj).2
    refine (inPair jn (Or.inr ⟨(mem_inN.mp kj).2,ja⟩)).resolve_left ?_
    rintro rfl
    exact ((turns.entry _ r.parents.1 _ r.heads.1).mpr ⟨_,jn,r.paths.1.1,ja⟩) r.table.1
  obtain ⟨ph,hp,u,um,v,vm,ne,pu,pv⟩ := result.repeated
  refine ⟨ph,hp,?_,?_,u,um,v,vm,ne,pu,pv⟩
  · rintro rfl
    exact ne ((first um pu).trans (first vm pv).symm)
  · rintro rfl
    exact ne ((second um pu).trans (second vm pv).symm)

theorem large_rectangle {D U x} (result : Recurrence D U x)
    (room : (turnInterior D U x).card ≤ (outN D U x).card + 2) (two : 2 ≤ (outN D U x).card) :
    ∃ z ∈ turnInterior D U x, (outN D U x).card-1 ≤ (rectangle D U x z).card := by
  let s := (outN D U x).card
  by_contra! small
  have each (z) (zm : z ∈ turnInterior D U x) : (rectangle D U x z).card ≤ s-2 := by
    have := small z zm
    dsimp [s]
    omega
  have size := sum_le_sum each
  simp only [sum_const,smul_eq_mul] at size
  have bill := result.square.trans (size.trans (Nat.mul_le_mul_right (s-2) room))
  change s^2 ≤ (s+2)*(s-2) at bill
  have back : s-2+2=s := by dsimp [s]; omega
  nlinarith [congrArg (fun n => s*n) back]

def Sparse (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) : Prop :=
  let s := (outN D U x).card
  (3*s+2)*(holes D U x).card < s^3 ∨
    (2*s+1)*(∑ z ∈ turnInterior D U x, (rectangle D U x z).card) < s^3

@[aesop safe forward (immediate := [bound]) (rule_sets := [CHGraphFamilies])]
theorem excludes_sparse {D U x} (bound : Density D U x) : ¬ Sparse D U x := by
  rintro (cells|paths)
  · exact (Nat.not_lt_of_ge bound.distinct_cells) cells
  · exact (Nat.not_lt_of_ge bound.labelled_returns) paths

/-- Neutral intermediates on the specified entry of the parent-by-head table. -/
def intermediates (D : CH.Digraph) (U : Finset ℕ) (x p h : ℕ) :=
  outN D (turnInterior D U x) h ∩ inN D (turnInterior D U x) p

/-- A bound on the *specified* entry from degrees internal to the two banks. -/
theorem cell_floor {D U t x p h} (c : OneShortCarrier D U 3 t x)
    (bal : ∀ i ∈ U, (inN D U i).card = (outN D U i).card)
    (pm : p ∈ inN D U x) (hm : h ∈ outN D U x) :
    2*t ≤ (outN D (outN D U x) h).card + (inN D (inN D U x) p).card +
      (turnInterior D U x).card + (intermediates D U x p h).card := by
  let E : CH.Digraph := fun i j => D j i
  let Z := turnInterior D U x
  have rev : OneShortCarrier E U 3 t x := ⟨c.free.reverse,c.marked,fun i hi ne =>
    (c.other i hi ne).trans_eq (bal i hi).symm,c.remaining⟩
  have bound {F y} (car : OneShortCarrier F U 3 t x) (hy : y ∈ outN F U x) :
      t ≤ (outN F (outN F U x) y).card + (outN F (turnInterior F U x) y).card :=
    (car.other y (outN_subset hy) (fun eq => loopfree car.free (by decide) car.marked (eq ▸ (mem_outN.mp hy).2))).trans
      ((card_le_card (heads_or_neutral car.free car.marked hy)).trans (card_union_le ..))
  have f := bound c hm
  have back := bound rev (show p ∈ outN E U x from pm)
  have flip : turnInterior E U x = Z := by
    change U \ insert x (outN D U x ∪ inN D U x) = U \ insert x (inN D U x ∪ outN D U x)
    rw [union_comm]
  rw [flip] at back
  change t ≤ (inN D (inN D U x) p).card + (inN D Z p).card at back
  have pile := card_union_add_card_inter (outN D Z h) (inN D Z p)
  have inside : outN D Z h ∪ inN D Z p ⊆ Z := union_subset outN_subset (filter_subset _ _)
  have cap := card_le_card inside
  change t ≤ (outN D (outN D U x) h).card + (outN D Z h).card at f
  change 2*t ≤ _ + _ + Z.card + (outN D Z h ∩ inN D Z p).card
  omega

private theorem small_row {D : CH.Digraph} {S W : Finset ℕ} {k}
    (free : QFree D S 3) (sub : S ⊆ W) (live : S.Nonempty) (fit : S.card ≤ 3 * k)
    (lower : BypassRepair.NoHost 3 k) :
    ∃ v ∈ S, (outN D W v).card + S.card < k + W.card := by
  have contra := lower D S live fit free
  push Not at contra
  obtain ⟨v,vm,small⟩ := contra
  refine ⟨v,vm,?_⟩
  have split : outN D W v ⊆ outN D S v ∪ (W \ S) := by
    intro j jm
    by_cases js : j ∈ S
    · exact mem_union_left _ (mem_outN.mpr ⟨js,(mem_outN.mp jm).2⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨outN_subset jm,js⟩)
  have size := (card_le_card split).trans (card_union_le ..)
  rw [card_sdiff_of_subset sub] at size
  have := card_le_card sub
  omega

/-- Lower-quota induction inside any two selected endpoint sets locates one
cell of large multiplicity within their product, with the original labels. -/
theorem local_multiplicity {D U t x A B} (c : OneShortCarrier D U 3 t x)
    (bal : ∀ i ∈ U, (inN D U i).card = (outN D U i).card)
    (short : (outN D U x).card + 1 = t) (room : (turnInterior D U x).card ≤ (outN D U x).card + 2)
    (ap : A ⊆ inN D U x) (bh : B ⊆ outN D U x) (al : A.Nonempty) (bl : B.Nonempty)
    (lower : ∀ k, k ≤ t → BypassRepair.NoHost 3 k) :
    ∃ p ∈ A, ∃ h ∈ B, A.card+B.card+2 ≤
      (outN D U x).card + (A.card+2)/3 + (B.card+2)/3 + (intermediates D U x p h).card := by
  let E : CH.Digraph := fun i j => D j i
  have pa := (card_le_card ap).trans_eq (bal x c.marked)
  have hb := card_le_card bh
  have ha : A ⊆ U := ap.trans (filter_subset _ _)
  have subB : B ⊆ U := bh.trans outN_subset
  have freeA : QFree E A 3 := (c.free.mono_set ha).reverse
  obtain ⟨p,pm,smallP⟩ := small_row freeA (show A ⊆ outN E U x from ap) al
    (k := (A.card+2)/3) (by omega) (lower _ (by omega))
  obtain ⟨h,hm,smallH⟩ := small_row (c.free.mono_set subB) bh bl
    (k := (B.card+2)/3) (by omega) (lower _ (by omega))
  have pair := cell_floor c bal (ap pm) (bh hm)
  change (inN D (inN D U x) p).card + A.card < _ + (inN D U x).card at smallP
  rw [bal x c.marked] at smallP
  exact ⟨p,pm,h,hm,by omega⟩

#print axioms cell_floor
#print axioms local_multiplicity

/-- A surviving bank supplies a return cell inside every nonempty rectangle
of endpoints, with a lower bound depending on both side lengths. -/
def Multiplicity (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) : Prop :=
  ∀ A ⊆ inN D U x, ∀ B ⊆ outN D U x, A.Nonempty → B.Nonempty →
    ∃ p ∈ A, ∃ h ∈ B, A.card+B.card+2 ≤
      (outN D U x).card+(A.card+2)/3+(B.card+2)/3+(intermediates D U x p h).card

@[aesop safe forward (immediate := [cell, flat, carrier, lower]) (rule_sets := [CHGraphFamilies])]
theorem multiplicity_on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : BypassBankReplay.Cell}
    (cell : BypassBankReplay.Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r - 1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r - 1) m.x)
    (lower : ∀ k, k < r → BypassRepair.NoHost q k) : Multiplicity X.D (X.V \ m.bank) m.x := by
  have cut := flat.cutoff_eq
  subst q
  have eq : turnInterior X.D (X.V \ m.bank) m.x = BoundaryTightParentReach.neutral X.D (X.V \ m.bank) m.x := by
    ext i
    simp [turnInterior,BoundaryTightParentReach.neutral]
    tauto
  have part := BoundaryTightParentReach.partition_card carrier.free (by decide) cell.xu
  rw [flat.balanced _ cell.xu,←eq] at part
  have room := room_of_bank cell rfl
  have defect := cell.deficit
  intro A ap B bh al bl
  exact local_multiplicity carrier flat.balanced defect (by omega) ap bh al bl (fun k hk => lower k (by omega))

/-- Taking both whole banks gives a number of distinct returns that grows
with the degree floor. -/
theorem whole_bank_multiplicity {D U x} (law : Multiplicity D U x)
    (balance : (inN D U x).card = (outN D U x).card) (live : (outN D U x).Nonempty) :
    let s := (outN D U x).card
    ∃ p ∈ inN D U x, ∃ h ∈ outN D U x, s+2 ≤ 2*((s+2)/3)+(intermediates D U x p h).card := by
  have plive := card_pos.mp (balance ▸ card_pos.mpr live : 0 < (inN D U x).card)
  obtain ⟨p,pm,h,hm,bound⟩ := law _ Subset.rfl _ Subset.rfl plive live
  rw [balance] at bound
  exact ⟨p,pm,h,hm,by omega⟩

/-- A lower bound on the number of eligible endpoints places two different
intermediates on one cell whose endpoints are both eligible. -/
theorem repeat_within {D U x A B} (law : Multiplicity D U x)
    (ap : A ⊆ inN D U x) (bh : B ⊆ outN D U x) (al : A.Nonempty) (bl : B.Nonempty)
    (enough : (outN D U x).card + (A.card + 2) / 3 + (B.card + 2) / 3 ≤ A.card + B.card) :
    ∃ p ∈ A, ∃ h ∈ B, ∃ u ∈ intermediates D U x p h, ∃ v ∈ intermediates D U x p h, u ≠ v := by
  obtain ⟨p,pm,h,hm,bound⟩ := law A ap B bh al bl
  exact ⟨p,pm,h,hm,one_lt_card.mp (by omega)⟩

/-- Either two returns share eligible endpoints, or omitting the other
endpoints excluded at least half the bank size, rounded down. -/
theorem repeat_or_many_omitted {D U x A B} (law : Multiplicity D U x)
    (bal : (inN D U x).card = (outN D U x).card)
    (ap : A ⊆ inN D U x) (bh : B ⊆ outN D U x) (al : A.Nonempty) (bl : B.Nonempty) :
    (∃ p ∈ A, ∃ h ∈ B, ∃ u ∈ intermediates D U x p h, ∃ v ∈ intermediates D U x p h, u ≠ v) ∨
      (outN D U x).card/2 ≤ ((inN D U x \ A).card+(outN D U x \ B).card) := by
  by_cases enough : (outN D U x).card+(A.card+2)/3+(B.card+2)/3 ≤ A.card+B.card
  · exact Or.inl (repeat_within law ap bh al bl enough)
  · right
    rw [card_sdiff_of_subset ap, card_sdiff_of_subset bh, bal]
    have := (card_le_card ap).trans_eq bal
    have := card_le_card bh
    omega

#print axioms repeat_or_many_omitted

/-- Every cell of the chosen rectangle has too few returns for its size. -/
def BoundedReturns (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) : Prop :=
  ∃ A ⊆ inN D U x, ∃ B ⊆ outN D U x, A.Nonempty ∧ B.Nonempty ∧ ∃ cap,
    (outN D U x).card+(A.card+2)/3+(B.card+2)/3+cap < A.card+B.card+2 ∧
    ∀ p ∈ A, ∀ h ∈ B, (intermediates D U x p h).card ≤ cap

@[aesop safe forward (immediate := [law]) (rule_sets := [CHGraphFamilies])]
theorem excludes_bounded {D U x} (law : Multiplicity D U x) : ¬ BoundedReturns D U x := by
  rintro ⟨A,ap,B,bh,al,bl,cap,short,small⟩
  obtain ⟨p,pm,h,hm,pay⟩ := law A ap B bh al bl
  have := small p pm h hm
  omega

#print axioms repeat_within
#print axioms excludes_bounded

#print axioms multiplicity_on_bank
#print axioms whole_bank_multiplicity

#print axioms large_rectangle
#print axioms repeat_elsewhere
#print axioms square_returns
#print axioms repeat_of_arc
#print axioms recurrence_on_bank
#print axioms density
#print axioms repeated_return
#print axioms outside_rectangle
#print axioms on_bank
#print axioms excludes_sparse
end LeanCH.BR.ReturnRectangles
