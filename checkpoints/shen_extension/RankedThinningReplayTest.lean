import checkpoints.shen_extension.RankedReachPrice
import checkpoints.shen_extension.PivotPriceBarrier
import checkpoints.shen_extension.CHFamilyWorklist

namespace LeanCH.BR.RankedThinningReplayTest
open Finset BRq2 BRq3 WeightedSD RankedThinning

/-- The registered law and its labelled sparse cut are available from the terminal's actual premise. -/
example {q D V U e m} (blocked : ¬Closure.RankedMerge.PairPays q D V) (two : 2≤q)
    (us : U ⊆ V) (room : U.card+1<V.card) (em : e∈U)
    (least : ∀ j∈U, (outN D U e).card ≤ (outN D U j).card)
    (lo : U.card/q≤m) (hi : m≤U.card) :
    ∃ S ⊆ U, S.card=m ∧ ∀ i∈U\S, q*(outN D S i).card<U.card ∨
      1+(q-1)*(outN D S i).card+(outN D U e).card<U.card := by
  have fact : Survival q D V := by
    saturate_ch_families
    assumption
  exact unit_cut fact two us room em least lo hi

open Closure FirstPacketBarrier MarkedCyclePeeling SharedArcBarrier SharedArcComponentExchange in
/-- The stopped pivot supplies the smaller graph and prices needed for the second
deletion. One instance rules out the unthinned native bank for every b at once. -/
example {q n} (X : Closure.ShortestCycleWeights.Model q n) (two : 2≤q)
    (small : SmallerSmallRow q X.V.card) {F B} (boundary : Boundary X F B)
    (least : ∀M,Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (multi : 1<(targets X.D X.V F B).card) {a c : X.V} (fresh : Fresh X F (a,c))
    (stuck : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a c) X.V) :
    let S := X.V.erase a.val
    ∀ b∈S, ∀ w : ℕ→ℚ, (∀i∈S.erase b,0≤w i) →
      RankedHeadChoices.RowBills q X.D (S.erase b) (outN X.D (S.erase b) b) w (q-2) →
      (q:ℚ)*mass (outN X.D (S.erase b) b) w ≤ mass (S.erase b) w := by
  obtain ⟨_,sat,_,z,zp,zm,zr⟩ := (SharedArcPivot.alternatives X two small boundary least multi fresh).resolve_left stuck
  have free := X.free.mono_set (erase_subset a.val X.V)
  obtain ⟨_,_,_,_,blocked⟩ := RankedReachPrice.flat_child two free sat
    (small _ _ (card_erase_lt_of_mem a.property) free) z zp zm zr
  exact blocked

/-- Extract the paper's two-vertex bound from the universal separation law.
The intersection and difference use the original labelled neighborhoods. -/
theorem two_labels {q D V w g a b} (qp : 1≤q) (free : QFree D V q)
    (law : RankedReachPrice.SeparatedPrices q D V w g) (av : a∈V) (bv : b∈V)
    (ab : a≠b) (live : (outN D V a ∩ outN D V b).Nonempty) :
    w b+g+((q:ℚ)-1)*(g/q) ≤ (q:ℚ)*mass (outN D V a\outN D V b) w := by
  classical
  let U := (V.erase a).erase b
  let H := outN D V a ∩ outN D V b
  have bu : b∈V.erase a := mem_erase.mpr ⟨ab.symm,bv⟩
  have us : U⊆V := (erase_subset ..).trans (erase_subset ..)
  have room : U.card+1<V.card := by
    dsimp [U]
    have := card_erase_add_one bu
    have := card_erase_add_one av
    omega
  have rest : V\U={a,b} := by
    ext j
    simp only [U,mem_sdiff,mem_erase,mem_insert,mem_singleton]
    constructor
    · tauto
    · rintro (rfl|rfl) <;> tauto
  have hu : H⊆U := by
    intro h hm
    obtain ⟨ah,bh⟩ := mem_inter.mp hm
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,outN_subset ah⟩⟩
    · rintro rfl
      exact BRq3.loopfree free qp bv (mem_outN.mp bh).2
    · rintro rfl
      exact BRq3.loopfree free qp av (mem_outN.mp ah).2
  have priced := law U us room H hu live (fun h hm j jm => by
    rw [rest] at jm
    rcases (show j=a ∨ j=b by simpa using jm) with rfl|rfl
    · exact (mem_outN.mp (mem_inter.mp hm).1).2
    · exact (mem_outN.mp (mem_inter.mp hm).2).2) a (by simp [rest])
  have diff : outN D V a\H=outN D V a\outN D V b := by
    ext j
    simp only [H,mem_sdiff,mem_inter]
    tauto
  simpa [rest,diff,mass,ab,ab.symm] using priced

#print axioms two_labels

/-- The strict final mass test is sharp at every cutoff, already on a transitive tournament. -/
theorem sharp {q : ℕ} (two : 2≤q) :
    let D : CH.Digraph := fun i j => decide (i<j)
    rounds q D (range q) (fun _=>1) (q-1) = {0} := by
  classical
  intro D
  have em : q-1 ∈ range q := mem_range.mpr (by omega)
  have none : outN D (range q) (q-1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j jm
    obtain ⟨jv,edge⟩ := mem_outN.mp jm
    have := mem_range.mp jv
    have := of_decide_eq_true edge
    omega
  have criterion (S : Finset ℕ) (i) : pays q D (range q) (fun _=>1) i (outN D S i) ↔ 0 < (outN D S i).card := by
    rw [unit_test (by omega) em (fun j _ => by simp [none]),card_range,none,card_empty]
    cases (outN D S i).card with
    | zero => simp [show q≠0 by omega]
    | succ d =>
      have first := Nat.mul_le_mul_left q (by omega : 1 ≤ d+1)
      have second := Nat.mul_le_mul_left (q-1) (by omega : 1 ≤ d+1)
      simp only [Nat.mul_one] at first second
      omega
  have steps (k : ℕ) : rounds q D (range q) (fun _=>1) k = range (q-k) := by
    induction k with
    | zero => simp [rounds]
    | succ k ih =>
      rw [rounds,ih]
      ext i
      rw [mem_filter,criterion,card_pos,mem_range,mem_range]
      constructor
      · rintro ⟨_,j,jm⟩
        obtain ⟨jv,ed⟩ := mem_outN.mp jm
        have := mem_range.mp jv
        have := of_decide_eq_true ed
        omega
      · intro inside
        refine ⟨by omega,i+1,mem_outN.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
        exact decide_eq_true (Nat.lt_succ_self i)
  rw [steps,show q-(q-1)=1 by omega]
  rfl

#print axioms sharp
end LeanCH.BR.RankedThinningReplayTest
