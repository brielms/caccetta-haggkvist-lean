import checkpoints.triangle_arbitrary_20261202.payment.AlternatingSupport

namespace CH.TrianglePayment.Alternating
open Finset CH.CompromiseSeven CH.CompromiseWeighted CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour CH.CompromiseGame
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {A : V → V → Prop} [DecidableRel A]

/-- A positive weighting in which every parent row dominates its neutral
row forces a second weighting making every forward row exactly tight.
Both the first and strict second neighbourhoods use the original vertex
set. In particular a single occupied vertex pays the weighted compromise. -/
theorem marked_payment (di : ∀x y,A x y → ¬A y x)
    (tri : ∀x y z,A x y → A y z → ¬A z x) (w : V → ℝ) (wp : ∀x,0<w x)
    (paid : ∀x,mass w (neutral A x) ≤ inWeight A w x) :
    ∃q∈simplex,(∀x,outWeight A q x = mass q (neutral A x) ∧ secondWeight A q x = outWeight A q x) ∧
      ∃v,0<q v ∧ 2*outWeight A q v ≤ inWeight A q v+secondWeight A q v := by
  classical
  let F (x y : V) := A y x
  have neu (x : V) : neutral F x = neutral A x := by
    ext y; simp only [RowReplacement.neutral_iff,F]; tauto
  have paidF (x : V) : mass w (neutral F x) ≤ outWeight F w x := by rw [neu]; exact paid x
  obtain ⟨q,hq,bal,_,full⟩ := turn (A:=F) (fun _ _ => di _ _) (fun _ _ _ h j => tri _ _ _ j h) w wp paidF
  have eqN (x : V) : outWeight A q x = mass q (neutral A x) := neu x ▸ bal x
  have reach (x : V) : secondWeight A q x = mass q (neutral A x) := by
    apply sum_subset (second_subset_neutral tri x)
    intro y yn miss
    apply le_antisymm _ (hq.1 y)
    by_contra! py
    have ny : x∈neutral F y := by
      rw [neu,RowReplacement.neutral_iff]
      have ne := (RowReplacement.neutral_iff ..).mp yn
      exact ⟨ne.1.symm,ne.2.2,ne.2.1⟩
    rw [←(full y py).1] at ny
    obtain ⟨_,_,z,yz,zx⟩ := (mem_second ..).mp ny
    obtain ⟨ne,_,xy⟩ := (RowReplacement.neutral_iff ..).mp yn
    exact miss ((mem_second ..).mpr ⟨ne,xy,z,zx,yz⟩)
  have live := (sum_pos_iff_of_nonneg (s:=(univ:Finset V)) (fun x _ => hq.1 x)).mp
    (show 0<∑x,q x by rw [hq.2]; norm_num)
  have same : ∃v,0<q v ∧ outWeight A q v ≤ inWeight A q v := by
    by_contra! bad
    obtain ⟨u,_,pu⟩ := live
    have bound (x : V) : q x*inWeight A q x ≤ q x*outWeight A q x := by
      by_cases px : 0<q x
      · exact mul_le_mul_of_nonneg_left (bad x px).le px.le
      · have zero := le_antisymm (le_of_not_gt px) (hq.1 x); simp [zero]
    have strict := sum_lt_sum (s:=(univ:Finset V)) (fun x _ => bound x)
      ⟨u,mem_univ _,mul_lt_mul_of_pos_left (bad u pu) pu⟩
    have swap : (∑x,q x*outWeight A q x) = ∑x,q x*inWeight A q x := weighted_double_count A q q
    linarith
  obtain ⟨v,pv,ok⟩ := same
  refine ⟨q,hq,fun x => ⟨eqN x,(reach x).trans (eqN x).symm⟩,v,pv,?_⟩
  rw [reach,←eqN]; linarith

end CH.TrianglePayment.Alternating

/-- info: 'CH.TrianglePayment.Alternating.marked_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Alternating.marked_payment
