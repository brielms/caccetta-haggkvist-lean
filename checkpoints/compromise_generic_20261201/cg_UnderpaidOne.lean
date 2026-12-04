import checkpoints.compromise_generic_20261201.cg_ThirteenTenths

namespace LeanCH.BR.MaximumExclusion
open Finset CH.CompromiseSeven CH.CompromiseGeneric

/-- Once indegrees above d+1 have been eliminated, an underpaid root is a
maximum root and its actual nonnegative row deficits sum to at most d−2. -/
theorem underpaid_one {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    {d : ℕ} (two : 2≤d) (di : ∀ a b, A a b → ¬A b a) (reg : ∀ a, (outN A a).card=d)
    (cap : ∀ a, (second A a).card+(inN A a).card≤2*d-1) (good : ∃ a, d≤(second A a).card)
    (upper : ∀ a, (inN A a).card≤d+1) :
    ∃ y, (inN A y).card=d+1 ∧ (∀ a, (inN A a).card≤(inN A y).card) ∧
      ∑ a∈outN A y, (d-(inN A a).card) ≤ d-2 := by
  obtain ⟨y,rich,paid⟩ := CH.CompromiseEleven.exists_underpaid d two di reg cap good
  have size : (inN A y).card=d+1 := by have := upper y; omega
  rw [size,Nat.add_sub_cancel_left,Nat.mul_one] at paid
  exact ⟨y,size,fun a => size ▸ upper a,by omega⟩

/-- At arbitrary order and degree, separate the easier upper indegrees
from the single tight case where the sharp transport inequality also holds. -/
theorem triangle_of_underpaid_one {n d : ℕ} (room : 5≤n) (two : 2≤d) (cut : CH.ceilDiv n d=3)
    (top : n≤3*d) (available : (d-1)/3+1<ProjectedQuotaTransfer.projectionFloor+1)
    (high : ∀ h z, 3*h+5*d+4≤3*n → 1+d+z+h=n → d+2≤h → Pooled d h z)
    (deny : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A],
      Fintype.card V=n → (∀ u, ¬A u u) → (∀ u v, A u v → ¬A v u) →
      (∀ u v w, A u v → A v w → ¬A w u) → (∀ u, (outN A u).card=d) → SmallUpTo A d →
      ∀ y, (inN A y).card=d+1 → (∀ a, (inN A a).card≤(inN A y).card) →
      (∑ a∈outN A y, (d-(inN A a).card))≤d-2 → False)
    (D : CH.Digraph) (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n d) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply CompromiseTwelveOrder.triangle_of_regular_exclusion (by omega) (by omega) cut top available _ D loops degree
  intro V _ _ _ A _ order lo di tri reg small cap good
  have upper (a : V) : (inN A a).card≤d+1 := by
    have out := indegrees_outside (by omega) room order lo di tri reg small
      (fun h => d+2≤h) (fun _ _ le hb => hb.trans le) high a
    omega
  obtain ⟨y,size,largest,charge⟩ := underpaid_one two di reg cap good upper
  exact deny A order lo di tri reg small y size largest charge

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.triangle_of_underpaid_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.triangle_of_underpaid_one
