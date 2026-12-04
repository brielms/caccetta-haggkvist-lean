import checkpoints.compromise_generic_20261201.cg_RootSquares
import checkpoints.compromise_twelve_20261202.tw_Order35

namespace LeanCH.BR.MaximumExclusion
open Finset CH.CompromiseGeneric CH.CompromiseSeven
/-- An unpaid root forces the maximum indegree above the outgoing degree. All
other numerical restrictions on the chosen maximum root follow from the free
neighbourhood budget and its partition of the graph. -/
theorem triangle_of_maximum_exclusion {n d : ℕ} (room : 5 ≤ n) (two : 2 ≤ d) (cut : CH.ceilDiv n d = 3)
    (top : n ≤ 3*d) (available : (d-1)/3+1 < ProjectedQuotaTransfer.projectionFloor+1)
    (deny : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A],
      Fintype.card V = n → (∀ u, ¬A u u) → (∀ u v, A u v → ¬A v u) →
      (∀ u v w, A u v → A v w → ¬A w u) → (∀ u, (outN A u).card = d) → SmallUpTo A d →
      ∀ y, (∀ u, (inN A u).card ≤ (inN A y).card) → d < (inN A y).card →
      3*(inN A y).card+5*d+4 ≤ 3*n → 1+d+(MaxRoot.neutral A y).card+(inN A y).card = n → False)
    (D : CH.Digraph) (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n d) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply CompromiseTwelveOrder.triangle_of_regular_exclusion (by omega) (by omega) cut top available _ D loops degree
  intro V _ _ _ A _ size lo di tri reg small cap good
  obtain ⟨y,largest,_,upper⟩ := MaxRoot.exists_max_root lo di tri d (by omega) reg small
  obtain ⟨u,large,_⟩ := CH.CompromiseEleven.exists_underpaid d two di reg cap good
  have rich := largest u
  have parts := MaxRoot.partition_sizes lo di y
  have count := reg y
  exact deny A size lo di tri reg small y largest (by omega) (by omega) (by omega)


/-- Pooled certificates can use the linear table alone or also the integer squares
of anchored extension counts. The choice can vary with maximum indegree. -/
def Pooled (d h z : ℕ) : Prop :=
  let s : BudgetTable.Shape := ⟨d,h,z,z,false⟩
  (∃ w, ∀ p : Fin 256, Four.checkPalette (BudgetTable.term s w) (BudgetTable.admit s) p.val = true) ∨
  (∃ (w : ℕ → BudgetTable.Row) (f : ℕ → PairMoment.Factors), ∀ p : Fin 256, FullFour.checkPalette
    (PairMoment.netScore s w (fun i => PairMoment.dot (f i))) (BudgetTable.admit s) p.val = true)

theorem triangle_of_pooled {n d : ℕ} (room : 5 ≤ n) (two : 2 ≤ d) (cut : CH.ceilDiv n d = 3)
    (top : n ≤ 3*d) (available : (d-1)/3+1 < ProjectedQuotaTransfer.projectionFloor+1)
    (tables : ∀ h z, d<h → 3*h+5*d+4 ≤ 3*n → 1+d+z+h=n → Pooled d h z)
    (D : CH.Digraph) (lo : CH.Loopless D n) (deg : CH.MinOutdegreeAtLeast D n d) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply triangle_of_maximum_exclusion room two cut top available _ D lo deg
  intro V _ _ _ A _ size loops di tri reg small y largest low upper parts
  rcases tables _ _ low upper parts with ⟨w,checked⟩ | ⟨w,f,checked⟩
  · apply MaxRoot.excludes_root loops di tri d reg small y largest (by omega) false w
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg] using checked
  · apply MaxRoot.excludes_root_squares loops di tri d reg small y largest (by omega) false w f
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg] using checked

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.triangle_of_pooled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.triangle_of_pooled
