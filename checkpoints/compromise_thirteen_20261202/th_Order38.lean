import checkpoints.compromise_thirteen_20261202.th_Order
import checkpoints.compromise_thirteen_20261202.cases.n38_d13_h14_rpooled_checks
import checkpoints.compromise_thirteen_20261202.cases.n38_d13_h15_rpooled_checks

namespace LeanCH.BR.CompromiseThirteenOrder
open CH.CompromiseGeneric CH.CompromiseSeven BudgetTable Four

/-- A family of pooled certificates indexed by the admissible maximum indegrees
implies the original triangle statement. The only lower-degree information is the
small-set test on at most d vertices and the triangle prefix used by the replay. -/
theorem triangle_of_pooled_cases {n d : ℕ} (room : 5 ≤ n) (two : 2 ≤ d) (cut : CH.ceilDiv n d = 3)
    (top : n ≤ 3*d) (available : (d-1)/3+1 < ProjectedQuotaTransfer.projectionFloor+1)
    (cases : ∀ h z, d < h → 3*h+5*d+4 ≤ 3*n → 1+d+z+h = n →
      ∃ w : ℕ → Row, ∀ p : Fin 256, checkPalette (term ⟨d,h,z,z,false⟩ w) (admit ⟨d,h,z,z,false⟩) p.val = true)
    (D : CH.Digraph) (loop : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n d) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply CompromiseTwelveOrder.triangle_of_regular_exclusion (by omega) (by omega) cut top available _ D loop degree
  intro V _ _ _ A _ order lo di tri reg small cap good
  obtain ⟨y,largest,_,upper⟩ := MaxRoot.exists_max_root lo di tri d (by omega) reg small
  obtain ⟨u,large,_⟩ := CH.CompromiseEleven.exists_underpaid d two di reg cap good
  have mx := largest u
  have parts := MaxRoot.partition_sizes lo di y
  have count := reg y
  obtain ⟨w,checked⟩ := cases (inN A y).card (MaxRoot.neutral A y).card (by omega) (by omega) (by omega)
  apply MaxRoot.excludes_root lo di tri d reg small y largest (by omega) false w
  simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg] using checked

theorem degree_thirteen_triangle_through_38 {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 38)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 13) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos high _ D loops degree
  apply triangle_of_pooled_cases (by decide) (by decide) (by decide) (by decide) (by decide)
  intro h z lower upper size
  rcases (show h = 14 ∨ h = 15 by omega) with rfl | rfl
  · have : z = 10 := by omega
    subst z
    exact ⟨Cases.n38_d13_h14_rpooled.weights,Cases.n38_d13_h14_rpooled.checked⟩
  · have : z = 9 := by omega
    subst z
    exact ⟨Cases.n38_d13_h15_rpooled.weights,Cases.n38_d13_h15_rpooled.checked⟩

end LeanCH.BR.CompromiseThirteenOrder

/-- info: 'LeanCH.BR.CompromiseThirteenOrder.degree_thirteen_triangle_through_38' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseThirteenOrder.degree_thirteen_triangle_through_38
