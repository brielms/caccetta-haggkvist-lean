import checkpoints.compromise_eleven_20261201.el_Remaining
import checkpoints.shen_extension.CompromiseQuotaReplay
import checkpoints.shen_extension.LabelledCompromiseRecipe

namespace LeanCH.BR.CompromiseElevenOrder
open Finset BRq2 BRq3 BR45 BypassRepair CHRuleCatalog ProjectedQuotaTransfer
open CompromiseQuotaTransfer LabelledCompromiseRecipe CH.CompromiseEleven

/-- A lower-degree test only needs the single integer just above the target average. -/
theorem small_head_of_test {V : Type} [DecidableEq V] (N : V → Finset V) {l : ℕ}
    (test : LowerTest N l) (S : Finset V) (live : S.Nonempty)
    (room : (S.card-1)/3+1 < l) :
    ∃ a ∈ S, (N a ∩ S).card ≤ (S.card-1)/3 := by
  by_contra! high
  have bound := test S ((S.card-1)/3+1) live (by omega) room high
  have positive := card_pos.mpr live
  omega

/-- At degree eleven, lower quotas one through four suffice to produce a score of 21. -/
theorem score_twenty_one {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop)
    [DecidableRel A] (lo : ∀ x, ¬ A x x) (di : ∀ x y, A x y → ¬ A y x)
    (tri : ∀ x y z, A x y → A y z → ¬ A z x)
    (test : LowerTest (CH.CompromiseSeven.outN A) 5)
    (reg : ∀ v, (CH.CompromiseSeven.outN A v).card = 11)
    (good : ∃ v, (CH.CompromiseSeven.outN A v).card ≤ (CH.CompromiseSeven.second A v).card) :
    ∃ v, 21 ≤ (CH.CompromiseSeven.second A v).card + (CH.CompromiseSeven.inN A v).card := by
  by_contra! cap
  have H : Amb11 A := ⟨lo, di, tri,
    fun S live hs => small_head_of_test _ test S live (by omega),
    fun S live minimum => test S 4 live (by decide) (by decide) minimum,
    reg, fun v => by have := cap v; omega⟩
  obtain ⟨y, nine⟩ := failure_has_unpaid_nine H (by simpa only [reg] using good)
  have := cap y
  rw [nine.indegree, nine.columns] at this
  omega

theorem eleven_bound_32 {q : ℕ} (cut : 3 ≤ q) (lower : ∀ k, 0 < k → k < 5 → NoHost q k) :
    GuardedFamilyRules.OrderBound q 11 32 := by
  refine ⟨by decide, ?_⟩
  intro D U free live degree
  by_contra! size
  obtain ⟨E, sub, reg⟩ := exists_outEq degree
  apply run_with_lower (D := E) (U := U) (q := q) (l := 5) (d := 11) (b := 20)
    (P := False) ?_ (qfree_sub sub free) live cut reg lower (by omega)
  intro lo di tri test _ regular cap good
  obtain ⟨v, h⟩ := score_twenty_one _ lo di tri test regular good
  have := cap v
  omega

/-- The degree-eleven triangle row through order 32, for minimum outdegree. -/
theorem degree_eleven_triangle_through_32 {n : ℕ} (D : CH.Digraph) (low : 22 < n) (high : n ≤ 32)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 11) :
    CH.HasDirectedCycleAtMost D n 3 := by
  have q : CH.ceilDiv n 11 = 3 := by unfold CH.ceilDiv; omega
  by_contra missing
  have bad : Bad ⟨n, 11, D⟩ :=
    ⟨by change 0 < n; omega, by change 0 < 11; decide, loopless, degree,
      by simpa [cutoff, q] using missing⟩
  have cut : cutoff ⟨n, 11, D⟩ = 3 := q
  have bound := eleven_bound_32 cut.ge (fun k _ hk =>
    triangle_prefix bad cut k (hk.trans_le (by decide : 5 ≤ projectionFloor + 1)))
  have gap := live_order_gap bad bound (show 11 ≤ 11 by decide)
  change 32 + 11 < n + 11 at gap
  omega

end LeanCH.BR.CompromiseElevenOrder

/--
info: 'LeanCH.BR.CompromiseElevenOrder.degree_eleven_triangle_through_32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseElevenOrder.degree_eleven_triangle_through_32
