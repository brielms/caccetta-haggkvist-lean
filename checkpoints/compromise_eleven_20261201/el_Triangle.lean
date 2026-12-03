import checkpoints.compromise_eleven_20261201.el_FlagBridge
import checkpoints.compromise_eleven_20261201.el_FlagCount1
import checkpoints.compromise_eleven_20261201.el_FlagCount2
import checkpoints.compromise_eleven_20261201.el_FlagCount3

namespace CH.CompromiseEleven.Flags
open Finset CH.CompromiseSeven

theorem impossible_top {V : Type} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    (H : Amb11 adj) (y : V) (top : TopFrame adj y) (size : Fintype.card V = 33) : False := by
  have nonempty : (returning adj y).Nonempty := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((outN adj y).filter (fun a => 11-(inN adj a).card=0)).card by
      have := top.twoRows; omega)
    have zero := (mem_filter.mp ha).2
    obtain ⟨c,hc,ret⟩ := top.seesReturn a (mem_filter.mp ha).1 (by omega)
    exact ⟨c,mem_filter.mpr ⟨(mem_inter.mp hc).2,ret⟩⟩
  have low := card_pos.mpr nonempty
  have high : (returning adj y).card ≤ 3 := top.threeReturns
  apply no_top_of_checked_blocks H y top size
  rcases (show (returning adj y).card = 1 ∨ (returning adj y).card = 2 ∨
      (returning adj y).card = 3 by omega) with h | h | h
  · rw [h]; exact pass_1
  · rw [h]; exact pass_2
  · rw [h]; exact pass_3

end CH.CompromiseEleven.Flags

namespace LeanCH.BR.CompromiseElevenOrder
open Finset BRq2 BRq3 BR45 BypassRepair CHRuleCatalog ProjectedQuotaTransfer
open CompromiseQuotaTransfer LabelledCompromiseRecipe CH.CompromiseEleven

/-- Any surviving carrier of minimum outdegree eleven has at least 34 labels.
Only lower-degree triangle tests one through four enter the proof. -/
theorem eleven_bound {q : ℕ} (cut : 3 ≤ q) (lower : ∀ k, 0 < k → k < 5 → NoHost q k) :
    GuardedFamilyRules.OrderBound q 11 33 := by
  refine ⟨by decide,?_⟩
  intro D U free live degree
  by_contra! room
  have small := (eleven_bound_32 cut lower).bound D U free live degree
  have size : U.card = 33 := by omega
  obtain ⟨E,sub,reg⟩ := exists_outEq degree
  apply run_with_lower (D := E) (U := U) (q := q) (l := 5) (d := 11) (b := 21)
    (P := False) ?_ (qfree_sub sub free) live cut reg lower (by omega)
  intro loopless digon triangle test _ regular cap good
  have H : Amb11 (adjacency E U) := ⟨loopless, digon, triangle,
    fun S live hs => small_head_of_test _ test S live (by omega),
    fun S live minimum => test S 4 live (by decide) (by decide) minimum, regular, cap⟩
  have n33 : Fintype.card (↥U) = 33 := by simpa using size
  obtain ⟨y,top⟩ := top_frame_of_failure H test n33.le (by simpa only [regular] using good)
  exact Flags.impossible_top H y top n33

/-- Every loopless digraph with minimum outdegree eleven and 23 through 33 vertices
has a directed cycle of length at most three. -/
theorem degree_eleven_triangle {n : ℕ} (D : CH.Digraph) (low : 22 < n) (high : n ≤ 33)
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 11) :
    CH.HasDirectedCycleAtMost D n 3 := by
  have q : CH.ceilDiv n 11 = 3 := by unfold CH.ceilDiv; omega
  by_contra missing
  have bad : Bad ⟨n,11,D⟩ := ⟨by change 0 < n; omega,by change 0 < 11; decide,
    loopless,degree,by simpa [cutoff,q] using missing⟩
  have cut : cutoff ⟨n,11,D⟩ = 3 := q
  have bound := eleven_bound cut.ge (fun k _ hk =>
    triangle_prefix bad cut k (hk.trans_le (by decide : 5 ≤ projectionFloor + 1)))
  have gap := live_order_gap bad bound (show 11 ≤ 11 by decide)
  change 33+11 < n+11 at gap
  omega

end LeanCH.BR.CompromiseElevenOrder

/-- info: 'LeanCH.BR.CompromiseElevenOrder.degree_eleven_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseElevenOrder.degree_eleven_triangle
