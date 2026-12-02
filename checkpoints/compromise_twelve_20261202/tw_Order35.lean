import checkpoints.compromise_twelve_20261202.tw_Order
import checkpoints.compromise_generic_20261201.cg_RootReplay
import checkpoints.compromise_generic_20261201.cg_OrderExtension
import checkpoints.compromise_twelve_20261202.cases.n35_d12_h12_rpooled_checks
import checkpoints.compromise_twelve_20261202.cases.n35_d12_h13_rpooled_checks

namespace LeanCH.BR.CompromiseTwelveOrder
open Finset BRq2 BRq3 BR45 BypassRepair CHRuleCatalog ProjectedQuotaTransfer
open CompromiseQuotaTransfer LabelledCompromiseRecipe CompromiseElevenOrder
open CH.CompromiseGeneric CH.CompromiseSeven

/-- It suffices to exclude exact-regular labelled carriers at the requested order.
The local induction test for any row subset uses only degrees at most the projection floor. -/
theorem triangle_of_regular_exclusion {n d : ℕ} (pos : 0 < n) (dp : 0 < d)
    (q : CH.ceilDiv n d = 3) (room : n ≤ 3*d) (smallDegree : (d-1)/3+1 < projectionFloor+1)
    (deny : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (A : V → V → Prop) [DecidableRel A], Fintype.card V = n →
      (∀ u, ¬A u u) → (∀ u v, A u v → ¬A v u) → (∀ u v w, A u v → A v w → ¬A w u) →
      (∀ u, (CH.CompromiseSeven.outN A u).card = d) → SmallUpTo A d →
      (∀ u, (second A u).card + (CH.CompromiseSeven.inN A u).card ≤ 2*d-1) →
      (∃ u, d ≤ (second A u).card) → False)
    (D : CH.Digraph) (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n d) :
    CH.HasDirectedCycleAtMost D n 3 := by
  by_contra missing
  have bad : Bad ⟨n,d,D⟩ := ⟨pos,dp,loops,degree,by simpa [cutoff,q] using missing⟩
  have cut : cutoff ⟨n,d,D⟩ = 3 := q
  obtain ⟨E,sub,reg⟩ := exists_outEq (fun v (hv : v ∈ range n) =>
    Compose.FloorSix.out_card degree (mem_range.mp hv))
  have live : (range n).Nonempty := ⟨0,mem_range.mpr pos⟩
  let _ : Nonempty (↥(range n)) := ⟨⟨0,mem_range.mpr pos⟩⟩
  apply run_with_lower (D := E) (U := range n) (q := 3) (l := projectionFloor+1) (d := d) (b := 2*d-1)
    (P := False) ?_ (qfree_sub sub (qfree_of_noShort loops missing)) live (by decide) reg
    (fun k _ hk => cut ▸ triangle_prefix bad cut k hk) (by simp; omega)
  intro lo di tri lower _ regular cap good
  apply deny (adjacency E (range n)) (by simp) lo di tri regular ?_ cap (by simpa only [regular] using good)
  intro S hn hs
  exact small_head_of_test _ lower S hn (by omega)

private theorem no_order35 {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop) [DecidableRel A] (n : Fintype.card V = 35)
    (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (reg : ∀ u, (CH.CompromiseSeven.outN A u).card = 12) (small : SmallUpTo A 12) : False := by
  obtain ⟨y,largest,low,upper⟩ := MaxRoot.exists_max_root lo di tri 12 (by decide) reg small
  obtain ⟨nA,nB⟩ := MaxRoot.partition_sizes lo di y
  rw [reg] at nA
  rw [n] at nB upper
  have big : 5 ≤ Fintype.card V := by omega
  rcases (show (CH.CompromiseSeven.inN A y).card = 12 ∨ (CH.CompromiseSeven.inN A y).card = 13 by omega) with h | h
  · have z : (MaxRoot.neutral A y).card = 10 := by omega
    apply MaxRoot.excludes_root lo di tri 12 reg small y largest big false Cases.n35_d12_h12_rpooled.weights
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg,h,z,Cases.n35_d12_h12_rpooled.shape] using
      Cases.n35_d12_h12_rpooled.checked
  · have z : (MaxRoot.neutral A y).card = 9 := by omega
    apply MaxRoot.excludes_root lo di tri 12 reg small y largest big false Cases.n35_d12_h13_rpooled.weights
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,reg,h,z,Cases.n35_d12_h13_rpooled.shape] using
      Cases.n35_d12_h13_rpooled.checked

theorem degree_twelve_triangle_through_35 {n : ℕ} (D : CH.Digraph) (pos : 0 < n) (high : n ≤ 35)
    (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 12) :
    CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos high _ D loops degree
  exact triangle_of_regular_exclusion (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun A _ n lo di tri reg small _ _ => no_order35 A n lo di tri reg small)

end LeanCH.BR.CompromiseTwelveOrder

/-- info: 'LeanCH.BR.CompromiseTwelveOrder.degree_twelve_triangle_through_35' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseTwelveOrder.degree_twelve_triangle_through_35
