import checkpoints.compromise_sixteen_20261202.sx_Order47
import checkpoints.compromise_generic_20261201.cg_UniversalSmall
import checkpoints.compromise_generic_20261201.cg_MaximumReturns
import checkpoints.compromise_generic_20261201.cg_UnderpaidOne

namespace LeanCH.BR.CompromiseSixteenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven RowReplacement
open BypassRepair CHRuleCatalog CompromiseQuotaTransfer

theorem ceiling_of_prefix {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : V → V → Prop} [DecidableRel A] (order : Fintype.card V=48) (g : Regular A 16)
    (small : SmallUpTo A 16) (x : V) : (inN A x).card≤17 := by
  have bound := indegrees_outside (d:=16) (by decide) (by decide) order
    (fun u h => g.digon u u h h) g.digon g.triangle g.degree small (fun h => 18≤h)
    (fun _ _ ub hb => hb.trans ub) (fun _ _ ub part hi => high_top ub part hi) x
  omega

/-- A graph exclusion for the remaining frame can use the indegree ceiling
and the zero-return law after any regular row replacement. -/
theorem of_stable_zero
    (positive : ∀ r, 0<r → r≤14 → MaxRoot.Certificate ⟨16,17,14,r,true⟩)
    (deny : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A],
      Fintype.card V=48 → Regular A 16 → SmallUpTo A 16 →
      (∀ (E : V → V → Prop) [DecidableRel E], Regular E 16 → ∀ u, (inN E u).card≤17) →
      (∀ (E : V → V → Prop) [DecidableRel E], Regular E 16 → ∀ u, (inN E u).card=17 → MaxRoot.mark E u true=∅) →
      (∀ u, 14≤(second A u).card) → ∀ y, (inN A y).card=17 →
      (∑ u∈outN A y, (16-(inN A u).card))≤14 → False)
    {n : ℕ} (D : CH.Digraph) (pos : 0<n) (order : n≤48) (lo : CH.Loopless D n)
    (degree : CH.MinOutdegreeAtLeast D n 16) : CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos order _ D lo degree
  intro G loops reg
  by_contra missing
  have cut : cutoff ⟨48,16,G⟩=3 := by change CH.ceilDiv 48 16=3; decide
  have bad : Bad ⟨48,16,G⟩ := ⟨by exact (by decide : 0<48),by exact (by decide : 0<16),loops,reg,by simpa only [cut] using missing⟩
  have lower (t : ℕ) (_ : 0<t) (ht : t≤6) : NoHost 3 t := by
    exact cut ▸ triangle_prefix bad cut t (ht.trans_lt (by decide))
  apply missing
  apply MaximumExclusion.triangle_of_underpaid_one (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ _ hi part hb => high_top hi part hb) _ G loops reg
  intro V _ _ _ A _ size l di tri out small y full _ charge
  have original : Regular A 16 := ⟨di,tri,out⟩
  have tests (E : V → V → Prop) [DecidableRel E] (g : Regular E 16) : SmallUpTo E 16 :=
    MaximumExclusion.universal_small E g.digon g.triangle lower
  have ceiling (E : V → V → Prop) [DecidableRel E] (g : Regular E 16) :=
    ceiling_of_prefix size g (tests E g)
  apply deny A size original small ceiling _ _ y full charge
  · intro E _ g
    exact MaxRoot.all_maxima_zero (fun u e => g.digon u u e e) g.digon g.triangle g.degree
      (tests E g) (by omega) (ceiling E g) (z:=14) (by omega) positive
  · intro u
    have h := second_of_indegree original (by decide) ceiling u
    omega

end LeanCH.BR.CompromiseSixteenOrder

/-- info: 'LeanCH.BR.CompromiseSixteenOrder.of_stable_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSixteenOrder.of_stable_zero
