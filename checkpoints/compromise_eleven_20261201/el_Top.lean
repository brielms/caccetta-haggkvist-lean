import checkpoints.compromise_eleven_20261201.el_Order
import checkpoints.compromise_eleven_20261201.el_ParentThreshold
import checkpoints.compromise_eleven_20261201.el_FourReturns

namespace CH.CompromiseEleven
open Finset CH.CompromiseSeven

variable {V : Type} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Equality in the directed triangle order count exhausts the whole carrier. -/
theorem root_covers_at_equality (lo : ∀ x, ¬ A x x)
    (di : ∀ x y, A x y → ¬ A y x) (tri : ∀ x y z, A x y → A y z → ¬ A z x)
    (y : V) (size : Fintype.card V ≤
      1 + (outN A y).card + (second A y).card + (inN A y).card) :
    (({y} ∪ outN A y) ∪ second A y) ∪ inN A y = univ := by
  have left : Disjoint ({y} : Finset V) (outN A y) := by simp [lo]
  have middle : Disjoint ({y} ∪ outN A y) (second A y) := by
    apply disjoint_left.mpr
    intro x hx hz
    have f := (mem_second _ _ _).mp hz
    rcases mem_union.mp hx with h | h
    · exact f.1 (mem_singleton.mp h)
    · exact f.2.1 ((mem_outN _ _ _).mp h)
  have right : Disjoint (({y} ∪ outN A y) ∪ second A y) (inN A y) := by
    apply disjoint_left.mpr
    intro x hx hi
    have xy := (mem_inN _ _ _).mp hi
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · exact lo y (mem_singleton.mp h ▸ xy)
      · exact di y x ((mem_outN _ _ _).mp h) xy
    · obtain ⟨_, _, w, yw, wx⟩ := (mem_second _ _ _).mp h
      exact tri y w x yw wx xy
  apply eq_of_subset_of_card_le (subset_univ _)
  simpa only [card_univ, card_union_of_disjoint right, card_union_of_disjoint middle,
    card_union_of_disjoint left, card_singleton] using size

structure TopFrame (A : V → V → Prop) [DecidableRel A] (y : V) : Prop extends UnpaidNine A y where
  threeReturns : ((second A y).filter (fun c => 0 < uu A y c)).card ≤ 3
  covers : (({y} ∪ outN A y) ∪ second A y) ∪ inN A y = univ
  parentTail : ∀ (T : Finset V) (t : ℕ), T.Nonempty → T ⊆ inN A y →
    (∀ b ∈ T, t ≤ (second A y ∩ inN A b).card) →
    T.card + t ≤ 11 + ((outN A y).filter (fun a => t ≤ ex A y a)).card + (T.card-1)/3

open LeanCH.BR.CompromiseQuotaTransfer LeanCH.BR.CompromiseElevenOrder in
theorem top_frame_of_failure (H : Amb11 A) (lower : LowerTest (outN A) 5)
    (size : Fintype.card V ≤ 33) (good : ∃ v, 11 ≤ (second A v).card) :
    ∃ y, TopFrame A y := by
  obtain ⟨y, nine⟩ := failure_has_unpaid_nine H good
  have cover := root_covers_at_equality H.loopless H.noDigon H.noTri y
    (by rw [H.regular, nine.columns, nine.indegree]; omega)
  refine ⟨y, nine, nine_at_most_three_returns H y nine.columns nine.charge, cover, ?_⟩
  intro T t live sub hit
  have small := card_le_card sub
  rw [nine.indegree] at small
  have low := small_head_of_test _ lower T live (by omega)
  have bound := parent_threshold H.noDigon H.noTri (outN A y) (second A y) (inN A y)
    {y} T 11 t ((T.card-1)/3) sub hit (fun b _ => (H.regular b).ge)
    (fun b _ => by rw [cover]; exact subset_univ _) low
  rw [card_singleton, nine.columns, nine.indegree] at bound
  unfold ex
  omega

end CH.CompromiseEleven

namespace LeanCH.BR.CompromiseElevenOrder
open Finset BRq2 BRq3 BR45 BypassRepair CHRuleCatalog ProjectedQuotaTransfer
open CompromiseQuotaTransfer LabelledCompromiseRecipe CH.CompromiseEleven

/-- A missing triangle at the remaining order gives a saturated unpaid root on an actual
spanning degree-eleven subgraph of the input, on its original labels. -/
theorem order_33_ambient (D : CH.Digraph) (lo : CH.Loopless D 33)
    (degree : CH.MinOutdegreeAtLeast D 33 11) (missing : ¬ CH.HasDirectedCycleAtMost D 33 3) :
    ∃ E : CH.Digraph, (∀ a b, E a b = true → D a b = true) ∧ OutEq 11 E (range 33) ∧
      Amb11 (adjacency E (range 33)) ∧ ∃ y, TopFrame (adjacency E (range 33)) y := by
  have bad : Bad ⟨33,11,D⟩ := ⟨by change 0 < 33; decide, by change 0 < 11; decide,
    lo, degree, by simpa [cutoff, CH.ceilDiv] using missing⟩
  have cut : cutoff ⟨33,11,D⟩ = 3 := by change CH.ceilDiv 33 11 = 3; decide
  obtain ⟨E, sub, reg⟩ := exists_outEq (fun v (hv : v ∈ range 33) =>
    Compose.FloorSix.out_card degree (mem_range.mp hv))
  refine ⟨E, sub, reg, ?_⟩
  apply run_with_lower (q := 3) (l := 5) (d := 11) (b := 21) ?_
    (qfree_sub sub (qfree_of_noShort lo missing)) (by simp) (by decide) reg
    (fun k _ hk => cut ▸ triangle_prefix bad cut k (hk.trans_le (by decide : 5 ≤ projectionFloor + 1)))
    (by simp)
  intro loopless digon triangle lower _ regular cap good
  have H : Amb11 (adjacency E (range 33)) := ⟨loopless, digon, triangle,
    fun S live hs => small_head_of_test _ lower S live (by omega),
    fun S live minimum => lower S 4 live (by decide) (by decide) minimum, regular, cap⟩
  exact ⟨H, top_frame_of_failure H lower (by simp) (by simpa only [regular] using good)⟩

theorem order_33_frame (D : CH.Digraph) (lo : CH.Loopless D 33)
    (degree : CH.MinOutdegreeAtLeast D 33 11) (missing : ¬ CH.HasDirectedCycleAtMost D 33 3) :
    ∃ E : CH.Digraph, (∀ a b, E a b = true → D a b = true) ∧ OutEq 11 E (range 33) ∧
      ∃ y, TopFrame (adjacency E (range 33)) y := by
  obtain ⟨E, sub, reg, _, frame⟩ := order_33_ambient D lo degree missing
  exact ⟨E, sub, reg, frame⟩

end LeanCH.BR.CompromiseElevenOrder

/-- info: 'LeanCH.BR.CompromiseElevenOrder.order_33_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseElevenOrder.order_33_frame
