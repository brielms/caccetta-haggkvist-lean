import checkpoints.compromise_generic_20261201.cg_CofinalDegrees
import checkpoints.compromise_generic_20261201.cg_MaximumExclusion

namespace LeanCH.BR.MaximumExclusion
open Finset BRq2 BRq3 BR45 BypassRepair CHRuleCatalog LabelledCompromiseRecipe
open CH.CompromiseGeneric CH.CompromiseSeven CofinalDegrees

/-- Relabel an arbitrary induced carrier before applying a rung in the project's
original bounded-label formulation. The cutoff and minimum degree are unchanged. -/
theorem noHost_of_rung {q d : ℕ} (qp : 0 < q) (rung : Rung q d) : NoHost q d := by
  classical
  intro G U live size free degree
  have sub : U ⊆ range (U.sup id+1) := fun v hv => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hv))
  obtain ⟨e,_,_,into,onto⟩ := CH.Side.sc_finset_enumeration sub
  let E : CH.Digraph := fun i j => G (e i) (e j)
  have lift {i j k} (w : Walk E (range U.card) i j k) : Walk G U (e i) (e j) k := by
    induction w with
    | refl => exact .refl _
    | step hb hit _ ih => exact .step (into _ (mem_range.mp hb)) hit ih
  have safe : QFree E (range U.card) q := fun _ _ hp hq w => free _ _ hp hq (lift w)
  apply ShenReachTransition.no_cycle_of_free safe (rung U.card (card_pos.mpr live) size E _ _)
  · intro i hi
    change G (e i) (e i) = false
    exact Bool.eq_false_iff.mpr (loopfree free qp (into i hi))
  · intro i hi
    let H := BRq3.outN E (range U.card) i
    have covers : BRq3.outN G U (e i) ⊆ H.image e := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := onto z (outN_subset hz)
      exact mem_image.mpr ⟨j,BRq3.mem_outN.mpr ⟨mem_range.mpr hj,(BRq3.mem_outN.mp hz).2⟩,rfl⟩
    obtain ⟨T,ts,count⟩ := exists_subset_card_eq
      ((degree _ (into i hi)).trans ((card_le_card covers).trans card_image_le))
    refine ⟨T.toList,by simpa using count,T.nodup_toList,?_⟩
    intro j hj
    obtain ⟨jv,hit⟩ := BRq3.mem_outN.mp (ts (mem_toList.mp hj))
    exact ⟨mem_range.mp jv,hit⟩

/-- Degree induction at any prescribed order up to the triangle boundary. -/
theorem order_of_exclusion_prefix {d N : ℕ} (two : 2≤d) (pos : 0<N) (room : N≤3*d)
    (previous : ∀ k, 0 < k → k ≤ (d-1)/3+1 → Rung 3 k)
    (exclude : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A],
      Fintype.card V=N → (∀ u, ¬A u u) → (∀ u v, A u v → ¬A v u) →
      (∀ u v w, A u v → A v w → ¬A w u) → (∀ u, (CH.CompromiseSeven.outN A u).card=d) → SmallUpTo A d →
      ∀ y, (∀ u, (CH.CompromiseSeven.inN A u).card≤(CH.CompromiseSeven.inN A y).card) →
        d<(CH.CompromiseSeven.inN A y).card → 3*(CH.CompromiseSeven.inN A y).card+5*d+4≤3*N →
        1+d+(MaxRoot.neutral A y).card+(CH.CompromiseSeven.inN A y).card=N → False)
    (D : CH.Digraph) (loops : CH.Loopless D N) (deg : CH.MinOutdegreeAtLeast D N d) : CH.HasDirectedCycleAtMost D N 3 := by
  by_contra missing
  obtain ⟨E,sub,reg⟩ := exists_outEq (fun v (hv : v ∈ range N) =>
    Compose.FloorSix.out_card deg (mem_range.mp hv))
  let _ : Nonempty (↥(range N)) := ⟨⟨0,mem_range.mpr pos⟩⟩
  apply run_with_lower (D := E) (U := range N) (q := 3) (l := (d-1)/3+2) (d := d) (b := 2*d-1)
    (P := False) ?_ (qfree_sub sub (qfree_of_noShort loops missing)) ⟨0,mem_range.mpr pos⟩ (by decide) reg
    (fun k hp hk => noHost_of_rung (by decide) (previous k hp (by omega))) (by simp; omega)
  intro l di tri lower _ regular cap good
  let A := CompromiseQuotaTransfer.adjacency E (range N)
  have small : SmallUpTo A d := fun S hn hs => CompromiseElevenOrder.small_head_of_test _ lower S hn (by omega)
  obtain ⟨y,largest,_,upper⟩ := MaxRoot.exists_max_root l di tri d (by omega) regular small
  obtain ⟨u,large,_⟩ := CH.CompromiseEleven.exists_underpaid d two di regular cap (by simpa only [regular] using good)
  have rich := largest u
  have parts := MaxRoot.partition_sizes l di y
  have count := regular y
  have size : Fintype.card (↥(range N)) = N := by simp
  exact exclude A size l di tri regular small y largest (by dsimp only [A]; omega)
    (by dsimp only [A]; omega) (by dsimp only [A]; omega)

/-- One induction step with no fixed projection floor. Only rungs through
floor((d−1)/3)+1 are consumed by the small-set test. -/
theorem rung_of_exclusion_prefix {d : ℕ} (two : 2 ≤ d)
    (previous : ∀ k, 0 < k → k ≤ (d-1)/3+1 → Rung 3 k)
    (exclude : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop) [DecidableRel A],
      Fintype.card V=3*d → (∀ u, ¬A u u) → (∀ u v, A u v → ¬A v u) →
      (∀ u v w, A u v → A v w → ¬A w u) → (∀ u, (CH.CompromiseSeven.outN A u).card=d) → SmallUpTo A d →
      ∀ y, (∀ u, (CH.CompromiseSeven.inN A u).card≤(CH.CompromiseSeven.inN A y).card) →
        d<(CH.CompromiseSeven.inN A y).card → 3*(CH.CompromiseSeven.inN A y).card+5*d+4≤3*(3*d) →
        1+d+(MaxRoot.neutral A y).card+(CH.CompromiseSeven.inN A y).card=3*d → False) : Rung 3 d := by
  intro n np nd D loops degree
  apply OrderExtension.of_top_order np nd _ D loops degree
  exact order_of_exclusion_prefix two (by omega) (by omega) previous exclude

/-- The all-pooled specialization of the degree induction step. -/
theorem rung_of_pooled_prefix {d : ℕ} (two : 2 ≤ d)
    (previous : ∀ k, 0 < k → k ≤ (d-1)/3+1 → Rung 3 k)
    (tables : ∀ h z, d<h → 3*h+5*d+4 ≤ 3*(3*d) → 1+d+z+h=3*d → Pooled d h z) : Rung 3 d := by
  apply rung_of_exclusion_prefix two previous
  intro V _ _ _ A _ size l di tri regular small y largest rich upper parts
  rcases tables _ _ rich upper parts with ⟨w,checked⟩ | ⟨w,f,checked⟩
  · apply MaxRoot.excludes_root l di tri d regular small y largest (by omega) false w
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,regular] using checked
  · apply MaxRoot.excludes_root_squares l di tri d regular small y largest (by omega) false w f
    simpa only [MaxRoot.rootShape,MaxRoot.mark_pooled,regular] using checked

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.rung_of_pooled_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.rung_of_pooled_prefix
