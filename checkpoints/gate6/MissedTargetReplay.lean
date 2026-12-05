import checkpoints.gate6.MissedTargetCounting
import LeanCH.BR.BRWeightedFoldBoundary
import checkpoints.gate6.DegreeSevenExceptional
import checkpoints.shen_extension.CatalogRuleRegistration

/-! Native, labelled graph rules for the radius-three missed-target count. -/

namespace LeanCH.BR.MissedTargetReplay

open Finset BRq2 BRq3 DegreeSevenShell
open scoped BigOperators Classical

variable {D : CH.Digraph} {W : Finset ℕ}

private abbrev carrierRel (D : CH.Digraph) (W : Finset ℕ) (x y : W) : Prop := D x y = true

private noncomputable abbrev outImage (D : CH.Digraph) (W : Finset ℕ) (x : W) :=
  OAI.SeymourSecondNeighborhood.image (carrierRel D W) {x}

private theorem oriented (free : QFree D W 3) : OAI.SeymourSecondNeighborhood.IsOriented (carrierRel D W) :=
  ⟨fun x => loopfree free (by decide) x.property,
    fun {x y} => digonfree free (by decide) x.property y.property⟩

private theorem triangle (free : QFree D W 3) (x y z : W) (xy : carrierRel D W x y)
    (yz : carrierRel D W y z) : ¬carrierRel D W z x := fun zx =>
  free x 3 (by decide) (by decide) (.step y.property xy (.step z.property yz (.step x.property zx (.refl _))))

private theorem card_transfer (T : Finset W) (S : Finset ℕ) (within : S ⊆ W)
    (same : ∀ x : W, x ∈ T ↔ (x : ℕ) ∈ S) : T.card = S.card := by
  refine Finset.card_bij (fun i _ => (i : ℕ)) (fun i hi => (same i).mp hi)
    (fun i _ j _ e => Subtype.ext e) ?_
  intro i hi
  exact ⟨⟨i, within hi⟩, (same _).mpr hi, rfl⟩

private theorem sum_transfer (f : W → ℕ) (g : ℕ → ℕ) (same : ∀ x : W, f x = g x) :
    (∑ x, f x) = ∑ x ∈ W, g x := by
  simp_rw [same]
  rw [← Finset.attach_eq_univ, Finset.sum_attach]

private theorem image_mem (v x : W) : x ∈ outImage D W v ↔ D v x = true := by
  simp [outImage, carrierRel]

private theorem out_card (v : W) : (outImage D W v).card = (outN D W v).card :=
  card_transfer _ _ outN_subset fun x => by rw [image_mem, mem_outN]; simp [x.property]

private theorem paths (v : W) (k : ℕ) (x : W) :
    x ∈ Fisher.Growth.ball (carrierRel D W) k (outImage D W v) ↔
      ∃ l, 1 ≤ l ∧ l ≤ k + 1 ∧ Walk D W v x l := by
  induction k generalizing x with
  | zero =>
    change x ∈ outImage D W v ↔ _
    rw [image_mem]
    constructor
    · exact fun edge => ⟨1, le_rfl, le_rfl, .step x.property edge (.refl _)⟩
    · rintro ⟨l, pos, bound, walk⟩
      obtain rfl : l = 1 := by omega
      obtain ⟨_, prior, _, edge⟩ := walk.unsnoc
      cases prior
      exact edge
  | succ k ih =>
    rw [Fisher.Growth.ball, mem_union, OAI.SeymourSecondNeighborhood.mem_image]
    constructor
    · rintro (earlier | ⟨y, prior, edge⟩)
      · obtain ⟨l, pos, bound, walk⟩ := (ih x).mp earlier
        exact ⟨l, pos, by omega, walk⟩
      · obtain ⟨l, pos, bound, walk⟩ := (ih y).mp prior
        exact ⟨l+1, by omega, by omega, walk.snoc x.property edge⟩
    · rintro ⟨l, pos, bound, walk⟩
      by_cases earlier : l ≤ k+1
      · exact Or.inl ((ih x).mpr ⟨l, pos, earlier, walk⟩)
      obtain rfl : l = k+2 := by omega
      obtain ⟨y, prior, _, edge⟩ := walk.unsnoc
      have inside : y ∈ W := prior.end_mem_or.elim (fun eq => eq.symm ▸ v.property) id
      exact Or.inr ⟨⟨y,inside⟩, (ih _).mpr ⟨k+1, by omega, le_rfl, prior⟩, edge⟩

/-- A positive neighborhood on the subtype of actual labels is the native
root-erased labelled ball, at every radius allowed by triangle-freeness. -/
theorem positive_mem (free : QFree D W 3) (v x : W) {k : ℕ} (short : k + 1 ≤ 3) :
    x ∈ Fisher.Growth.ball (fun a b : W => D a b = true) k
      (OAI.SeymourSecondNeighborhood.image (fun a b : W => D a b = true) {v}) ↔
      (x : ℕ) ∈ positiveBall D W v (k+1) := by
  rw [paths, mem_positiveBall_iff free short]
  exact ⟨fun h => ⟨x.property, h⟩, And.right⟩

private theorem ball_card (free : QFree D W 3) (v : W) {k : ℕ} (short : k + 1 ≤ 3) :
    (Fisher.Growth.ball (carrierRel D W) k (outImage D W v)).card = (positiveBall D W v (k+1)).card :=
  card_transfer _ _ (fun _ hx => ball_subset (mem_of_mem_erase hx)) (fun x => positive_mem free v x short)

/-- Vertices attaining the specified outdegree on the labelled carrier. -/
def lowRows (D : CH.Digraph) (W : Finset ℕ) (d : ℕ) := W.filter (fun x => (outN D W x).card = d)

/-- Low rows distinct from `p` whose three positive outgoing layers miss `p`. -/
noncomputable def missedSources (D : CH.Digraph) (W : Finset ℕ) (d p : ℕ) :=
  W.filter (fun x => x ≠ p ∧ (outN D W x).card = d ∧ p ∉ positiveBall D W x 3)

private theorem low_card (d : ℕ) : (Fisher.Growth.MissedTargets.low (carrierRel D W) d).card =
    (lowRows D W d).card := by
  apply card_transfer _ _ (filter_subset ..)
  intro x
  simp only [Fisher.Growth.MissedTargets.low, mem_filter, mem_univ, true_and, x.property,
    show (OAI.SeymourSecondNeighborhood.image (carrierRel D W) {x}).card = _ from out_card x]

private theorem missed_card (free : QFree D W 3) (d : ℕ) (p : W) :
    (Fisher.Growth.MissedTargets.missed (carrierRel D W) d p).card = (missedSources D W d p).card := by
  apply card_transfer _ _ (filter_subset ..)
  intro x
  simp only [Fisher.Growth.MissedTargets.missed, mem_filter, mem_univ, true_and, x.property,
    show (OAI.SeymourSecondNeighborhood.image (carrierRel D W) {x}).card = _ from out_card x,
    show p ∈ Fisher.Growth.ball (carrierRel D W) 2 (OAI.SeymourSecondNeighborhood.image (carrierRel D W) {x}) ↔
      (p : ℕ) ∈ positiveBall D W x 3 from positive_mem free x p (by decide)]
  constructor <;> rintro ⟨ne, rest⟩
  · exact ⟨fun eq => ne (Subtype.ext eq), rest⟩
  · exact ⟨fun eq => ne (congrArg Subtype.val eq), rest⟩

/-- The universal all-orders counting fact. Its finite sums use the capstone's
actual labels and its positive outgoing balls. -/
structure CountingLaw (D : CH.Digraph) (W : Finset ℕ) : Prop where
  at_lower : ∀ d, (∀ x ∈ W, d ≤ (outN D W x).card) →
    (∑ p ∈ W, (missedSources D W d p).card) + 2 * (∑ x ∈ W, (positiveBall D W x 2).card) +
      2 * (W.card * (d+2)) ≤ 2 * (W.card * W.card) + 3 * (lowRows D W d).card

/-- Every labelled triangle-free graph contributes the unrestricted missed-target count. -/
theorem graph_counting {q : ℕ} (free : QFree D W q) (cutoff : 3 ≤ q) : CountingLaw D W := by
  classical
  constructor
  intro d lower
  have f := free.mono_bound cutoff
  have min (x : W) : d ≤ (outImage D W x).card := (lower x x.property).trans_eq (out_card x).symm
  have bound := Fisher.Growth.MissedTargets.averaged_missed_target_bound (oriented f) (triangle f) min
  have ms := sum_transfer (W := W) (fun p => (Fisher.Growth.MissedTargets.missed (carrierRel D W) d p).card)
    (fun p => (missedSources D W d p).card) (missed_card f d)
  have bs := sum_transfer (W := W) (fun x => (Fisher.Growth.ball (carrierRel D W) 1 (outImage D W x)).card)
    (fun x => (positiveBall D W x 2).card) (fun x => ball_card f x (by decide : 1+1 ≤ 3))
  change (∑ p, (Fisher.Growth.MissedTargets.missed (carrierRel D W) d p).card) +
    2 * (∑ x, (Fisher.Growth.ball (carrierRel D W) 1 (outImage D W x)).card) +
    2 * (Fintype.card W * (d+2)) ≤ 2 * (Fintype.card W * Fintype.card W) +
      3 * (Fisher.Growth.MissedTargets.low (carrierRel D W) d).card at bound
  simpa only [ms, bs, Fintype.card_coe, low_card] using bound

/-- At literal cutoff three the unrestricted law requires only cycle exclusion. -/
theorem graph_counting_three (free : QFree D W 3) : CountingLaw D W := graph_counting free le_rfl

/-- A lower quota in the worklist instantiates the unrestricted counting law. -/
theorem counting_at_lower {d : ℕ} (law : CountingLaw D W) (lower : ∀ x ∈ W, d ≤ (outN D W x).card) :
    (∑ p ∈ W, (missedSources D W d p).card) + 2 * (∑ x ∈ W, (positiveBall D W x 2).card) +
      2 * (W.card * (d+2)) ≤ 2 * (W.card * W.card) + 3 * (lowRows D W d).card := law.at_lower d lower

/-- At order `3d+1`, singleton failure on the minimum rows forces the strict
upper bound on the sum of the positive two-ball sizes. -/
theorem strict_sum_of_low_rows {d : ℕ} (free : QFree D W 3) (order : W.card = 3 * d + 1)
    (lower : ∀ x ∈ W, d ≤ (outN D W x).card) (attained : ∃ x ∈ W, (outN D W x).card = d)
    (strict : ∀ x ∈ W, (outN D W x).card = d → (positiveBall D W x 3).card + 3 ≤ 3 * d) :
    (∑ x ∈ W, (positiveBall D W x 2).card) < W.card * (2*d-1) := by
  classical
  obtain ⟨w, hw, deg⟩ := attained
  have min (x : W) : d ≤ (outImage D W x).card := (lower x x.property).trans_eq (out_card x).symm
  have live : (Fisher.Growth.MissedTargets.low (carrierRel D W) d).Nonempty := by
    refine ⟨⟨w,hw⟩, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact (out_card ⟨w,hw⟩).trans deg
  have size : 3*d+1 ≤ Fintype.card W := by rw [Fintype.card_coe]; omega
  have cuts (x : W) (hx : x ∈ Fisher.Growth.MissedTargets.low (carrierRel D W) d) :
      (Fisher.Growth.ball (carrierRel D W) 2 (outImage D W x)).card + 3 ≤ 3*d := by
    have row : (outImage D W x).card = d := (Finset.mem_filter.mp hx).2
    rw [ball_card free x (by decide : 2+1 ≤ 3)]
    exact strict x x.property ((out_card x).symm.trans row)
  have actual := Fisher.Growth.MissedTargets.singleton_two_ball_sum_lt (oriented free) (triangle free)
    min live size cuts
  have bs := sum_transfer (W := W) (fun x => (Fisher.Growth.ball (carrierRel D W) 1 (outImage D W x)).card)
    (fun x => (positiveBall D W x 2).card) (fun x => ball_card free x (by decide : 1+1 ≤ 3))
  change (∑ x, (Fisher.Growth.ball (carrierRel D W) 1 (outImage D W x)).card) +
    Fintype.card W * (d+2) < Fintype.card W * Fintype.card W at actual
  rw [bs, Fintype.card_coe] at actual
  have row := strict w hw deg
  have split : 2*d-1 + (d+2) = W.card := by omega
  have product : W.card * W.card = W.card * (2*d-1) + W.card * (d+2) := by
    rw [← Nat.mul_add, split]
  rw [product] at actual
  omega

/-- Raw labelled graph premises suffice for the catalog's strict two-ball bound. -/
theorem strict_two_ball_sum {d : ℕ} (free : QFree D W 3) (order : W.card = 3 * d + 1)
    (lower : ∀ x ∈ W, d ≤ (outN D W x).card) (attained : ∃ x ∈ W, (outN D W x).card = d)
    (singleton : ∀ x ∈ W, (positiveBall D W x 3).card + 3 ≤ 3 * (outN D W x).card) :
    (∑ x ∈ W, (positiveBall D W x 2).card) < W.card * (2*d-1) :=
  strict_sum_of_low_rows free order lower attained fun x hx eq => eq ▸ singleton x hx

/-- The opposite lower bound closes the labelled worklist branch. -/
theorem opposite_two_ball_sum_closes {d : ℕ}
    (strict : (∑ x ∈ W, (positiveBall D W x 2).card) < W.card * (2 * d - 1))
    (opposite : W.card * (2 * d - 1) ≤ ∑ x ∈ W, (positiveBall D W x 2).card) : False :=
  (Nat.not_lt_of_ge opposite) strict

/-- Unit weights turn a degree lower bound into full radius-q balls under
smaller-order induction at every order at most q*d+1. -/
theorem full_ball_of_smaller {q d : ℕ} (cutoff : 2 ≤ q) (free : QFree D W q)
    (smaller : WeightedSD.SmallerSmallRow q W.card) (order : W.card ≤ q * d + 1)
    (lower : ∀ x ∈ W, d ≤ (outN D W x).card) {x} (hx : x ∈ W) : ball D W x q = W := by
  classical
  have rows (z) (hz : z ∈ W) : WeightedSD.mass W (fun _ => 1) ≤
      WeightedSD.row q D W (fun _ => 1) z := by
    have bound : W.card ≤ 1 + q * (outN D W z).card := by
      have := Nat.mul_le_mul_left q (lower z hz)
      omega
    simpa [WeightedSD.mass, WeightedSD.row, WeightedSD.outW, outN] using
      (show (W.card : ℚ) ≤ 1 + (q : ℚ) * ((outN D W z).card : ℚ) by exact_mod_cast bound)
  exact Finset.Subset.antisymm ball_subset
    (WeightedSD.positive_feasible_diameter cutoff free smaller (fun _ => 1)
      (fun _ _ => by decide) rows x hx)

/-- With smaller-order induction, unit weights force the minimum row's
three-ball to cover the carrier. Its singleton inequality is impossible. -/
theorem singleton_closes_of_smaller {d : ℕ} (free : QFree D W 3)
    (smaller : WeightedSD.SmallerSmallRow 3 W.card) (order : W.card = 3 * d + 1)
    (lower : ∀ x ∈ W, d ≤ (outN D W x).card)
    (attained : ∃ x ∈ W, (outN D W x).card = d)
    (singleton : ∀ x ∈ W, (positiveBall D W x 3).card + 3 ≤ 3 * (outN D W x).card) :
    False := by
  classical
  obtain ⟨x, hx, dx⟩ := attained
  have full := full_ball_of_smaller (by decide : 2 ≤ 3) free smaller order.le lower hx
  have cut := singleton x hx
  rw [positiveBall, full, Finset.card_erase_of_mem hx, dx] at cut
  omega

end LeanCH.BR.MissedTargetReplay

ch_catalog_axioms LeanCH.BR.MissedTargetReplay.positive_mem
ch_catalog_axioms LeanCH.BR.MissedTargetReplay.full_ball_of_smaller
ch_catalog_axioms LeanCH.BR.MissedTargetReplay.strict_sum_of_low_rows
ch_catalog_forward LeanCH.BR.MissedTargetReplay.graph_counting [free, cutoff]
ch_catalog_forward LeanCH.BR.MissedTargetReplay.graph_counting_three [free]
ch_catalog_forward LeanCH.BR.MissedTargetReplay.counting_at_lower [law, lower]
ch_catalog_forward LeanCH.BR.MissedTargetReplay.strict_two_ball_sum [free, order, lower, attained, singleton]
ch_catalog_forward LeanCH.BR.MissedTargetReplay.opposite_two_ball_sum_closes [strict, opposite]
ch_catalog_forward LeanCH.BR.MissedTargetReplay.singleton_closes_of_smaller [free, smaller, order, lower, attained, singleton]
