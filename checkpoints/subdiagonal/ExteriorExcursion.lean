import checkpoints.shen_extension.TightCycleSuccessor
import checkpoints.subdiagonal.FanRingOne

/-! The two-parent exterior vertex in a first-subdiagonal counterexample can
reach a vertex with two heads on the same cycle, entirely outside that cycle. -/

namespace LeanCH.BR.FanRing
open Finset BRq2 BRq3

/-- If a graph is too small to support degree `d`, fewer than `d` labels
can be out of range of every deficient row. Otherwise all deficient rows
can simultaneously add the same `d` distant heads without a short cycle. -/
theorem few_far_from_deficiency {D : CH.Digraph} {U F : Finset ℕ} {q d : ℕ}
    (free : QFree D U q) (live : U.Nonempty) (order : U.card ≤ q * d) (lower : BypassRepair.NoHost q d)
    (sub : F ⊆ U) (far : ∀ x ∈ F, ∀ y ∈ U, (outN D U y).card < d →
      ∀ h, h < q → ¬ Walk D U x y h) : F.card < d := by
  classical
  by_contra! enough
  let P := U.filter fun x => (outN D U x).card < d
  let E := DeleteRepair.repair D P (fun _ => F)
  have safe : QFree E U q := DeleteRepair.repair_qfree free (by
    intro _ _ x hx y hy h len
    exact far x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2 h (by omega))
  apply lower E U live order safe
  intro x hx
  by_cases low : (outN D U x).card < d
  · have incl : F ⊆ outN E U x := fun v hv =>
      mem_outN.mpr ⟨sub hv, DeleteRepair.repair_new (mem_filter.mpr ⟨hx, low⟩) hv⟩
    exact enough.trans (card_le_card incl)
  · have incl : outN D U x ⊆ outN E U x := fun v hv =>
      mem_outN.mpr ⟨(mem_outN.mp hv).1, DeleteRepair.repair_old (mem_outN.mp hv).2⟩
    exact (le_of_not_gt low).trans (card_le_card incl)

/-- After deleting `A`, every remaining starting vertex reaches a row with
more than `t` heads in `A` in at most `q` arcs, entirely in the complement. -/
theorem reach_return_row {D : CH.Digraph} {V A : Finset ℕ} {q d t z : ℕ}
    (free : QFree D V q) (degree : ∀ x ∈ V, d + t ≤ (outN D V x).card)
    (inside : A ⊆ V) (order : (V \ A).card ≤ q * d) (lower : BypassRepair.NoHost q d)
    (start : z ∈ V \ A) :
    ∃ y ∈ V \ A, ∃ h, h ≤ q ∧ Walk D (V \ A) z y h ∧ t < (outN D A y).card := by
  let U := V \ A
  have exits {y} (hy : y ∈ U) (low : (outN D U y).card < d) : t < (outN D A y).card := by
    have eq : outN D V y ∩ A = outN D A y := by
      ext w
      simp only [mem_inter, mem_outN]
      exact ⟨fun e => ⟨e.2, e.1.2⟩, fun e => ⟨⟨inside e.1, e.2⟩, e.1⟩⟩
    have all := degree y (sdiff_subset hy)
    have count := card_sdiff_add_card_inter (outN D V y) A
    rw [eq, ← RigidHost.outN_sdiff] at count
    dsimp [U] at low
    omega
  by_cases zlow : (outN D U z).card < d
  · exact ⟨z, start, 0, Nat.zero_le _, .refl _, exits start zlow⟩
  by_contra! none
  have small := few_far_from_deficiency (F := outN D U z) (free.mono_set sdiff_subset) ⟨z, start⟩
    order lower outN_subset (fun x hx y hy low h len path => by
      have step : Walk D U z y (h+1) := .step (mem_outN.mp hx).1 (mem_outN.mp hx).2 path
      exact (exits hy low).not_ge (none y hy (h+1) (by omega) step))
  exact zlow small

/-- The four attachments are actual arcs on one cycle. The exterior walk may
have length zero and uses at most the cutoff number of arcs. -/
theorem first_subdiagonal_excursion {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (hq : 3 ≤ q) (ne : V.Nonempty) (deg : ∀ x ∈ V, q + 1 ≤ (outN D V x).card)
    (critical : V.card ≤ q * (q + 1)) :
    ∃ c : ZMod (q+1) → ℕ, Function.Injective c ∧ (∀ i, c i ∈ V) ∧ (∀ i, D (c i) (c (i+1)) = true) ∧
      ∃ z ∈ V \ univ.image c, ∃ y ∈ V \ univ.image c, ∃ h, h ≤ q ∧ Walk D (V \ univ.image c) z y h ∧
        ∃ i j k l, i ≠ j ∧ k ≠ l ∧ D (c i) z = true ∧ D (c j) z = true ∧
          D y (c k) = true ∧ D y (c l) = true := by
  classical
  obtain ⟨c, inj, loc, steps, z, zv, outside, i, j, diff, iz, jz, _⟩ :=
    first_subdiagonal_receiver free hq ne deg critical
  let A := univ.image c
  have av : A ⊆ V := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    exact loc a
  have card : A.card = q+1 := by simp [A, card_image_of_injective _ inj, ZMod.card]
  have order := card_sdiff_add_card_eq_card av
  have start : z ∈ V \ A := mem_sdiff.mpr ⟨zv, fun h => by
    obtain ⟨a, _, eq⟩ := mem_image.mp h
    exact outside a eq.symm⟩
  obtain ⟨y, yv, h, length, path, many⟩ := reach_return_row (d := q) (t := 1) free deg av
    (by rw [Nat.mul_succ] at critical; omega)
    (fun E W live cap hf dw => (LeanCH.Results.above_diagonal_all (le_refl q) E W live dw hf).not_ge cap)
    start
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.mp many
  obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_outN.mp ha).1
  obtain ⟨l, _, rfl⟩ := mem_image.mp (mem_outN.mp hb).1
  exact ⟨c, inj, loc, steps, z, start, y, yv, h, length, path, i, j, k, l, diff,
    fun e => ab (congrArg c e), iz, jz, (mem_outN.mp ha).2, (mem_outN.mp hb).2⟩

/-- Every native cycle in the minimal-source capstone has a bounded exterior
walk joining two incoming cycle arcs to two outgoing cycle arcs. Its initial
vertex also selects a genuine successor cycle in the same source graph. The
quota hypothesis is precisely the one supplied by the capstone descent. -/
theorem source_excursion {q r : ℕ} (X : ShenMinimumOrder.Source q r) (hq : 2 ≤ q) (hr : 0 < r)
    (critical : X.V.card ≤ q * r) (lower : BypassRepair.NoHost q (r - 1))
    {M : Finset ℕ} (cycle : ShenCycleSuccessor.Cycle X.D X.V q M) :
    ∃ z ∈ X.V \ M, 2 ≤ (ShenKernelHead.parents X.D M z).card ∧
      (∃ N, ShenCycleSuccessor.Step X M N ∧ z ∈ N) ∧
      ∃ y ∈ X.V \ M, ∃ h ≤ q, Walk X.D (X.V \ M) z y h ∧ 2 ≤ (outN X.D M y).card := by
  obtain ⟨z, zv, parents⟩ := (ShenCycleSuccessor.successors X hq hr critical cycle).1
  obtain ⟨N, via, zN⟩ := ShenCycleSuccessor.via_exists X hq hr (mem_sdiff.mp zv).1
  have budget : (X.V \ M).card ≤ q*(r-1) := by
    have count := card_sdiff_add_card_eq_card cycle.sub
    rw [cycle.size] at count
    have mul : q*(r-1) + q = q*r := by
      rw [← Nat.mul_succ]
      exact congrArg (q * ·) (by omega)
    omega
  have degree : ∀ x ∈ X.V, (r-1)+1 ≤ (outN X.D X.V x).card := by
    rw [Nat.sub_add_cancel hr]
    exact X.degree
  obtain ⟨y, yv, h, length, path, heads⟩ := reach_return_row X.free degree cycle.sub budget lower zv
  exact ⟨z, zv, parents, ⟨N, ⟨cycle, z, (mem_sdiff.mp zv).1, Or.inr parents, via⟩, zN⟩,
    y, yv, h, length, path, heads⟩

/-- info: 'LeanCH.BR.FanRing.source_excursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_excursion
/-- info: 'LeanCH.BR.FanRing.first_subdiagonal_excursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_subdiagonal_excursion

end LeanCH.BR.FanRing
