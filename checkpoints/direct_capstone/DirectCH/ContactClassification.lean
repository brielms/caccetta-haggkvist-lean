import checkpoints.direct_capstone.DirectCH.ContactCell
import checkpoints.direct_capstone.DirectCH.ContactQuotient
import checkpoints.direct_capstone.DirectCH.ContactLift

/-! # A prime classification through order n gives interval trees through order n

The local law has no degree or normalization requirement. The interval
quotient forces equal fiber masses, and internal expansion lets us
repeat the argument in each fiber at its original scale.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

def Classified (n : ℕ) : Prop :=
  ∀ (U : Type u) [Fintype U] [DecidableEq U] (G : U → U → Prop) [DecidableRel G]
    (q : U → ℝ), Fintype.card U ≤ n → PrimeTie G q → TightInterval G

lemma Classified.mono {n k : ℕ} (C : Classified.{u} n) (le : k ≤ n) : Classified.{u} k :=
  fun W _ _ K _ z size => C W K z (size.trans le)

namespace Division

variable {d : ℕ} {c : V → Label d}

/-- On a cyclic quotient the lower row bounds imply that successive
predecessor windows have constant mass. The individual masses then
agree as well. -/
theorem level (Q : Division D S step c) (A : Law D p S) (hd : 0 < d) :
    ∃ m, Level D p S c m := by
  let w := massAt S p c
  let f (a : Label d) := incoming step w a
  have total : (∑ i, w i) = ∑ i ∈ S, p i := by
    unfold w
    rw [sum_massAt]
    simp
  have first (a : Label d) : f (start a) = ∑ i ∈ holes step a, w i := by
    unfold f incoming
    have same : inN step (start a) = holes step a := by
      ext i
      simp only [mem_inN, before_start hd, holes, mem_filter, mem_univ, true_and, Far, and_comm]
    rw [same]
  have last (a : Label d) : f (start (start a)) = outgoing step w a := by
    unfold f incoming outgoing
    rw [show inN step (start (start a)) = outN step a by
      ext i; rw [mem_inN, mem_outN, before_twice hd]]
  have sum (a : Label d) : f a + f (start (start a)) + f (start a) + w a = ∑ i ∈ S, p i := by
    rw [last, first, ← total]
    exact mass Q.free w a
  have mono (a : Label d) : f (start a) ≤ f a := by
    have h : (∑ i ∈ S, p i) ≤ w a + f (start (start a)) + 2 * f a := by
      rw [last]
      exact Q.lower A a
    linarith only [h, sum a]
  have eq := IntervalOn.window_constant hd f mono
  refine ⟨w 0, hd, A.pos, Q.positive A 0, fun a => ?_, Q.join⟩
  change w a = w 0
  linarith only [sum a, sum 0, eq a 0, eq (start a) (start 0),
    eq (start (start a)) (start (start 0))]

end Division

theorem Law.level (A : Law D p S) (many : 2 ≤ S.card) (C : Classified.{u} S.card) :
    ∃ (d : ℕ) (c : V → Label d) (m : ℝ), Level D p S c m := by
  obtain ⟨I, _, _, K, _, h, Q, prime⟩ := A.divide many
  obtain ⟨z, P⟩ := Q.prime_tie A prime
  obtain ⟨d, hd, f, graph⟩ := C I K z Q.card_le P
  have J : Division D S step (f ∘ h) := by
    refine ⟨?_, Interval.free d, fun a => ?_, fun i hi j hj ne => ?_⟩
    · rw [Fintype.card_fin]
      omega
    · obtain ⟨i, hi, eq⟩ := Q.onto (f.symm a)
      exact ⟨i, hi, by simp [eq]⟩
    exact (Q.join _ hi _ hj (fun e => ne (congrArg f e))).trans (graph _ _)
  exact ⟨d, f ∘ h, J.level A hd⟩

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
theorem Level.smaller {d : ℕ} {c : V → Label d} {m} (L : Level D p S c m) (a) :
    cell S c a ⊂ S := by
  obtain ⟨i, hi, eq⟩ := L.nonempty (start a)
  refine ⟨filter_subset _ _, fun sub => ?_⟩
  exact distinct (Interval.free d) (start_step L.hd a) (eq.symm.trans (mem_filter.mp (sub hi)).2)

theorem Law.tree (A : Law D p S) (ne : S.Nonempty) (C : Classified.{u} S.card) :
    Tree D p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases one : S.card = 1
    · obtain ⟨i, eq⟩ := card_eq_one.mp one
      exact eq.symm ▸ Tree.one i
    obtain ⟨d, c, m, L⟩ := A.level (by have := card_pos.mpr ne; omega) C
    refine Tree.node L fun a => ih _ (L.smaller a) (A.cell_law L a) ?_
      (C.mono (card_le_card (L.smaller a).1))
    obtain ⟨i, hi, eq⟩ := L.nonempty a
    exact ⟨i, mem_filter.mpr ⟨hi, eq⟩⟩

theorem reverse_law (C : Coupled D p w) : Law (revAdj D) w (active w) := by
  have Z := root C
  refine ⟨isQFree_revAdj C.free, Z.pos, fun i _ => ?_, ?_⟩
  · have same : missing (revAdj D) (active w) i = missing D (active w) i := by
      ext j
      simp only [mem_missing, revAdj, and_comm]
    rw [same]
    exact Z.balance i (mem_univ i)
  intro i _ B sub
  have pay := C.expand i B fun _ h => mem_inN.mpr (mem_parents.mp (sub h)).2
  refine pay.trans_eq (sum_subset inter_subset_right fun j hj miss => ?_).symm
  exact le_antisymm (le_of_not_gt (fun h => miss (mem_inter.mpr ⟨mem_active.mpr h, hj⟩))) (C.nn j)

theorem tree_of_smaller (C : Coupled D p w) (cl : Classified.{u} (active w).card) :
    Tree D w (active w) := by
  have ne : (active w).Nonempty := by
    by_contra no
    have zero : (∑ i, w i) = 0 := sum_eq_zero fun i _ =>
      le_antisymm (le_of_not_gt fun h => no ⟨i, mem_active.mpr h⟩) (C.nn i)
    linarith only [zero, C.unit]
  exact ((reverse_law C).tree ne cl).reverse

end
end LeanCH.DirectCapstone.Contact
