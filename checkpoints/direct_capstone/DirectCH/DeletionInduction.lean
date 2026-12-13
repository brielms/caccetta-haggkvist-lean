import checkpoints.direct_capstone.DirectCH.DeletionCriterion

/-! # The principal determinant test at each order -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open Rectify

/-- Only completed graphs of order at least two are tested. Choose
any one family. Whether some principal determinant is nonpositive
does not depend on which family was picked. -/
def Through (q n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V → Fintype.card V < n →
    ∀ (D : V → V → Prop) [DecidableRel D], IsQFree D q → ShortReturnComplete D q →
      ∀ Q, Cards D q Q → ∃ S, (masked (errors D q Q) S).det ≤ 0

/-- A construction may pick a convenient family once the prices
on smaller graphs are available. -/
def Step (q n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V → Fintype.card V < n →
    ∀ (D : V → V → Prop) [DecidableRel D], IsQFree D q → ShortReturnComplete D q →
      Below q (Fintype.card V) → ∃ Q, Cards D q Q ∧ ∃ S, (masked (errors D q Q) S).det ≤ 0

variable {q n : ℕ}

theorem Through.step (h : Through q n) : Step q n := by
  intro V _ _ many lt D _ hf sat low
  obtain ⟨Q, P⟩ := exists_cards low hf many
  exact ⟨Q, P, h V many lt D hf sat Q P⟩

theorem Step.below (hq : 1 ≤ q) (h : Step q n) : Below q n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ card D hf
    by_contra bad
    have prior : Below q (Fintype.card V) :=
      ih _ card (fun W _ _ lo lt => h W lo (lt.trans card))
    have many : 2 ≤ Fintype.card V := by
      by_contra! small
      let _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let i := Classical.arbitrary V
      obtain ⟨x, pos, strict⟩ := first prior hf bad
      have empty : outN D i = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        exact isQFree_irrefl hq hf i (by simpa only [Subsingleton.elim j i] using mem_outN.mp hj)
      have high := strict i
      rw [empty, sum_empty, mul_zero, add_zero] at high
      exact high.not_ge (single_le_sum (f := x) (fun j _ => (pos j).le) (mem_univ i))
    obtain ⟨G, sub, free, sat⟩ := exists_shortReturnComplete D hf
    obtain ⟨Q, P, S, sign⟩ := h V many card G free sat prior
    obtain ⟨p, nn, one, pay⟩ := P.of_minor S sign
    exact bad ⟨p, nn, one, fun A B ne edge =>
      pay A B ne (fun i hi j hj => sub _ _ (edge i hi j hj))⟩

theorem through_iff (hq : 1 ≤ q) (n : ℕ) : Through q n ↔ Below q n := by
  refine ⟨fun h => h.step.below hq, ?_⟩
  intro low V _ _ many lt D _ hf _ Q P
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact P.iff_minor.mp (low V lt D hf)

end
end LeanCH.DirectCapstone.DeletionFrame

namespace LeanCH.DirectCapstone
open DeletionFrame

theorem literal_CH_iff_deletion_minors :
    CH.CaccettaHaggkvistConjecture ↔ ∀ q ≥ 3, ∀ n, Through q n := by
  rw [literal_CH_iff_rectangles]
  exact forall_congr' fun q => forall_congr' fun hq =>
    forall_congr' fun n => (through_iff (by omega : 1 ≤ q) n).symm

theorem literal_CH3_of_deletion_minors {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : Step 3 (n + 1)) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_path_payment hn hr hloop hmin hnr
  intro m hm le D _ F _
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨w, pos, strict⟩ := F.strict
  exact ((Rectify.below_iff _ _).mp (test.below (by decide)) m (by omega)
    (by simpa using UnitLoads.shiftFailure F.free w pos strict)).elim

end LeanCH.DirectCapstone
