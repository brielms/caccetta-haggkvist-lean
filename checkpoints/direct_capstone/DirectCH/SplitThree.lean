import checkpoints.direct_capstone.DirectCH.SplitDepth

/-! # Linear tests at any block size, exactness and the literal three-cycle bridge -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}
variable {n : ℕ}

/-- From any nonempty set of candidate shifted rows it is enough
to remove one. The rates can depend on both the set and the pivot. -/
def Eliminates (k : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ U : Finset V, U.Nonempty → ∃ i ∈ U, ∃ h : V → ℝ,
    (∀ j, 0 ≤ h j) ∧ ∀ x, ¬Lift D U i h k x

/-- The easy version needs just one test per vertex. -/
def AllPivots (k : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ i, ∃ h : V → ℝ, (∀ j, 0 ≤ h j) ∧ ∀ x, ¬Lift D univ i h k x

theorem AllPivots.eliminates (a : AllPivots k D) : Eliminates k D := by
  rintro U ⟨i, hi⟩
  obtain ⟨h, nn, no⟩ := a i
  exact ⟨i, hi, h, nn, fun x l => no x (l.enlarge (subset_univ U))⟩

theorem Eliminates.excludes [Nonempty V] (a : Eliminates k D) (C : Core D S) : False := by
  obtain ⟨i, hi, h, nn, no⟩ := a S C.nonempty
  obtain ⟨z, l⟩ := response C (Subset.refl S) hi nn k
  exact no z l

/-- Taking smaller blocks is a stronger sufficient test. -/
theorem Eliminates.mono {l : ℕ} (a : Eliminates k D) (le : k ≤ l) : Eliminates l D := by
  intro U ne
  obtain ⟨i, hi, h, nn, no⟩ := a U ne
  refine ⟨i, hi, h, nn, fun x L => no x ?_⟩
  exact ⟨L.toCone, L.hot, fun B sub size => L.split B sub (size.trans le)⟩

theorem through (test : RowProduct.OnPrimes (Eliminates k) n) :
    ∀ m ≤ n, ¬RowChoice.Fails m := by
  intro m le bad
  obtain ⟨U, _, _, _, size, G, _, T, C⟩ := RowChoice.minimal bad
  exact (test U (size.trans le) G C.free C.complete
    (RowProduct.strong C) (RowProduct.prime C)).excludes C

/-- At the full block size the test on completed primes is exact
through every order bound. Constant rates equal to one suffice here. -/
theorem exact_iff (n : ℕ) : RowProduct.OnPrimes (Eliminates (n - 1)) n ↔
    ∀ m ≤ n, ¬RowChoice.Fails m := by
  refine ⟨through, fun safe U _ _ _ size G _ free _ _ _ => ?_⟩
  apply AllPivots.eliminates
  intro j
  refine ⟨fun _ => 1, fun _ => zero_le_one, fun z L => ?_⟩
  have full : (univ.erase j).card ≤ n - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ]
    omega
  obtain ⟨m, le, bad⟩ := L.failure free (fun _ => one_pos) full
  exact safe m (le.trans size) bad

end
end LeanCH.DirectCapstone.RowSplit
namespace LeanCH.DirectCapstone

theorem literal_CH3_of_row_splits {G : CH.Digraph} {n r k : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowProduct.OnPrimes (RowSplit.Eliminates k) n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_row_products hn hr hloop hmin hnr
    ((RowProduct.through_iff n).mpr (RowSplit.through test))

end LeanCH.DirectCapstone
