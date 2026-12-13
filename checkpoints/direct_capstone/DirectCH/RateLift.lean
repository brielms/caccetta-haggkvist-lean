import checkpoints.direct_capstone.DirectCH.SplitRates

/-! # The common coordinate test implies every individual rate test -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}
    {W : Finset V} {p : Finset V → Finset V → ℝ} {b : V → ℝ} {a : ℝ}

def demand (i : V) (h : V → ℝ) (j : V) := if j = i then 1 else h j

theorem Slice.cone (L : Slice D U i (demand i h) a x) (hi : i ∈ U)
    (ha : 0 ≤ a) (nh : ∀ j, 0 ≤ h j) : Cone D U i h x := by
  have level : (game D 0 *ᵥ x) i = a := by simpa [demand] using L.level
  refine ⟨L.nn, ha.trans_eq level.symm, L.pivot, fun j => ?_, fun j miss => ?_⟩
  · rw [level]
    by_cases ji : j = i
    · subst j
      exact L.pivot.trans (mul_nonneg (nh _) ha)
    simpa [demand, ji, mul_comm] using L.cap j
  have ji : j ≠ i := fun e => miss (e.symm ▸ hi)
  rw [level]
  simpa [demand, ji, mul_comm] using L.fixed j miss

theorem Play.lift (L : Play D U i k p (demand i h) x) (hi : i ∈ U)
    (sh : Shares U i k p) (nh : ∀ j, 0 ≤ h j) : Lift D U i h k x := by
  refine ⟨L.toSlice.cone hi zero_le_one nh, ?_, fun A sub size => ?_⟩
  · simp [L.level, demand]
  obtain ⟨y, eq, ok⟩ := L.split A sub size
  refine ⟨y, eq, fun T ht => ?_⟩
  obtain ⟨c, br⟩ := ok T ht
  refine ⟨c.cone hi (sh.nn A sub size T ht) nh, fun j hj => ?_⟩
  have ne := (mem_erase.mp (sub hj)).1
  simp only [c.level, demand]
  simpa [demand, ne, mul_comm] using br j hj

/-- No variables are indexed by real-valued rates. The order of the
two quantifiers is important, even at block size one. -/
def Shared (D : V → V → Prop) [DecidableRel D] (U : Finset V) (i : V) (k : ℕ) : Prop :=
  ∃ p, Shares U i k p ∧ ∀ l, ∃ z, Play D U i k p (request l) z

theorem Shared.at_rate (L : Shared D U i k) (hi : i ∈ U) (nh : ∀ j, 0 ≤ h j) :
    ∃ x, Lift D U i h k x := by
  obtain ⟨p, sh, cols⟩ := L
  obtain ⟨z, good⟩ := all_rates_iff.mpr cols (demand i h)
    (fun j => by unfold demand; split; exact zero_le_one; exact nh j)
  exact ⟨z, good.lift hi sh nh⟩

theorem shared_of_core (C : Core D S) (sub : S ⊆ U) (hi : i ∈ S) (k : ℕ) :
    Shared D U i k := by
  refine ⟨atom S, atom_shares _ _ _ _, fun l => ⟨_, core_play C sub hi ?_ _⟩⟩
  intro j
  unfold request
  split <;> norm_num

end
end LeanCH.DirectCapstone.RowSplit
