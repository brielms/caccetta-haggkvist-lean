import checkpoints.direct_capstone.DirectCH.RateScores

/-! # Coordinate tests on all prime graphs and a literal cutoff-three consequence -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}
    {W : Finset V} {p : Finset V → Finset V → ℝ} {b : V → ℝ} {a : ℝ}
variable {n : ℕ}

/-- One finite linear system at each pivot. -/
def Uniform (k : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ i, ¬ Shared D univ i k

/-- The candidate-set version can also exploit rows already known
to use Seymour. -/
def Removes (k : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ U : Finset V, U.Nonempty → ∃ i ∈ U, ¬ Shared D U i k

theorem AllPivots.uniform (L : AllPivots k D) : Uniform k D := by
  intro j possible
  obtain ⟨r, nn, no⟩ := L j
  obtain ⟨z, lift⟩ := possible.at_rate (mem_univ _) nn
  exact no z lift

theorem Eliminates.removes (L : Eliminates k D) : Removes k D := by
  intro A ne
  obtain ⟨j, hj, r, nn, no⟩ := L A ne
  refine ⟨j, hj, fun possible => ?_⟩
  obtain ⟨z, lift⟩ := possible.at_rate hj nn
  exact no z lift

theorem Uniform.excludes [Nonempty V] (h : Uniform k D) (C : Core D S) : False := by
  obtain ⟨j, hj⟩ := C.nonempty
  exact h j (shared_of_core C (subset_univ _) hj k)

theorem Removes.excludes [Nonempty V] (h : Removes k D) (C : Core D S) : False := by
  obtain ⟨j, hj, no⟩ := h S C.nonempty
  exact no (shared_of_core C (Subset.refl _) hj k)

theorem uniform_through (test : RowProduct.OnPrimes (Uniform k) n) :
    ∀ m ≤ n, ¬RowChoice.Fails m := by
  intro m le bad
  obtain ⟨U, _, _, _, size, G, _, T, C⟩ := RowChoice.minimal bad
  exact (test U (size.trans le) G C.free C.complete
    (RowProduct.strong C) (RowProduct.prime C)).excludes C

theorem uniform_iff (n : ℕ) : RowProduct.OnPrimes (Uniform (n - 1)) n ↔
    ∀ m ≤ n, ¬RowChoice.Fails m := by
  refine ⟨uniform_through, fun safe U _ _ _ size G _ free _ _ _ j L => ?_⟩
  obtain ⟨z, good⟩ := L.at_rate (mem_univ j) (h := fun _ => 1) (fun _ => zero_le_one)
  have full : (univ.erase j).card ≤ n - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ]
    omega
  obtain ⟨m, le, bad⟩ := good.failure free (fun _ => one_pos) full
  exact safe m (le.trans size) bad

theorem rate_switch
    (test : RowProduct.OnPrimes
      (fun G _ => Uniform k G ∨ Removes k G ∨ RowProduct.Route G) n) :
    SwitchThrough n := by
  intro V _ _ _ size G _ T C
  rcases test V size G C.free C.complete (RowProduct.strong C)
    (RowProduct.prime C) with a | b | c | d
  · exact (a.excludes C).elim
  · exact (b.excludes C).elim
  · exact (c.test.excludes C).elim
  exact (d.excludes C).elim

end
end LeanCH.DirectCapstone.RowSplit
namespace LeanCH.DirectCapstone

theorem literal_CH3_of_shared_rates {G : CH.Digraph} {n r k : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowProduct.OnPrimes
      (fun D _ => RowSplit.Uniform k D ∨ RowSplit.Removes k D ∨ RowProduct.Route D) n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_row_switch hn hr hloop hmin hnr (RowSplit.rate_switch test)

end LeanCH.DirectCapstone
