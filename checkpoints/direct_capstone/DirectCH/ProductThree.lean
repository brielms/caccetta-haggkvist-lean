import checkpoints.direct_capstone.DirectCH.ProductPrime

/-! # A semidefinite sufficient condition and exact prime test for CH at three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowProduct
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

open TiedNeighborhoods

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {n : ℕ}

/-- A strict form at zero shift suffices. Only one nonzero vector
on the unshifted cone will be needed to contradict this. -/
def Strict (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ d : V → ℝ, (∀ i, 0 ≤ d i) ∧ ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → x ≠ 0 →
    (∀ j, (game D 1 *ᵥ x) j ≤ 0) → 0 < ∑ j, d j * term D 0 x j

theorem Strict.excludes [Nonempty V] (h : Strict D) (C : Core D S) : False := by
  obtain ⟨d, nd, good⟩ := h
  obtain ⟨i, hi⟩ := C.nonempty
  let e (k : V) : ℝ := if k = i then 1 else 0
  let u := (pick D S)⁻¹ *ᵥ e
  have eq : pick D S *ᵥ u = e := C.solve _
  have nn (k) : 0 ≤ (pick D S *ᵥ u) k := by rw [eq]; unfold e; split <;> norm_num
  have nz : u ≠ 0 := by
    intro z
    have one := congrFun eq i
    simp [z, e] at one
  have cap (k) (hk : k ∉ S) : (game D 1 *ᵥ u) k = 0 := by
    have ne : k ≠ i := fun hki => hk (hki.symm ▸ hi)
    simpa [pick_load, hk, e, ne] using congrFun eq k
  have low (k) : (game D 1 *ᵥ u) k ≤ 0 := by
    by_cases hk : k ∈ S
    · exact C.lock hk nn
    exact (cap k hk).le
  apply (good u (C.nonneg u nn) nz low).not_ge
  apply sum_nonpos
  intro j _
  apply mul_nonpos_of_nonneg_of_nonpos (nd j)
  simp only [term, slack, zero_mul, zero_sub, neg_mul_neg]
  by_cases hj : j ∈ S
  · have pos : 0 ≤ (game D 0 *ᵥ u) j := by simpa [pick_load, hj] using nn j
    exact mul_nonpos_of_nonpos_of_nonneg (low j) pos
  simp [cap j hj]

def OnPrimes (P : ∀ {U : Type} [Fintype U] [DecidableEq U],
    (G : U → U → Prop) → [DecidableRel G] → Prop) (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G], IsQFree G 3 → ShortReturnComplete G 3 →
      StronglyConnected G → Prime G → P G

theorem prime_iff (n : ℕ) : OnPrimes Test n ↔ ∀ m ≤ n, ¬RowChoice.Fails m := by
  constructor
  · intro test m le failure
    obtain ⟨U, _, _, _, size, G, _, T, C⟩ := RowChoice.minimal failure
    exact (test U (size.trans le) G C.free C.complete (strong C) (prime C)).excludes C
  intro safe U _ _ _ size G _ free sat _ _
  exact (through_iff n).mpr safe U size G free sat

def Route (D : V → V → Prop) [DecidableRel D] : Prop :=
  Certificate D ∨ Strict D

theorem route (test : OnPrimes Route n) : SwitchThrough n := by
  intro U _ _ _ le G _ T C
  rcases test U le G C.free C.complete (strong C) (prime C) with h | h
  · exact (h.test.excludes C).elim
  exact (h.excludes C).elim

end
end LeanCH.DirectCapstone.RowProduct
namespace LeanCH.DirectCapstone

theorem literal_CH3_of_product_certificates {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowProduct.OnPrimes RowProduct.Route n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  literal_CH3_of_row_switch hn hr hloop hmin hnr (RowProduct.route test)

end LeanCH.DirectCapstone
