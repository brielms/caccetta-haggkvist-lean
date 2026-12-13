import checkpoints.direct_capstone.DirectCH.SplitDual

/-! # A common distribution of row choices across all right hand sides -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}
    {W : Finset V} {p : Finset V → Finset V → ℝ} {b : V → ℝ} {a : ℝ}

/-- The numbers p B W distribute the mass of an assignment on B.
When B is enlarged, the old distribution must be its marginal. -/
structure Shares (U : Finset V) (i : V) (k : ℕ) (p : Finset V → Finset V → ℝ) : Prop where
  nn : ∀ B ⊆ U.erase i, B.card ≤ k → ∀ W ∈ B.powerset, 0 ≤ p B W
  total : ∀ B ⊆ U.erase i, B.card ≤ k → ∑ W ∈ B.powerset, p B W = 1
  agree : ∀ C ⊆ U.erase i, C.card ≤ k → ∀ B ⊆ C, ∀ W ∈ B.powerset,
    (∑ T ∈ C.powerset, if B ∩ T = W then p C T else 0) = p B W

/-- A piece with share a responds to a times the demand b. -/
structure Slice (D : V → V → Prop) [DecidableRel D] (U : Finset V)
    (i : V) (b : V → ℝ) (a : ℝ) (x : V → ℝ) : Prop where
  nn : ∀ j, 0 ≤ x j
  level : (game D 0 *ᵥ x) i = a * b i
  pivot : (game D 1 *ᵥ x) i ≤ 0
  cap : ∀ j, (game D 1 *ᵥ x) j ≤ a * b j
  fixed : ∀ j ∉ U, (game D 1 *ᵥ x) j = a * b j

def Choice (D : V → V → Prop) [DecidableRel D] (B W : Finset V)
    (b : V → ℝ) (a : ℝ) (x : V → ℝ) : Prop :=
  ∀ j ∈ B, if j ∈ W then
    (game D 0 *ᵥ x) j = a * b j ∧ (game D 1 *ᵥ x) j ≤ 0
  else (game D 1 *ᵥ x) j = a * b j

structure Play (D : V → V → Prop) [DecidableRel D] (U : Finset V)
    (i : V) (k : ℕ) (p : Finset V → Finset V → ℝ) (b x : V → ℝ) : Prop extends
    Slice D U i b 1 x where
  split : ∀ B ⊆ U.erase i, B.card ≤ k → ∃ y : Finset V → V → ℝ,
    ∑ W ∈ B.powerset, y W = x ∧ ∀ W ∈ B.powerset,
      Slice D U i b (p B W) (y W) ∧ Choice D B W b (p B W) (y W)

def atom (S B W : Finset V) : ℝ := if W = B ∩ S then 1 else 0

omit [Fintype V] in
theorem atom_shares (S U : Finset V) (i : V) (k : ℕ) : Shares U i k (atom S) := by
  constructor
  · intro B _ _ W _
    unfold atom
    split <;> norm_num
  · intro B _ _
    simp [atom, mem_powerset.mpr (show B ∩ S ⊆ B from inter_subset_left)]
  intro C _ _ B sub W _
  rw [sum_eq_single_of_mem (C ∩ S) (mem_powerset.mpr inter_subset_left)]
  · rw [← inter_assoc, inter_eq_left.mpr sub]
    simp [atom, eq_comm]
  intro T _ ne
  simp [atom, ne]

/-- The shares are fixed before the demand is given. -/
theorem core_play (C : Core D S) (sub : S ⊆ U) (hi : i ∈ S)
    (nh : ∀ j, 0 ≤ b j) (k : ℕ) :
    Play D U i k (atom S) b ((pick D S)⁻¹ *ᵥ b) := by
  classical
  let z := (pick D S)⁻¹ *ᵥ b
  have eq : pick D S *ᵥ z = b := C.solve _
  have ge (j) : 0 ≤ (pick D S *ᵥ z) j := by rw [eq]; exact nh j
  have left (j) (hj : j ∈ S) : (game D 0 *ᵥ z) j = b j :=
    by simpa [pick_load, hj] using congrFun eq j
  have right (j) (hj : j ∉ S) : (game D 1 *ᵥ z) j = b j :=
    by simpa [pick_load, hj] using congrFun eq j
  have c : Slice D U i b 1 z := by
    refine ⟨C.nonneg z ge, by rw [left i hi, one_mul], C.lock hi ge, fun j => ?_,
      fun j miss => by rw [one_mul, right j (fun hj => miss (sub hj))]⟩
    rw [one_mul]
    by_cases hj : j ∈ S
    · exact (C.lock hj ge).trans (nh j)
    exact (right j hj).le
  refine ⟨c, fun B _ _ => ⟨fun W => if W = B ∩ S then z else 0, ?_, fun W _ => ?_⟩⟩
  · simp [z, mem_powerset.mpr (show B ∩ S ⊆ B from inter_subset_left)]
  by_cases e : W = B ∩ S
  · subst W
    simp only [atom, ↓reduceIte]
    refine ⟨c, fun j hj => ?_⟩
    simp only [mem_inter, hj, true_and, one_mul]
    split
    next a => exact ⟨left j a, C.lock a ge⟩
    next a => exact right j a
  simp only [atom, ite_eq_right e]
  constructor
  · constructor <;> simp
  intro j _
  simp

end
end LeanCH.DirectCapstone.RowSplit
