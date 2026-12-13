import checkpoints.direct_capstone.DirectCH.ProductThree

/-! # Linear decompositions for the alternative row equalities of a first failure -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}

/-- i is a compulsory shifted row. U contains all possible shifted
rows. Its complement must use the Seymour row. The rates h are fixed
before forming the linear system. -/
structure Cone (D : V → V → Prop) [DecidableRel D] (U : Finset V)
    (i : V) (h x : V → ℝ) : Prop where
  nn : ∀ j, 0 ≤ x j
  level : 0 ≤ (game D 0 *ᵥ x) i
  pivot : (game D 1 *ᵥ x) i ≤ 0
  cap : ∀ j, (game D 1 *ᵥ x) j ≤ h j * (game D 0 *ᵥ x) i
  fixed : ∀ j ∉ U, (game D 1 *ᵥ x) j = h j * (game D 0 *ᵥ x) i

/-- W specifies the shifted rows within a block B. -/
def Branch (D : V → V → Prop) [DecidableRel D] (i : V) (h : V → ℝ)
    (B W : Finset V) (x : V → ℝ) : Prop :=
  ∀ j ∈ B, if j ∈ W then
    (game D 0 *ᵥ x) j = h j * (game D 0 *ᵥ x) i ∧ (game D 1 *ᵥ x) j ≤ 0
  else (game D 1 *ᵥ x) j = h j * (game D 0 *ᵥ x) i

/-- Different blocks are allowed different decompositions of the
same vector. Each block uses only the assignments on that block. -/
def Splits (D : V → V → Prop) [DecidableRel D] (U : Finset V)
    (i : V) (h x : V → ℝ) (B : Finset V) : Prop :=
  ∃ y : Finset V → V → ℝ, ∑ W ∈ B.powerset, y W = x ∧
    ∀ W ∈ B.powerset, Cone D U i h (y W) ∧ Branch D i h B W (y W)

structure Lift (D : V → V → Prop) [DecidableRel D] (U : Finset V)
    (i : V) (h : V → ℝ) (k : ℕ) (x : V → ℝ) : Prop extends Cone D U i h x where
  hot : 0 < (game D 0 *ᵥ x) i
  split : ∀ B ⊆ U.erase i, B.card ≤ k → Splits D U i h x B

theorem unsplit (C : Cone D U i h x) {W : Finset V} (sub : W ⊆ B)
    (rows : Branch D i h B W x) : Splits D U i h x B := by
  classical
  refine ⟨fun T => if T = W then x else 0, ?_, fun T _ => ?_⟩
  · simp [mem_powerset.mpr sub]
  by_cases eq : T = W
  · simpa [eq] using And.intro C rows
  simp only [ite_eq_right eq]
  constructor
  · constructor <;> simp
  intro j _
  simp

/-- A first failure gives the same vector for all the blocks,
for any prescribed nonnegative rates and any compulsory pivot. -/
theorem response (C : Core D S) (sub : S ⊆ U) (hi : i ∈ S)
    (nh : ∀ j, 0 ≤ h j) (k : ℕ) :
    ∃ x, Lift D U i h k x := by
  let r (j : V) := if j = i then (1 : ℝ) else h j
  let z := (pick D S)⁻¹ *ᵥ r
  have eq : pick D S *ᵥ z = r := C.solve _
  have pos (j) : 0 ≤ (pick D S *ᵥ z) j := by
    rw [eq]
    unfold r
    split
    · exact zero_le_one
    exact nh j
  have one : (game D 0 *ᵥ z) i = 1 := by simpa [pick_load, hi, r] using congrFun eq i
  have low (j) (hj : j ∉ S) : (game D 1 *ᵥ z) j = h j * (game D 0 *ᵥ z) i := by
    have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
    simpa [pick_load, hj, one, r, ne] using congrFun eq j
  have c : Cone D U i h z := by
    refine ⟨C.nonneg z pos, zero_le_one.trans_eq one.symm, C.lock hi pos, fun j => ?_,
      fun j miss => low j (fun hj => miss (sub hj))⟩
    by_cases hj : j ∈ S
    · rw [one, mul_one]
      exact (C.lock hj pos).trans (nh j)
    exact (low j hj).le
  refine ⟨z, c, one_pos.trans_eq one.symm, fun B hb _ => unsplit c
    (show B ∩ S ⊆ B from inter_subset_left) ?_⟩
  intro j hj
  have ne := (mem_erase.mp (hb hj)).1
  by_cases e : j ∈ S
  · rw [ite_eq_left (mem_inter.mpr ⟨hj, e⟩)]
    exact ⟨by simpa [pick_load, e, one, r, ne] using congrFun eq j, C.lock e pos⟩
  rw [ite_eq_right (fun a => e (mem_inter.mp a).2)]
  exact low j e

end
end LeanCH.DirectCapstone.RowSplit
