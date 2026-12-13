import checkpoints.direct_capstone.DirectCH.SplitShares

/-! # Superposition of coordinate demands with the same shares -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowSplit
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {U S B : Finset V} {i : V} {h x : V → ℝ} {k : ℕ}
    {W : Finset V} {p : Finset V → Finset V → ℝ} {b : V → ℝ} {a : ℝ}

def request (l j : V) : ℝ := if l = j then 1 else 0

def combine (b : V → ℝ) (u : V → V → ℝ) := ∑ l, b l • u l

private theorem sum_request (b : V → ℝ) (a : ℝ) (j) :
    (∑ l, b l * (a * request l j)) = a * b j := by
  simp [request, mul_ite, mul_comm]

omit [DecidableEq V] in
private theorem value (M : Matrix V V ℝ) (b : V → ℝ) (u : V → V → ℝ) (j) :
    (M *ᵥ combine b u) j = ∑ l, b l * (M *ᵥ u l) j := by
  simp only [combine, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

omit [DecidableEq V] in
private theorem nonpos (M : Matrix V V ℝ) {u : V → V → ℝ}
    (nn : ∀ j, 0 ≤ b j) (j : V) (hyp : ∀ l, (M *ᵥ u l) j ≤ 0) :
    (M *ᵥ combine b u) j ≤ 0 := by
  rw [value]
  exact sum_nonpos fun l _ => mul_nonpos_of_nonneg_of_nonpos (nn l) (hyp l)

private theorem paid (M : Matrix V V ℝ) {u : V → V → ℝ} (b : V → ℝ) (j)
    (hyp : ∀ l, (M *ᵥ u l) j = a * request l j) :
    (M *ᵥ combine b u) j = a * b j := by
  simp only [value, hyp, sum_request]

theorem Slice.combine {u : V → V → ℝ}
    (C : ∀ l, Slice D U i (request l) a (u l)) (nn : ∀ j, 0 ≤ b j) :
    Slice D U i b a (RowSplit.combine b u) := by
  refine ⟨fun j => ?_, paid _ _ _ (fun l => (C l).level),
    nonpos _ nn _ (fun l => (C l).pivot), fun j => ?_,
    fun j miss => paid _ _ _ (fun l => (C l).fixed j miss)⟩
  · simp only [RowSplit.combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_nonneg fun l _ => mul_nonneg (nn l) ((C l).nn j)
  rw [value]
  exact (sum_le_sum (s := univ) fun l _ =>
    mul_le_mul_of_nonneg_left ((C l).cap j) (nn l)).trans_eq (sum_request b a j)

theorem Choice.combine {u : V → V → ℝ}
    (C : ∀ l, Choice D B W (request l) a (u l)) (nn : ∀ j, 0 ≤ b j) :
    Choice D B W b a (RowSplit.combine b u) := by
  intro j hj
  have h (l) := C l j hj
  by_cases e : j ∈ W
  · simp only [ite_eq_left e] at h ⊢
    exact ⟨paid _ _ _ fun l => (h l).1, nonpos _ nn _ fun l => (h l).2⟩
  simp only [ite_eq_right e] at h ⊢
  exact paid _ _ _ h

/-- All blocks use the same linear response, and each block uses
the same linear maps for its pieces across arbitrary demands. -/
theorem Play.combine {u : V → V → ℝ}
    (L : ∀ l, Play D U i k p (request l) (u l)) (nn : ∀ j, 0 ≤ b j) :
    Play D U i k p b (RowSplit.combine b u) := by
  refine ⟨Slice.combine (fun l => (L l).toSlice) nn, fun A sub size => ?_⟩
  choose y tot rows using fun l => (L l).split A sub size
  refine ⟨fun T => RowSplit.combine b (fun l => y l T), ?_, fun T ht =>
    ⟨Slice.combine (fun l => (rows l T ht).1) nn,
      Choice.combine (fun l => (rows l T ht).2) nn⟩⟩
  unfold RowSplit.combine
  rw [sum_comm]
  simp only [← Finset.smul_sum, tot]

/-- The right side is a finite LP in shares and column prices. -/
theorem all_rates_iff :
    (∀ r : V → ℝ, (∀ j, 0 ≤ r j) → ∃ z, Play D U i k p r z) ↔
      ∀ l, ∃ z, Play D U i k p (request l) z := by
  constructor
  · intro all l
    exact all _ fun j => by unfold request; split <;> norm_num
  intro cols r nn
  choose u hu using cols
  exact ⟨_, Play.combine hu nn⟩

end
end LeanCH.DirectCapstone.RowSplit
