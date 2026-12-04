import checkpoints.fisher_ssnc.EndpointInverse
import checkpoints.gate6.InverseSignCofactor
import checkpoints.gate6.LabelledEqualizer
import checkpoints.shen_extension.CHForwardCatalog
import checkpoints.shen_extension.OmittedCycleProgress
import LeanCH.BR.BRWeightedInverseComparison

namespace LeanCH.GateSixReplay

open Matrix BR BR.WeightedSD BR.FiniteCutInverse LabelledEqualizer
open scoped Matrix

/-- Fisher's incoming matrix is the transpose of the actual outgoing carrier matrix. -/
theorem incoming_eq_transpose (q : ℕ) (D : CH.Digraph) (V : Finset ℕ) :
    Fisher.qCostMatrix q (fun a b : V => D a b = true) = (realMatrix q D V).transpose := by
  ext i j
  rw [Matrix.transpose_apply, realMatrix_entry]
  by_cases h : i = j
  · subst j
    by_cases e : D i i = true <;>
      simp [Fisher.qCostMatrix, Fisher.qCostIntegral, e]
  · have h' := Ne.symm h
    by_cases e : D j i = true <;>
      simp [Fisher.qCostMatrix, Fisher.qCostIntegral, h, h', e]

/-- The labelled outgoing inverse of the excess and Fisher's uncentered
incoming inverse differ by the rank-one term with the column price first. -/
theorem incoming_inverse_labelled {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    {H : Matrix V V ℝ} {p x : ℕ → ℚ} {c : ℚ} (cutoff : 2 ≤ q)
    (inv : CommonInverse (realMatrix q D V) H)
    (unit : mass V p = 1) (high : 1 < c)
    (rows : ∀ i ∈ V, row q D V x i = c) (cols : ∀ i ∈ V, col q D V p i = c) :
    ∀ i j : V, H j i = (Fisher.qCostMatrix q (fun a b : V => D a b = true))⁻¹ i j +
      (p i : ℝ) * (x j : ℝ) / ((c : ℝ) * ((c : ℝ) - 1)) := by
  classical
  let L := Fisher.qCostMatrix q (fun a b : V => D a b = true)
  have hu : IsUnit L := L.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (Fisher.qCostMatrix_det_ne_zero q cutoff _))
  have hr : L *ᵥ (fun i : V => (p i : ℝ)) = fun _ => (c : ℝ) := by
    rw [show L = (realMatrix q D V).transpose from incoming_eq_transpose q D V, Matrix.mulVec_transpose]
    exact funext (realMatrix_rational_columns p c cols)
  have hl : (fun i : V => (x i : ℝ)) ᵥ* L = fun _ => (c : ℝ) := by
    rw [show L = (realMatrix q D V).transpose from incoming_eq_transpose q D V, Matrix.vecMul_transpose]
    exact funext (realMatrix_rational_rows x c rows)
  have centered : (L - onePayoff V)⁻¹ = H.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [show L = (realMatrix q D V).transpose from incoming_eq_transpose q D V, ← realMatrix_reverse]
    exact (commonInverse_reverse inv).right
  intro i j
  have entry := shifted_inverse_entry L hu (fun k : V => (p k : ℝ)) (fun k : V => (x k : ℝ))
    (c : ℝ) (by exact_mod_cast high) (real_mass_of_rational_probability p unit) hr hl i j
  rw [centered] at entry
  exact entry

/-- An arc charged in the outgoing inverse gives a labelled lower bound
on the incoming payoff inverse at that same arc. -/
theorem incoming_changed_arc_bound {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    {H : Matrix V V ℝ} {p x : ℕ → ℚ} {c : ℚ} (cutoff : 2 ≤ q)
    (inv : CommonInverse (realMatrix q D V) H) (unit : mass V p = 1) (high : 1 < c)
    (rows : ∀ i ∈ V, row q D V x i = c) (cols : ∀ i ∈ V, col q D V p i = c)
    (a b : V) (charge : 1 ≤ (q : ℝ) * H b a) :
    1 / (q : ℝ) - (p a : ℝ) * (x b : ℝ) / ((c : ℝ) * ((c : ℝ) - 1)) ≤
      (Fisher.qCostMatrix q (fun i j : V => D i j = true))⁻¹ a b := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h : 1 / (q : ℝ) ≤ H b a := (div_le_iff₀ hq).mpr (by rwa [mul_comm])
  rw [incoming_inverse_labelled cutoff inv unit high rows cols a b] at h
  linarith

/-- Transport the changed-arc inequality through the flat state used at an
actual attachment of the recursive capstone. -/
theorem flat_changed_arc_bound {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    {H : Matrix V V ℝ} {p x : ℕ → ℚ} {c : ℚ} (cutoff : 2 ≤ q)
    (inv : CommonInverse (realMatrix q D V) H) (flat : Closure.OmittedCycleProgress.Flat q D V x p c)
    (a b : V) (charge : 1 ≤ (q : ℝ) * H b a) :
    1 / (q : ℝ) - (p a : ℝ) * (x b : ℝ) / ((c : ℝ) * ((c : ℝ) - 1)) ≤
      (Fisher.qCostMatrix q (fun i j : V => D i j = true))⁻¹ a b := by
  obtain ⟨high, _, _, _, unit, rows, cols⟩ := flat
  exact incoming_changed_arc_bound cutoff inv unit high rows cols a b charge

/-- Every off-diagonal charge of the particular inverse already carried by
a replay state is positive. -/
theorem common_inverse_off_diagonal {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    {H : Matrix V V ℝ} (cutoff : 2 ≤ q) (inv : CommonInverse (realMatrix q D V) H) :
    ∀ i j : V, i ≠ j → 0 < H i j := by
  classical
  let A := adjacencyMatrix D V
  let K := (Int.castRingHom ℝ).mapMatrix (InverseSignCofactor.signMatrix q A)
  have k_eq : K = excess (realMatrix q D V) := by
    ext i j
    change (((1 : Matrix V V ℤ) i j + (q : ℤ) * A i j - 1 : ℤ) : ℝ) = realMatrix q D V i j - 1
    rw [realMatrix_entry]
    by_cases e : D i j = true <;> by_cases h : i = j <;> simp [A, adjacencyMatrix, Matrix.one_apply, e, h]
  have prod : K * H = 1 := by rw [k_eq]; exact inv.right
  have hu : IsUnit K := K.isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_of_right_inverse prod)
  have eq := Matrix.inv_eq_right_inv prod
  intro i j hij
  rw [← eq]
  apply InverseSignCofactor.inverse_offDiag_pos q cutoff A hu _ hij
  rw [eq]
  exact inv.nonneg

attribute [aesop safe forward (immediate := [cutoff, inv, unit, high, rows, cols])
  (rule_sets := [CHGraphFamilies])] incoming_inverse_labelled
attribute [aesop safe forward (immediate := [cutoff, inv])
  (rule_sets := [CHGraphFamilies])] common_inverse_off_diagonal

/-- info: 'LeanCH.GateSixReplay.incoming_eq_transpose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_eq_transpose

/-- info: 'LeanCH.GateSixReplay.incoming_inverse_labelled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_inverse_labelled

/-- info: 'LeanCH.GateSixReplay.incoming_changed_arc_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incoming_changed_arc_bound

/-- info: 'LeanCH.GateSixReplay.flat_changed_arc_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms flat_changed_arc_bound

/-- info: 'LeanCH.GateSixReplay.common_inverse_off_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms common_inverse_off_diagonal

end LeanCH.GateSixReplay
