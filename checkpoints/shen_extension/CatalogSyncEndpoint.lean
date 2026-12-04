import checkpoints.fisher_ssnc.EndpointArithmetic
import checkpoints.shen_extension.CatalogRuleRegistration

namespace LeanCH.Fisher.CatalogEndpoint
open Finset
open scoped Matrix
open Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev kernel (q : ℕ) (A : V → V → Prop) :=
  let M := qCostMatrix q A
  endpointKernel M (fun a => ∑ b, M⁻¹ a b) (fun b => ∑ a, M⁻¹ a b)

/-- A proper-row certificate fixes the matrix and its actual inverse row before matching a child. -/
theorem child_slack {q : ℕ} {A : V → V → Prop} {i : V} {S : Finset V} (hq : 2 ≤ q)
    (proper : Growth.ProperEndpointRows A (q : ℝ) (kernel q A i)) (ne : S.Nonempty) (avoid : i ∉ S) :
    ∃ v ∈ S, (((S.card : ZMod q)-1).val : ℝ) ≤ ((qCostIntegral q A).det : ℝ)^2 *
      (Growth.mass (kernel q A i) S - kernel q A i v - (q : ℝ)*Growth.mass (kernel q A i) (S.filter (A v))) :=
  endpoint_quantized_child q hq A i S ne avoid proper

theorem strict_child {q : ℕ} {A : V → V → Prop} {i : V} {S : Finset V} (hq : 2 ≤ q)
    (proper : Growth.ProperEndpointRows A (q : ℝ) (kernel q A i)) (ne : S.Nonempty) (avoid : i ∉ S)
    (card : (S.card : ZMod q) ≠ 1) :
    ∃ v ∈ S, kernel q A i v + (q : ℝ)*Growth.mass (kernel q A i) (S.filter (A v)) < Growth.mass (kernel q A i) S :=
  endpoint_strict_child q hq A i S ne avoid card proper

ch_catalog_forward child_slack [proper, hq, ne, avoid]
ch_catalog_forward strict_child [proper, hq, ne, avoid, card]

/-- Only an existing endpoint row supplies its adjacency, modulus and row index. -/
theorem row_residues {q : ℕ} {A : V → V → Prop} {i : V}
    (_proper : Growth.ProperEndpointRows A (q : ℝ) (kernel q A i)) :
    ∀ j, (kernelNumerator (qCostIntegral q A) i j : ZMod q) =
      (1-(Fintype.card V : ZMod q))*(1 : Matrix V V (ZMod q)) i j + 1 :=
  kernelNumerator_mod q A i

theorem row_nonzero {q : ℕ} {A : V → V → Prop} {i j : V}
    (_proper : Growth.ProperEndpointRows A (q : ℝ) (kernel q A i)) (hq : 2 ≤ q)
    (different : i ≠ j ∨ (Fintype.card V : ZMod q) ≠ 2) : kernel q A i j ≠ 0 :=
  q_endpointKernel_ne_zero q hq A i j different

theorem child_residue {q : ℕ} {A : V → V → Prop} {i v : V} {S : Finset V}
    (_proper : Growth.ProperEndpointRows A (q : ℝ) (kernel q A i)) (avoid : i ∉ S) (hv : v ∈ S) :
    let K := kernelNumerator (qCostIntegral q A)
    (((∑ j ∈ S, K i j) - K i v - (q : ℤ) * (∑ j ∈ S.filter (A v), K i j) : ℤ) : ZMod q) =
      (S.card : ZMod q)-1 :=
  kernel_child_slack_mod q A i S avoid v hv

theorem cost_mod {q : ℕ} {A : V → V → Prop} (_free : Growth.ShortFree A q) :
    (qCostIntegral q A).map (fun z => (z : ZMod q)) = 1 := qCostIntegral_mod q A

theorem cost_nonsingular {q : ℕ} {A : V → V → Prop} (_free : Growth.ShortFree A q) (hq : 2 ≤ q) :
    (qCostMatrix q A).det ≠ 0 := qCostMatrix_det_ne_zero q hq A

theorem integral_nonsingular {q : ℕ} {A : V → V → Prop} (nz : (qCostMatrix q A).det ≠ 0) :
    (qCostIntegral q A).det ≠ 0 := by
  intro h
  apply nz
  rw [qCostMatrix, ← Int.cast_det, h, Int.cast_zero]

theorem cost_at_equalizer {q : ℕ} {A : V → V → Prop} {p : V → ℝ} {c : ℝ} (eq : Equalized (qLoad q A) p c) :
    ∀ i, 0 < p i → (qCostMatrix q A).mulVec p i = c := fun i pos => (qCostMatrix_apply q A p i).trans (eq i pos)

theorem cost_columns {q : ℕ} {A : V → V → Prop} {p : V → ℝ} {c : ℝ} (_eq : Equalized (qLoad q A) p c) :
    ∀ i, BR.FiniteDual.col (qCostMatrix q A) p i = p i + (q : ℝ)*weight p (A i) := qCostMatrix_col q A p

ch_catalog_forward cost_mod [_free]
ch_catalog_forward cost_nonsingular [_free, hq]
ch_catalog_forward integral_nonsingular [nz]
ch_catalog_forward cost_at_equalizer [eq]
ch_catalog_forward cost_columns [_eq]

ch_catalog_forward row_residues [_proper]
ch_catalog_forward row_nonzero [_proper, hq, different]
ch_catalog_forward child_residue [_proper, avoid, hv]
ch_catalog_forward LeanCH.Fisher.endpointKernel_scaled [nz]

end
end LeanCH.Fisher.CatalogEndpoint
