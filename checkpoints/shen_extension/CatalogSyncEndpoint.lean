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

end
end LeanCH.Fisher.CatalogEndpoint
