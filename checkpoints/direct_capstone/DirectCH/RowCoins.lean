import checkpoints.direct_capstone.DirectCH.RowCounter

/-! # Exact integral branch prices on the cyclic obstruction -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowTop
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

namespace Counter

def coins : V → ℕ :=
  ![162, 51, 141, 0, 147, 4, 83, 9, 162, 154, 42, 3,
    145, 67, 162, 82, 162, 4, 162, 13, 155, 121, 137, 0,
    162, 102, 140, 147, 25, 27, 0, 161, 49, 124, 162, 140,
    0, 76, 0, 162, 143, 128, 10, 148, 74, 153, 91, 162,
    162, 162, 24, 122, 110, 148, 13, 0, 111, 157, 122, 20,
    36, 0]

def rest (i : V) := 165 - coins i

def a (p : V → ℕ) (i : V) := p i + 3 * ∑ j ∈ outN arc i, p j
def b (p : V → ℕ) (i : V) := p i + 2 * (∑ j ∈ outN arc i, p j) + ∑ j ∈ inN arc i, p j

theorem coin_add : ∀ i, coins i + rest i = 165 := by decide +kernel

theorem hit : a coins 0 = (∑ j, coins j) + 4 ∧ b rest 0 = (∑ j, rest j) + 2 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem caps : ∀ i, a coins i ≤ (∑ j, coins j) + 4 ∧ b coins i ≤ (∑ j, coins j) + 4 ∧
    a rest i ≤ (∑ j, rest j) + 2 ∧ b rest i ≤ (∑ j, rest j) + 2 := by
  decide +kernel

end Counter

end
end LeanCH.DirectCapstone.RowTop
