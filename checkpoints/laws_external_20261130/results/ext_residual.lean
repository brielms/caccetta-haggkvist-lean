import checkpoints.laws_external_20261130.results.ext_residual_core
import checkpoints.laws_external_20261130.results.ext_residual_order_pair
import checkpoints.laws_external_20261130.results.ext_registered_terminal

namespace LeanCH.BR.ExtResidual
open Finset BRq2 BRq3 ExtMarkedPuncture ExtRowInduction

/-- The classical degree range and the order-filtered pair region. The latter
also contains every degree in the original pair region. -/
def degrees (q r : ℕ) : Finset ℕ :=
  (Icc 1 r).filter fun d => 2*d-5 ≤ q ∨ ExtResidualOrderPair.OrderPairRegion q d

theorem degrees_sound {q r : ℕ} (rq : r ≤ q) : ∀ d ∈ degrees q r, CHdegAt q d := by
  intro d hd
  obtain ⟨span,small | bank⟩ := mem_filter.mp hd
  · obtain ⟨d1,dr⟩ := mem_Icc.mp span
    by_cases one : d=1
    · rw [one]; exact base_one
    exact ExtCapstoneDegree.capstone_degree (by omega) (dr.trans rq) small
  exact ExtResidualOrderPair.ch_of_order_pair_region ((mem_Icc.mp span).2.trans rq) bank

/-- A width vector surviving all joint tests at a putative first failure of
the punctured ball floor at level k+2. The single terminal slot is its greatest
possible failing width; all k+1 recorded widths are exact. -/
def Residual (q r k : ℕ) (ws : List ℕ) : Prop :=
  ExtResidualCore.Survives (degrees q r) (ExtRegisteredTerminal.registered q r) q r k ws

instance (q r k : ℕ) (ws : List ℕ) : Decidable (Residual q r k ws) := by
  unfold Residual
  infer_instance

/-- If the arithmetic residual is empty, every root reaches the full next
level. Earlier floors need only be supplied on regular graphs on V. -/
theorem level_of_no_residual {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ}
    (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r-6) (half : k + 2 ≤ q - q/2)
    (none : ∀ ws, ¬Residual q r k ws)
    (prior : ∀ F : CH.Digraph, QFree F V q → (∀ v ∈ V, (outN F V v).card=r) →
      ∀ v ∈ V, ∀ j, j<k+2 → r*j ≤ (puncture F V v j).card)
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) :
    ∀ u ∈ V, r*(k+2) ≤ (puncture D V u (k+2)).card :=
  ExtResidualCore.level_of_no_residual_with (degrees_sound rq)
    (ExtRestartClimb.withReturns_sound (ExtRegisteredTerminal.extra_sound q r))
    r2 rq strip half none prior free deg

#print axioms degrees_sound
#print axioms level_of_no_residual
end LeanCH.BR.ExtResidual
