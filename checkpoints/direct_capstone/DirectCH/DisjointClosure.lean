import checkpoints.direct_capstone.DirectCH.PairPrices
import checkpoints.direct_capstone.DirectCH.SmallContacts
import checkpoints.direct_capstone.DirectCH.ExteriorBeyond

/-! # Excluding two disjoint shortest cycles at twice the girth -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset CycleContacts
noncomputable section

variable {q m : ℕ}

namespace PurePSDCriticalObstruction

variable (P : PurePSDCriticalObstruction q m)

/-- Every two shortest cycles intersect, including at cutoffs 3 and 4. -/
theorem no_disjoint_cycles (hm : m = 2 * q + 2)
    (A B : Fin (q + 1) → Fin m) (ha : Ring P.adj A) (hb : Ring P.adj B)
    (apart : ∀ i j, A i ≠ B j) : False := by
  by_cases hq : 5 ≤ q
  · exact P.no_disjoint_large hq hm A B ha hb apart
  have hs : q = 3 ∨ q = 4 := by have := P.hq; omega
  refine P.no_pair_of_price_rule hm ?_ A B ha hb apart
  intro R _ _ inc p h last tot
  exact Pattern.small_prices hs h last inc.inL inc.inM tot

/-- Minimum outdegree two forces exactly the two cycles just excluded. -/
theorem singleton_at_two_cycles (hm : m = 2 * q + 2) :
    let _ := P.decAdj
    ∃ v, (outN P.adj v).card = 1 := by
  let _ := P.decAdj
  dsimp only
  by_contra! none
  have ho i : 2 ≤ (outN P.adj i).card := by
    have h := card_pos.mpr (P.outN_nonempty i)
    have := none i
    omega
  obtain ⟨A, B, ha, hb, h⟩ := P.disjoint_cycles_of_no_singletons hm ho
  exact P.no_disjoint_cycles hm A B ha hb h

end PurePSDCriticalObstruction

/-- The fractional inequality at order 2q + 2 if either minimum degree is
at least two or the graph contains two disjoint cycles of length q + 1.
The original graph need not be maximal or have incomparable neighborhoods. -/
theorem frac_at_two_cycles (hq : 3 ≤ q) (hm : m = 2 * q + 2)
    {D : Fin m → Fin m → Prop} [DecidableRel D] (hf : IsQFree D q)
    (shape : (∀ v, 2 ≤ (outN D v).card) ∨ (∀ v, 2 ≤ (inN D v).card) ∨
      ∃ A B : Fin (q + 1) → Fin m, Ring D A ∧ Ring D B ∧ ∀ i j, A i ≠ B j) :
    ∀ A ∈ matBox D, ∀ x ∈ simplex m, 0 ≤ mSubMatForm A q x := by
  intro T hT x hx
  by_contra! hneg
  obtain ⟨P, sub⟩ := maximal_core_extending hq (by omega : q < m)
    (fun k hk hkm => mSubFracCopos_le_twice_add_one hq hk (by omega)) hf hT hx hneg
  let _ := P.decAdj
  let _ := P.rev.decAdj
  rcases shape with out | inc | ⟨A, B, ha, hb, apart⟩
  · obtain ⟨v, hv⟩ := P.singleton_at_two_cycles hm
    have le : outN D v ⊆ outN P.adj v :=
      fun _ h => mem_outN.mpr (sub _ _ (mem_outN.mp h))
    exact absurd ((out v).trans (card_le_card le)) (by omega)
  · obtain ⟨v, hv⟩ := P.rev.singleton_at_two_cycles hm
    have le : inN D v ⊆ outN P.rev.adj v :=
      fun _ h => mem_outN.mpr (sub _ _ (mem_inN.mp h))
    exact absurd ((inc v).trans (card_le_card le)) (by omega)
  exact P.no_disjoint_cycles hm A B (fun i => sub _ _ (ha i)) (fun i => sub _ _ (hb i)) apart

end
end LeanCH.DirectCapstone
