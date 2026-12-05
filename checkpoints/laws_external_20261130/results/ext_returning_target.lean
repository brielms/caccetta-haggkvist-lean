import checkpoints.laws_external_20261130.results.ext_l1_tail_forest
import checkpoints.laws_external_20261130.results.ext_cycle_excursion

namespace LeanCH.BR.ExtReturningTarget
open Finset BRq2 BRq3 ClaudeLawS6 ExtMarkedPuncture ExtTightDipAndWindow

/-- The width of the penultimate shell may be narrow, flat or arbitrarily wide.
The parameter E specifies the actual cumulative order of that shell. -/
theorem core_at_endpoint {D : CH.Digraph} {V : Finset ℕ} {u q r k E d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (clock : k + 2 ≤ q) (d1 : 1 ≤ d) (dr : d ≤ r)
    (ch : ExtRowInduction.CHdegAt q d) (ne : (puncture D V u k).Nonempty)
    (prior : k * r ≤ (puncture D V u k).card)
    (total : (puncture D V u (k + 1)).card = (k + 1) * r + E)
    (floor : r + E ≤ d * (E + d)) (bill : k * r + d*(E + d) ≤ q * d) :
    (Tl D V (bfs D V u) (k+1)).card < (bfs D V u (k+1)).card := by
  classical
  let U := puncture D V u k
  let N := bfs D V u (k+1)
  have dis : Disjoint U N := by
    apply disjoint_left.mpr
    intro x xu xn
    obtain ⟨i,im,xi⟩ := mem_biUnion.mp xu
    exact disjoint_left.mp (bfs_disj i (k+1) (by have := (mem_Icc.mp im).2; omega)) xi xn
  rw [puncture_succ,card_union_of_disjoint dis,Nat.add_mul,one_mul] at total
  change U.card+N.card=k*r+r+E at total
  change k*r ≤ U.card at prior
  change (Tl D V (bfs D V u) (k+1)).card < N.card
  by_contra! full
  by_cases tiny : N.card+d ≤ r
  · have minD (x : ℕ) (xu : x ∈ U) : d ≤ (outN D U x).card := by
      obtain ⟨i,_,xi⟩ := mem_biUnion.mp xu
      have sub : outN D V x ⊆ outN D U x ∪ N := by
        intro y yo
        have loc := puncture_step free hu (by omega : k+1 ≤ q) xu yo
        rw [puncture_succ] at loc
        rcases mem_union.mp loc with yu | yn
        · exact mem_union_left _ (mem_outN.mpr ⟨yu,(mem_outN.mp yo).2⟩)
        exact mem_union_right _ yn
      have pay := (degree x (bfs_sub hu i xi)).trans ((card_le_card sub).trans (card_union_le _ _))
      omega
    have uv : U ⊆ V := by intro x xu; obtain ⟨i,_,xi⟩ := mem_biUnion.mp xu; exact bfs_sub hu i xi
    have := ch D U ne minD (free.mono_set uv)
    omega
  let t := U.card-k*r
  let s := N.card+d-r
  have paid : t+s=E+d := by dsimp [t,s]; omega
  have bank : t+k*r=U.card := by dsimp [t]; omega
  have dc := Nat.mul_le_mul_right t d1
  have demand := ExtL1TailForest.bfs_tail_order (s := s) free hu degree clock d1 (by dsimp [s]; omega)
    (by dsimp [s]; omega) (by change N.card+d ≤ r+s; dsimp [s]; omega) ch
  change q*d+1 ≤ U.card+s*d at demand
  rw [←paid,Nat.mul_add] at bill
  nlinarith

/-- TARGET-A at the endpoint follows under the same count-only test; earlier
excess signs and the number of returns are unrestricted. -/
theorem target_at_endpoint {D : CH.Digraph} {V : Finset ℕ} {u q r k E d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (clock : k + 2 ≤ q) (d1 : 1 ≤ d) (dr : d ≤ r)
    (ch : ExtRowInduction.CHdegAt q d) (ne : (puncture D V u k).Nonempty)
    (prior : k * r ≤ (puncture D V u k).card)
    (total : (puncture D V u (k + 1)).card = (k + 1) * r + E)
    (floor : r + E ≤ d * (E + d)) (bill : k * r + d*(E + d) ≤ q * d) :
    min r (q-E) ≤ (bfs D V u (k+2)).card := by
  by_contra! bad
  have core := core_at_endpoint free hu degree clock d1 dr ch ne prior total floor bill
  have bound := ExtCycleExcursion.proper_core_pays free hu degree rq
    (k := k+1) (show (bfs D V u (k+2)).card < r from lt_of_lt_of_le bad (min_le_left _ _)) core
  change q+r+_ ≤ (bfs D V u (k+1)).card+(bfs D V u (k+2)).card at bound
  have demand := lt_of_lt_of_le bad (min_le_right _ _)
  rw [puncture_card,sum_Icc_succ_top (by omega),←puncture_card,Nat.add_mul,one_mul] at total
  omega

#print axioms core_at_endpoint
#print axioms target_at_endpoint
end LeanCH.BR.ExtReturningTarget
