import checkpoints.compromise_generic_20261201.cg_PairedReplay

namespace CH.CompromiseGeneric.Paired
open Finset CH.CompromiseSeven MaxRoot
open Tagged (Frame)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y a : V}

/-- Only the two endpoints of the arc need be zero-return maxima. -/
theorem LocalMax.interval (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (good : Good A s a) :
    let t := (outN A y∩outN A a).card
    3*(s.d-s.z)<t ∧ t+3*(s.d-s.z)<s.d := by
  have K := H.at_maximum good
  have ranks := arc_rank_bounds H.reg H.small edge (H.neut ▸ narrow)
  dsimp only at ranks ⊢
  have sizes := H.paired_sizes narrow edge good
  dsimp only at sizes
  have clear : unmarked A y=neutral A y := by simp [unmarked,H.clear]
  have hit := row_hits_neutral H.loop H.reg.digon H.reg.triangle s.d H.reg.degree y ((mem_outN ..).mpr edge)
  have upper := ranks.2.1 (clear ▸ hit)
  rw [H.clear,inter_empty,card_empty,K.neut,inter_comm (outN A a) (outN A y)] at upper
  omega

/-- A certificate on each possible overlap bounds the number of zero-return
maxima, even if other maximum vertices have positive returns. -/
theorem zero_packing {k : ℕ} (S : Finset V) (localData : ∀ u∈S, LocalMax A s u)
    (narrow : s.z<s.d) (room : 5≤s.pop) (order : Fintype.card V<(k+1)*(s.d+1))
    (proofs : ∀ t, 3*(s.d-s.z)<t → t+3*(s.d-s.z)<s.d → Certificate s t) : S.card≤k := by
  have ind (u : V) (hu : u∈S) (v : V) (hv : v∈S) : ¬A u v := by
    intro e
    have U := localData u hu
    have W := localData v hv
    have good : Good A s v := ⟨W.full,W.clear⟩
    have ranks := U.interval narrow e good
    exact excludes U narrow e good room (proofs _ ranks.1 ranks.2)
  have bound := independent_return_bound (r:=0) S ind
    (fun u hu => ((localData u hu).reg.degree u).ge)
    (fun u hu => by rw [(localData u hu).clear]; simp) order
  simpa using bound

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.zero_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.zero_packing
