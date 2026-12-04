import checkpoints.compromise_generic_20261201.cg_TagRanks
import checkpoints.compromise_generic_20261201.cg_ParentPacking

namespace LeanCH.BR.ParentPacking
open Finset BRq2 BRq3
variable {D : CH.Digraph} {U : Finset ℕ} {q d : ℕ}

/-- A forward choice of a head reached by every other head gives the sharp
order bound for every cutoff. Reverse a finite segment to apply chain packing. -/
theorem bound_of_heads (live : U.Nonempty) (free : QFree D U q) (degree : ∀ u∈U, d≤(outN D U u).card)
    (heads : ∀ u∈U, ∃ v∈outN D U u, ∀ x∈outN D U u, x=v ∨ D x v=true) : q*d<U.card := by
  classical
  obtain ⟨a,ha⟩ := live
  choose head mem dom using heads
  let next : U → U := fun u => ⟨head u u.property,(mem_outN.mp (mem u u.property)).1⟩
  let path : ℕ → U := fun i => Nat.rec (motive:=fun _ => U) ⟨a,ha⟩ (fun _ u => next u) i
  let v := fun i => (path (q-1-i)).val
  have succ_ (i : ℕ) (hi : i+1<q) : v i=head (v (i+1)) (path (q-1-(i+1))).property := by
    show (path (q-1-i)).val=_
    rw [show q-1-i=(q-1-(i+1))+1 by omega]
  have packed := selected_chain_bound free v (fun i => (path _).property)
    (fun i hi => succ_ i hi ▸ (mem_outN.mp (mem (v (i+1)) (path _).property)).2)
    (fun i => outN D U (v i)) (fun _ _ => Subset.rfl)
    (fun i hi x hx => succ_ i hi ▸ dom (v (i+1)) (path _).property x hx)
  have le := sum_le_sum (s:=range q) (fun i _ => degree (v i) (path _).property)
  simpa only [sum_const,card_range,smul_eq_mul] using le.trans_lt packed

end LeanCH.BR.ParentPacking

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

theorem tournament_sink (di : ∀ u v, A u v → ¬A v u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    (S : Finset V) (live : S.Nonempty) (full : ∀ u∈S, ∀ v∈S, v≠u → A u v ∨ A v u) :
    ∃ b∈S, ∀ x∈S, x=b ∨ A x b := by
  obtain ⟨b,hb,minimum⟩ := exists_min_image S (fun x => (outN A x∩S).card) live
  refine ⟨b,hb,fun x hx => or_iff_not_imp_left.mpr (fun xb => ?_)⟩
  rcases full b hb x hx xb with bx|xb'
  · exact False.elim ((Nat.not_lt.mpr (minimum x hx)) (rank_drop di tri (full b hb) hx bx))
  · exact xb'

/-- Three consecutive outgoing rows inside a locally tournament-like subset
pack disjointly outside the first vertex when each step chooses a terminal head. -/
theorem small_of_complete_rows (di : ∀ u v, A u v → ¬A v u) (tri : ∀ a b c, A a b → A b c → ¬A c a)
    (R : Finset V) (live : R.Nonempty)
    (complete : ∀ u∈R, ∀ x∈outN A u∩R, ∀ z∈outN A u∩R, z≠x → A x z ∨ A z x) :
    ∃ u∈R, 3*(outN A u∩R).card<R.card := by
  by_contra! heavy
  let O := fun u => outN A u∩R
  have nonempty (u : V) (hu : u∈R) : (O u).Nonempty := by
    have := heavy u hu; have := card_pos.mpr live
    apply card_pos.mp; dsimp [O]; omega
  obtain ⟨a,ha⟩ := live
  obtain ⟨b,hb,first⟩ := tournament_sink di tri (O a) (nonempty a ha) (complete a ha)
  have br := (mem_inter.mp hb).2
  have ab := (mem_outN ..).mp (mem_inter.mp hb).1
  obtain ⟨c,hc,second⟩ := tournament_sink di tri (O b) (nonempty b br) (complete b br)
  have cr := (mem_inter.mp hc).2
  have bc := (mem_outN ..).mp (mem_inter.mp hc).1
  have edge {u x : V} (h : x∈O u) : A u x := (mem_outN ..).mp (mem_inter.mp h).1
  have sep₁ : Disjoint (O a) (O b) := disjoint_left.mpr (by
    intro x xa xb
    rcases first x xa with rfl|xb'
    · exact di _ _ (edge xb) (edge xb)
    · exact di _ _ (edge xb) xb')
  have sep₂ : Disjoint (O b) (O c) := disjoint_left.mpr (by
    intro x xb xc
    rcases second x xb with rfl|xc'
    · exact di _ _ (edge xc) (edge xc)
    · exact di _ _ (edge xc) xc')
  have sep₃ : Disjoint (O a) (O c) := disjoint_left.mpr (by
    intro x xa xc
    rcases first x xa with rfl|xb
    · exact di _ _ bc (edge xc)
    · exact tri _ _ _ bc (edge xc) xb)
  have subset : O a∪O b∪O c⊆R.erase a := by
    intro x hx
    rcases mem_union.mp hx with left|right
    · rcases mem_union.mp left with ra|rb
      · exact mem_erase.mpr ⟨by rintro rfl; exact di _ _ (edge ra) (edge ra),(mem_inter.mp ra).2⟩
      · exact mem_erase.mpr ⟨by rintro rfl; exact di _ _ ab (edge rb),(mem_inter.mp rb).2⟩
    · exact mem_erase.mpr ⟨by rintro rfl; exact tri _ _ _ ab bc (edge right),(mem_inter.mp right).2⟩
  have bound := card_le_card subset
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sep₃,sep₂⟩),card_union_of_disjoint sep₁,card_erase_of_mem ha] at bound
  have h₁ := heavy a ha; have h₂ := heavy b br; have h₃ := heavy c cr
  change (O a).card+(O b).card+(O c).card≤R.card-1 at bound
  dsimp only [O] at bound; have := card_pos.mpr ⟨a,ha⟩; omega

/-- Every nonempty subset of the maximum-indegree class passes the triangle
small-set test directly from shared heads, even if it is larger than the degree. -/
theorem Context.small_on_maxima (H : Context A s y) (narrow : s.z<s.d) (R : Finset V) (live : R.Nonempty)
    (high : ∀ u∈R, (inN A u).card=s.h) : ∃ u∈R, 3*(outN A u∩R).card<R.card := by
  apply small_of_complete_rows H.reg.digon H.reg.triangle R live
  intro u hu x hx z hz diff
  obtain ⟨row,rich⟩ := mem_inter.mp hx
  have overlap := row_overlap H.reg row (mem_inter.mp hz).1
  rw [high u hu,H.order] at overlap
  unfold Frame.pop at overlap
  exact comparable_of_shared diff.symm (H.zero x (high x rich)) (card_pos.mp (by omega))

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.small_on_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.small_on_maxima