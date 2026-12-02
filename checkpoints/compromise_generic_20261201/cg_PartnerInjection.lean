import checkpoints.compromise_generic_20261201.cg_ArcRanks

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Two sets of paths with the same terminal vertex use its parents. The
intersection of their intermediate sets is bounded by the roots' common heads. -/
theorem same_terminal_paths (u v x : V) :
    (inN A x∩outN A u).card+(inN A x∩outN A v).card≤(inN A x).card+(outN A u∩outN A v).card := by
  let U := inN A x∩outN A u
  let W := inN A x∩outN A v
  have all : U∪W⊆inN A x := union_subset inter_subset_left inter_subset_left
  have common : U∩W⊆outN A u∩outN A v := inter_subset_inter inter_subset_right inter_subset_right
  change U.card+W.card≤_
  rw [←card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card all) (card_le_card common)

/-- If two adjacent roots return to the same neutral, the second root
cannot point back to the partner. The partial budget at the first root
then bounds their common heads in terms of the second root's neutral degree. -/
theorem same_partner_arc (g : RowReplacement.Regular A d) (small : SmallUpTo A d) {u v x : V}
    (uv : A u v) (narrow : (neutral A u).card<d) (single : mark A u true={x}) (non : x∈neutral A v) :
    (outN A v∩outN A u).card+2*d+1≤3*(neutral A v).card := by
  have no := ((RowReplacement.neutral_iff ..).mp non).2.2
  have exc : outN A v∩mark A u true=∅ := by simp [single,no]
  have any := row_hits_neutral (fun a e => g.digon a a e e) g.digon g.triangle d g.degree u ((mem_outN ..).mpr uv)
  obtain ⟨w,hw⟩ := any
  obtain ⟨vw,wu⟩ := mem_inter.mp hw
  have wx : w≠x := by rintro rfl; exact no ((mem_outN ..).mp vw)
  have seen : (outN A v∩unmarked A u).Nonempty := ⟨w,mem_inter.mpr ⟨vw,mem_sdiff.mpr ⟨wu,by simp [single,wx]⟩⟩⟩
  have h := (arc_rank_bounds g small uv narrow).2.1 seen
  rw [exc,card_empty] at h
  omega

/-- A family with large path counts and small shared rows has distinct
partners if the combined path counts exceed each partner's indegree
plus the pairwise overlap of its two possible roots. -/
theorem partners_injective {S : Finset V} (f : V → V) {k j t : ℕ}
    (paths : ∀ u∈S, k≤(inN A (f u)∩outN A u).card) (upper : ∀ u∈S, (inN A (f u)).card≤j)
    (overlap : ∀ u∈S, ∀ v∈S, u≠v → f u=f v → (outN A u∩outN A v).card≤t)
    (gap : j+t<2*k) : Set.InjOn f S := by
  intro u hu v hv same
  by_contra diff
  have p := paths u hu
  have q := paths v hv
  rw [←same] at q
  have cap := same_terminal_paths (A:=A) u v (f u)
  have high := upper u hu
  have small := overlap u hu v hv diff same
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.partners_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.partners_injective
