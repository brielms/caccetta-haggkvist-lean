import checkpoints.compromise_generic_20261201.cg_IndependentPacking
import checkpoints.compromise_generic_20261201.cg_MinimumRoot

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

def closedRow (A : V → V → Prop) [DecidableRel A] (u : V) := insert u (outN A u)

theorem closed_disjoint {u v : V} (uv : u≠v) (non : ¬A u v) (back : ¬A v u) (miss : v∉mark A u true) :
    Disjoint (closedRow A u) (closedRow A v) := by
  apply disjoint_left.mpr
  intro w p q
  rcases mem_insert.mp p with rfl|uw
  · exact (mem_insert.mp q).elim uv (fun e => back ((mem_outN ..).mp e))
  rcases mem_insert.mp q with rfl|vw
  · exact non ((mem_outN ..).mp uw)
  exact miss (mem_filter.mpr ⟨(RowReplacement.neutral_iff ..).mpr ⟨uv.symm,back,non⟩,
    Or.inr ⟨w,mem_inter.mpr ⟨vw,uw⟩⟩⟩)

/-- Greedy packing with a bounded number of returning neutrals. Among more
than k(r+1) independent vertices, k+1 closed outgoing rows pack disjointly. -/
theorem pack_returns {r : ℕ} (k : ℕ) (S : Finset V) (indep : ∀ u∈S, ∀ v∈S, ¬A u v)
    (cap : ∀ u∈S, (mark A u true).card≤r) (many : k*(r+1)<S.card) :
    ∃ T⊆S, T.card=k+1 ∧ (T : Set V).PairwiseDisjoint (closedRow A) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<S.card by simpa using many)
    exact ⟨{u},singleton_subset_iff.mpr hu,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := card_pos.mp (show 0<S.card by omega)
    let D := insert u (mark A u true)
    let M := S\D
    have left : M.card+D.card≥S.card := by
      have x := card_sdiff_add_card_inter S D
      have y := card_le_card (inter_subset_right (s₁:=S) (s₂:=D))
      dsimp only [M]
      omega
    have bound : D.card≤r+1 := (card_insert_le ..).trans (Nat.add_le_add_right (cap u hu) 1)
    have lower : k*(r+1)<M.card := by rw [Nat.succ_mul] at many; omega
    have sub : M⊆S := sdiff_subset
    obtain ⟨T,tm,ts,dis⟩ := ih M (fun a ha b hb => indep a (sub ha) b (sub hb)) (fun a ha => cap a (sub ha)) lower
    have outside (v : V) (hv : v∈T) : v≠u ∧ v∉mark A u true := by
      simpa [D] using (mem_sdiff.mp (tm hv)).2
    have ut : u∉T := fun h => (outside u h).1 rfl
    refine ⟨insert u T,insert_subset_iff.mpr ⟨hu,tm.trans sub⟩,by rw [card_insert_of_notMem ut,ts],?_⟩
    intro v hv w hw diff
    rcases mem_insert.mp hv with vu|vT
    · subst v
      rcases mem_insert.mp hw with wu|wT
      · exact False.elim (diff wu.symm)
      · exact closed_disjoint diff (indep _ hu _ (sub (tm wT))) (indep _ (sub (tm wT)) _ hu) (outside _ wT).2
    · rcases mem_insert.mp hw with wu|wT
      · subst w
        exact (closed_disjoint diff.symm (indep _ hu _ (sub (tm vT))) (indep _ (sub (tm vT)) _ hu) (outside _ vT).2).symm
      · exact dis vT wT diff

/-- This bound applies to any independent family. The cycle cutoff is used
only when supplying the order bound. -/
theorem independent_return_bound {d r k : ℕ} (S : Finset V) (indep : ∀ u∈S, ∀ v∈S, ¬A u v)
    (deg : ∀ u∈S, d≤(outN A u).card) (cap : ∀ u∈S, (mark A u true).card≤r)
    (order : Fintype.card V<(k+1)*(d+1)) : S.card≤k*(r+1) := by
  by_contra! many
  obtain ⟨T,sub,size,dis⟩ := pack_returns k S indep cap many
  have bound := card_le_univ (T.biUnion (closedRow A))
  rw [card_biUnion dis] at bound
  have lower := sum_le_sum (s:=T) (fun u hu => show d+1≤(closedRow A u).card from by
    have lo : u∉outN A u := fun m => indep u (sub hu) u (sub hu) ((mem_outN ..).mp m)
    rw [closedRow,card_insert_of_notMem lo]
    exact Nat.add_le_add_right (deg u (sub hu)) 1)
  simp only [sum_const,smul_eq_mul,size] at lower
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.independent_return_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.independent_return_bound
