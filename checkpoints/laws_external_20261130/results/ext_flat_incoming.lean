import checkpoints.r10_20261128.claude_LawS18m
import checkpoints.laws_external_20261130.results.ext_lawS_f2_diag_return
import checkpoints.laws_external_20261130.results.ext_tight_dip_and_window

namespace LeanCH.BR.ExtFlatIncoming
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS17

/-- In a retained vertex set W, center the in-ball at a flat prefix vertex.
The shells above the center do not enter the estimate. -/
theorem flat_prefix_incoming {D : CH.Digraph} {W : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r p z : ℕ} (free : QFree D W q) (rq : r ≤ q) (p1 : 1 ≤ p) (zp : z ∈ L p)
    (sub : ∀ i, 1 ≤ i → i ≤ p → L i ⊆ W)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (flat : ∀ i, 1 ≤ i → i ≤ p → (L i).card = r)
    (closed : ∀ i, 1 ≤ i → i < p → ∀ v ∈ L i, outN D W v ⊆ L i ∪ L (i + 1))
    (deg : ∀ i, 1 ≤ i → i < p → ∀ v ∈ L i, r ≤ (outN D W v).card) (b : ℕ) :
    1 + ∑ j ∈ Icc 1 (min (p-1) b), min r (Nat.choose b j) ≤ (inBall D W z b).card := by
  classical
  let J := Icc 1 (min (p-1) b)
  let F := fun j => farSet D W z (L (p-j)) b
  let R := fun j => L (p-j) \ F j
  have idx {j : ℕ} (hj : j ∈ J) : 1 ≤ j ∧ j ≤ p-1 ∧ j ≤ b := by
    obtain ⟨j1,jm⟩ := mem_Icc.mp hj
    exact ⟨j1,(le_min_iff.mp jm).1,(le_min_iff.mp jm).2⟩
  have width := flat p p1 le_rfl
  have rpos : 0 < r := width ▸ card_pos.mpr ⟨z,zp⟩
  have counted : ∀ j ∈ J, min r (Nat.choose b j) ≤ (R j).card := by
    intro j hj
    obtain ⟨j1,jp,jb⟩ := idx hj
    let Y := fun m => L (p-m)
    have dp := far_dp (D := D) (V := W) (L := L) (Y := Y) (s := z)
      (r := r) (c := r-1) (i := p) (K := j) (w := fun _ => r) (τ := fun _ => 0)
      (by omega)
      (fun t => by simpa only [width] using ClaudeLawS18.top_plain (D := D) (V := W) zp t)
      (fun m m1 mj => ExtTightDipAndWindow.exists_rank (D := D) (Y m)
        (free.mono_set (sub _ (by omega) (by omega))) (by dsimp [Y]; rw [flat _ (by omega) (by omega)]; exact rq))
      (fun m m1 mj v vm => closed _ (by omega) (by omega) v vm)
      (fun m m1 mj v vm => deg _ (by omega) (by omega) v vm)
      (fun _ _ _ => Subset.rfl) (fun m _ _ => (flat _ (by omega) (by omega)).le)
      (fun _ _ _ => by simp [Y]) (b-j) j le_rfl
    have pascal := nb_flat (r := r) (c := r-1) (w := fun _ => r)
      (by omega) (b-j) j (by intros; exact le_rfl)
    rw [show j+(b-j)=b by omega] at dp pascal
    rw [Nat.choose_symm jb] at pascal
    change (F j).card ≤ _ at dp
    have part : (R j).card + (F j).card = (L (p-j)).card :=
      card_sdiff_add_card_eq_card (farSet_sub (D := D) (V := W) (s := z) (t := b))
    rw [flat _ (by omega) (by omega)] at part
    omega
  have sumBound : ∑ j ∈ J, min r (Nat.choose b j) ≤ (J.biUnion R).card := by
    rw [card_biUnion (fun i hi j hj ij => (disj (p-i) (p-j) (by
      have := idx hi; have := idx hj; omega)).mono sdiff_subset sdiff_subset)]
    exact sum_le_sum counted
  have zw := sub _ p1 le_rfl zp
  have fresh : z ∉ J.biUnion R := by
    intro hz
    obtain ⟨j,hj,zj⟩ := mem_biUnion.mp hz
    have := idx hj
    exact disjoint_left.mp (disj _ p (by omega : p-j ≠ p)) (mem_sdiff.mp zj).1 zp
  have incl : insert z (J.biUnion R) ⊆ inBall D W z b := by
    intro x hx
    rcases mem_insert.mp hx with rfl | old
    · exact mem_filter.mpr ⟨zw,decide_eq_true (mem_ball.mpr ⟨zw,0,by omega,.refl _⟩)⟩
    obtain ⟨j,hj,memR⟩ := mem_biUnion.mp old
    obtain ⟨xl,near⟩ := mem_sdiff.mp memR
    have ab := idx hj
    have reach : ReachLe D W x z b := by
      by_contra hn
      exact near (mem_farSet.mpr ⟨xl,hn⟩)
    obtain ⟨n,nb,w⟩ := reach
    exact mem_filter.mpr ⟨sub _ (by omega) (by omega) xl,
      decide_eq_true (mem_ball.mpr ⟨zw,n,nb,w⟩)⟩
  have cards := card_le_card incl
  rw [card_insert_of_notMem fresh] at cards
  change 1 + ∑ j ∈ J, min r (Nat.choose b j) ≤ _
  omega

/-- Raw BFS instance for a retained graph containing the flat prefix, for
q>r. The graph after the center may contain arbitrary wide layers. -/
theorem retained_flat_incoming {D : CH.Digraph} {V W : Finset ℕ} {u q r p z : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (wv : W ⊆ V) (rq : r < q) (p1 : 1 ≤ p) (pq : p < q)
    (zp : z ∈ bfs D V u p) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (flat : ∀ i, 1 ≤ i → i ≤ p → (bfs D V u i).card = r)
    (kept : ∀ i, 1 ≤ i → i ≤ p → bfs D V u i ⊆ W) (b : ℕ) :
    1 + ∑ j ∈ Icc 1 (min (p-1) b), min r (Nat.choose b j) ≤ (inBall D W z b).card := by
  let L := bfs D V u
  have keep := ExtLawSF2Diag.noBack_lt L free (bfs_sub hu) rq pq
    (fun i _ => bfs_depth i) (fun i hi hp => flat i hi (by omega))
    (fun i _ _ v hv => deg v (bfs_sub hu i hv))
    (fun i hi hp => bfs_step free hu i hi (by omega))
  apply flat_prefix_incoming (L := L) (free.mono_set wv) rq.le p1 zp kept bfs_disj flat
  · intro i hi hp v vi x xw
    exact keep i hi hp v vi (mem_outN.mpr ⟨wv (mem_outN.mp xw).1,(mem_outN.mp xw).2⟩)
  · intro i hi hp v vi
    apply (deg v (bfs_sub hu i vi)).trans (card_le_card ?_)
    intro x hx
    exact mem_outN.mpr ⟨(union_subset (kept i hi (by omega)) (kept _ (by omega) (by omega)))
      (keep i hi hp v vi hx),(mem_outN.mp hx).2⟩

#print axioms flat_prefix_incoming
#print axioms retained_flat_incoming
end LeanCH.BR.ExtFlatIncoming
