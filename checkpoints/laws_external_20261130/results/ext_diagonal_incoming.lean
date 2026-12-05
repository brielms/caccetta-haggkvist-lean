import checkpoints.r10_20261128.claude_LawS2
import checkpoints.laws_external_20261130.results.ext_flat_incoming

namespace LeanCH.BR.ExtDiagonalIncoming
open Finset BRq2 BRq3 ExtTightDipAndWindow

/-- Erase the unique tail, or erase a source when the shell has no tail.
In either case the surviving vertices lose no head within their own shell. -/
private theorem removable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r p u i : ℕ}
    (H : ClaudeLawS2.DiagH D V L q r p u) (i1 : 1 ≤ i) (ip : i < p) :
    ∃ t ∈ L i, ∀ v ∈ (L i).erase t,
      outN D V v ⊆ (L i).erase t ∪ L (i+1) := by
  classical
  by_cases all : ∀ v ∈ L i, ClaudeLawS2.NT D V L i v
  · obtain ⟨f,up⟩ := ExtTightDipAndWindow.exists_rank (D := D) (L i)
      (H.free.mono_set (H.sub i)) (by rw [H.size i i1 ip]; exact H.rq)
    have positive : (L i).Nonempty := card_pos.mp (by rw [H.size i i1 ip]; have := H.r3; omega)
    obtain ⟨t,ti,least⟩ := exists_min_image (L i) f positive
    refine ⟨t,ti,?_⟩
    intro v vm x hx
    obtain ⟨_,vi⟩ := mem_erase.mp vm
    rcases mem_union.mp (all v vi hx) with xi | xn
    · refine mem_union_left _ (mem_erase.mpr ⟨?_,xi⟩)
      rintro rfl
      exact (not_lt_of_ge (least v vi)) (up v vi x xi (mem_outN.mp hx).2)
    · exact mem_union_right _ xn
  push Not at all
  obtain ⟨t,ti,tail⟩ := all
  obtain ⟨_,_,_,others,blind,_⟩ := H.tail_facts i i1 ip t ti tail
  refine ⟨t,ti,?_⟩
  intro v vm x hx
  obtain ⟨vt,vi⟩ := mem_erase.mp vm
  rcases mem_union.mp (others v vi vt hx) with xi | xn
  · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => blind v vi vt (eq ▸ (mem_outN.mp hx).2),xi⟩)
  · exact mem_union_right _ xn

/-- A flat BFS prefix on or above the diagonal contains a width-(r−1) flat
corridor in the retained graph. At a chosen center in its last shell this
gives a binomial in-ball estimate, even when earlier shells have back arcs. -/
theorem diagonal_flat_incoming {D : CH.Digraph} {V W : Finset ℕ} {u q r p z : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (wv : W ⊆ V) (r3 : 3 ≤ r)
    (rq : r ≤ q) (p1 : 1 ≤ p) (pr : p + 1 ≤ r) (zp : z ∈ bfs D V u p)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (flat : ∀ i, 1 ≤ i → i ≤ p → (bfs D V u i).card = r)
    (kept : ∀ i, 1 ≤ i → i ≤ p → bfs D V u i ⊆ W) (b : ℕ) :
    1 + ∑ j ∈ Icc 1 (min (p-1) b), min (r-1) (Nat.choose b j) ≤ (inBall D W z b).card := by
  classical
  let L := bfs D V u
  have H : ClaudeLawS2.DiagH D V L q r p u :=
    ⟨free,bfs_sub hu,r3,rq,pr,fun i _ => bfs_depth i,
     fun i a h => flat i a h.le,fun i _ _ v vi => deg v (bfs_sub hu i vi),
     fun i a h => bfs_step free hu i a (by omega)⟩
  obtain ⟨last,lastL,lastNe⟩ : ∃ t ∈ L p, t ≠ z := by
    by_contra! only
    have sub : L p ⊆ {z} := fun x hx => mem_singleton.mpr (only x hx)
    have c := card_le_card sub
    rw [flat p p1 le_rfl,card_singleton] at c
    omega
  have choices : ∀ i, ∃ t, (1 ≤ i → i ≤ p → t ∈ L i) ∧ (i=p → t ≠ z) ∧
      (1 ≤ i → i < p → ∀ v ∈ (L i).erase t, outN D V v ⊆ (L i).erase t ∪ L (i+1)) := by
    intro i
    by_cases eq : i=p
    · subst i; exact ⟨last,fun _ _ => lastL,fun _ => lastNe,by omega⟩
    by_cases h : 1 ≤ i ∧ i < p
    · obtain ⟨t,ti,good⟩ := removable H h.1 h.2
      exact ⟨t,fun _ _ => ti,fun e => (eq e).elim,fun _ _ => good⟩
    exact ⟨0,by omega,fun e => (eq e).elim,by omega⟩
  choose f choice using choices
  let R := fun i => (L i).erase (f i)
  let K := (Icc 1 p).biUnion R
  have ri {i : ℕ} (i1 : 1 ≤ i) (ip : i ≤ p) : R i ⊆ K :=
    fun _ hv => mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨i1,ip⟩,hv⟩
  have kw : K ⊆ W := by
    intro v vk
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp vk
    obtain ⟨i1,ip⟩ := mem_Icc.mp hi
    exact kept i i1 ip (mem_erase.mp vi).2
  have rz : z ∈ R p := mem_erase.mpr ⟨Ne.symm ((choice p).2.1 rfl),zp⟩
  have row {i v : ℕ} (i1 : 1 ≤ i) (ip : i < p) (vi : v ∈ R i) :
      outN D V v \ {f (i+1)} ⊆ outN D K v := by
    intro x xx
    obtain ⟨xo,xf⟩ := mem_sdiff.mp xx
    rcases mem_union.mp ((choice i).2.2 i1 ip v vi xo) with cur | nxt
    · exact mem_outN.mpr ⟨ri i1 ip.le cur,(mem_outN.mp xo).2⟩
    · exact mem_outN.mpr ⟨ri (i := i+1) (by omega) (by omega) (mem_erase.mpr
        ⟨fun eq => xf (mem_singleton.mpr eq),nxt⟩),(mem_outN.mp xo).2⟩
  have reach := ExtFlatIncoming.flat_prefix_incoming (L := R) (free.mono_set (kw.trans wv))
    (by omega : r-1 ≤ q) p1 rz (fun _ i1 ip => ri i1 ip)
    (fun i j ne => (bfs_disj i j ne).mono (erase_subset _ _) (erase_subset _ _))
    (fun i i1 ip => by change ((L i).erase _).card = r-1
                       rw [card_erase_of_mem ((choice i).1 i1 ip),flat i i1 ip])
    (by
      intro i i1 ip v vi x hx
      have xv := mem_outN.mpr ⟨wv (kw (mem_outN.mp hx).1),(mem_outN.mp hx).2⟩
      rcases mem_union.mp ((choice i).2.2 i1 ip v vi xv) with cur | nxt
      · exact mem_union_left _ cur
      obtain ⟨j,_,xj⟩ := mem_biUnion.mp (mem_outN.mp hx).1
      have eq : j=i+1 := by
        by_contra ne
        exact disjoint_left.mp (bfs_disj j (i+1) ne) (mem_erase.mp xj).2 nxt
      exact mem_union_right _ (eq ▸ xj))
    (by
      intro i i1 ip v vi
      have dv := deg v (bfs_sub hu i (mem_erase.mp vi).2)
      have loss := card_le_card_sdiff_add_card (s := outN D V v) (t := {f (i+1)})
      rw [card_singleton] at loss
      have c := card_le_card (row i1 ip vi)
      omega) b
  apply reach.trans (card_le_card ?_)
  intro x hx
  obtain ⟨xk,old⟩ := mem_filter.mp hx
  obtain ⟨zk,n,nb,w⟩ := mem_ball.mp (of_decide_eq_true old)
  exact mem_filter.mpr ⟨kw xk,decide_eq_true (mem_ball.mpr ⟨kw zk,n,nb,w.mono kw⟩)⟩

#print axioms diagonal_flat_incoming
end LeanCH.BR.ExtDiagonalIncoming
