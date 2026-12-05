import checkpoints.laws_external_20261130.results.ext_tail_vector
import checkpoints.laws_external_20261130.results.ext_flat_top_tail
import checkpoints.laws_external_20261130.results.ext_diagonal_incoming

namespace LeanCH.BR.ExtLayerTailBounds
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6 ExtTailVector

private theorem zero_of_closed {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {l : ℕ}
    (closed : ∀ v ∈ L l, outN D V v ⊆ L l ∪ L (l + 1)) : Tl D V L l = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨_,s,sl,_,_,back⟩ := mem_Tl.mp hv
  exact back (closed s sl)

private theorem flat_one {D : CH.Digraph} {V : Finset ℕ} {u q r l : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (l1 : 1 ≤ l) (lq : l + 2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i ≤ l → (bfs D V u i).card = r) :
    (Tl D V (bfs D V u) l).card ≤ (if r<q then 0 else 1) := by
  let L := bfs D V u
  by_cases above : r<q
  · have keep := ExtLawSF2Diag.noBack_lt L free (bfs_sub hu) above (by omega : l+1<q)
      (fun i _ => bfs_depth i) (fun i i1 hi => flat i i1 (by omega))
      (fun i _ _ v vi => deg v (bfs_sub hu i vi)) (fun i i1 hi => bfs_step free hu i i1 (by omega))
    rw [zero_of_closed (keep l l1 (by omega))]
    simp
  simp only [above, ↓reduceIte]
  have H : ClaudeLawS2.DiagH D V L q r (l+1) u :=
    ⟨free,bfs_sub hu,r3,rq,by omega,fun i _ => bfs_depth i,
     fun i i1 hi => flat i i1 (by omega),fun i _ _ v vi => deg v (bfs_sub hu i vi),
     fun i i1 hi => bfs_step free hu i i1 (by omega)⟩
  by_cases closed : ∀ v ∈ L l, ClaudeLawS2.NT D V L l v
  · rw [zero_of_closed closed]; simp
  push Not at closed
  obtain ⟨t,tl,back⟩ := closed
  obtain ⟨_,_,_,others,blind,_⟩ := H.tail_facts l l1 (by omega) t tl back
  have stay {v s n} (w : Walk D (L l) v s n) : v ∈ L l → v ≠ t → s ≠ t := by
    induction w with
    | refl => exact fun _ ne => ne
    | step yl arc _ ih => exact fun vl vt => ih yl (fun eq => blind _ vl vt (eq ▸ arc))
  have sub : Tl D V L l ⊆ {t} := by
    intro x xt
    obtain ⟨xl,s,sl,n,w,bad⟩ := mem_Tl.mp xt
    apply mem_singleton.mpr
    exact Classical.byContradiction (fun ne => bad (others s sl (stay w xl ne)))
  exact (card_le_card sub).trans (card_singleton t).le

/-- A bound using only widths at or below the specified layer. -/
def layerBound (q r : ℕ) (w : ℕ → ℕ) (l : ℕ) : ℕ :=
  if l ≤ 1 then 0 else
  let charge := closureCap q r (∑ n ∈ Icc 1 (l-2), w n) (w (l-1)) (w l) (certifiedDegrees q r)
  if 3 ≤ l ∧ r+2 ≤ q ∧ (l=3 ∨ r+3 ≤ q) ∧ (Icc 1 (l-2)).filter (fun n => w n ≠ r) = ∅ ∧ w (l-1)+1 ≤ q ∧ w l ≤ r
    then 0
    else if (Icc 1 l).filter (fun n => w n ≠ r) = ∅ then min charge (if r<q then 0 else 1) else charge

/-- Supplies the tail-vector binder of ClaudeDeep.deep_bfs directly, including
the first layer, the diagonal flat-prefix cap of one, and the zero after one wide layer. -/
theorem deep_tail_vector {D : CH.Digraph} {V : Finset ℕ} {u q r k M : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (kq : k + 2 ≤ q) (Mk : M ≤ k) :
    ∀ m, 1 ≤ m → m ≤ M → (Tl D V (bfs D V u) (k+1-m)).card ≤
      layerBound q r (fun i => (bfs D V u i).card) (k+1-m) := by
  intro m m1 mM
  let l := k+1-m
  let L := bfs D V u
  change (Tl D V L l).card ≤ layerBound q r (fun n => (L n).card) l
  have l1 : 1 ≤ l := by dsimp [l]; omega
  have lq : l+2 ≤ q := by dsimp [l]; omega
  unfold layerBound
  split
  · have eq : l=1 := by omega
    rw [eq,zero_of_closed (by
      intro v hv x hx
      have vp : v ∈ puncture D V u 1 := by simpa [puncture,L] using hv
      have loc := puncture_step (k := 1) free hu (by omega) vp hx
      rw [puncture_succ] at loc
      simpa [puncture,L] using loc)]
    simp
  · dsimp only
    have cap := certified_closure_cap (k := l-2) free hu (by omega) rq deg
    rw [show l-2+2=l by omega,show l-2+1=l-1 by omega,puncture_card] at cap
    split
    · rename_i shape
      obtain ⟨l3,slack,ds,flat,wide,top⟩ := shape
      have la : l-2+2=l := by omega
      have lb : l-2+1=l-1 := by omega
      have ban := ExtFlatTopTail.flat_top_after_wide (a := l-2) free hu r3 (by omega)
        (by omega) slack (by omega) deg (fun n n1 nh => by
          exact not_not.mp ((filter_eq_empty_iff.mp flat) (mem_Icc.mpr ⟨n1,nh⟩)))
        (by rwa [lb]) (by rwa [la])
      rw [la] at ban
      rw [zero_of_closed (by
        intro v vl x xo
        obtain ⟨j,hj,xj⟩ := bfs_step free hu l l1 (by omega) v vl x xo
        by_cases low : j<l
        · exact (ban v vl j low x xj (mem_outN.mp xo).2).elim
        by_cases eq : j=l
        · exact mem_union_left _ (eq ▸ xj)
        · exact mem_union_right _ ((show j=l+1 by omega) ▸ xj))]
      simp
    · split
      · rename_i flat
        exact le_min cap (flat_one free hu deg r3 rq l1 lq
          (fun n n1 nl => not_not.mp ((filter_eq_empty_iff.mp flat) (mem_Icc.mpr ⟨n1,nl⟩))))
      · exact cap

/-- A strictly narrow successor forces every vertex of a preceding shell of
width ≤q into its backward tail closure. Thus any proper upper bound on that
closure already proves a width-r successor. -/
theorem floor_of_proper_tail {D : CH.Digraph} {V : Finset ℕ} {u q r l : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (width : (bfs D V u l).card ≤ q)
    (proper : (Tl D V (bfs D V u) l).card < (bfs D V u l).card) :
    r ≤ (bfs D V u (l+1)).card := by
  let L := bfs D V u
  let Y := Yc D V L l
  have ys : Y ⊆ L l := sdiff_subset
  have yn : Y.Nonempty := by
    apply card_pos.mp
    change 0 < ((L l) \ Tl D V L l).card
    rw [card_sdiff_of_subset Tl_sub]
    change (Tl D V L l).card < (L l).card at proper
    omega
  have yv := ys.trans (bfs_sub hu l)
  obtain ⟨rank,up⟩ := ExtTightDipAndWindow.exists_rank Y (free.mono_set yv)
    ((card_le_card ys).trans width)
  obtain ⟨s,sy,maximum⟩ := exists_max_image Y rank yn
  apply (deg s (yv sy)).trans (card_le_card ?_)
  intro x hx
  exact (mem_union.mp (Yc_closed sy hx)).resolve_left
    (fun xy => (not_lt_of_ge (maximum x xy)) (up s sy x xy (mem_outN.mp hx).2))

#print axioms deep_tail_vector
#print axioms floor_of_proper_tail

/-- A shortage of d forces the complement of the tail closure, when nonempty,
to have minimum internal out-degree d. Applies to shells wider than q. -/
theorem core_order_at_shortage {D : CH.Digraph} {V : Finset ℕ} {u q r l d : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (ch : ExtRowInduction.CHdegAt q d) (short : (bfs D V u (l + 1)).card + d ≤ r)
    (proper : (Tl D V (bfs D V u) l).card < (bfs D V u l).card) :
    q*d+(Tl D V (bfs D V u) l).card < (bfs D V u l).card := by
  let L := bfs D V u
  let Y := Yc D V L l
  have ys : Y ⊆ L l := sdiff_subset
  have yv := ys.trans (bfs_sub hu l)
  have split : Y.card + (Tl D V L l).card=(L l).card := card_sdiff_add_card_eq_card Tl_sub
  change (Tl D V L l).card < (L l).card at proper
  have positive : Y.Nonempty := card_pos.mp (by omega)
  have degree : ∀ v ∈ Y, d ≤ (outN D Y v).card := by
    intro v vy
    have sub : outN D V v ⊆ outN D Y v ∪ L (l+1) := by
      intro x hx
      rcases mem_union.mp (Yc_closed vy hx) with xy | xn
      · exact mem_union_left _ (mem_outN.mpr ⟨xy,(mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xn
    have total := (card_le_card sub).trans (card_union_le _ _)
    have dv := deg v (yv vy)
    change (L (l+1)).card+d ≤ r at short
    omega
  have lb := ch D Y positive degree (free.mono_set yv)
  change q*d+(Tl D V L l).card < (L l).card
  omega

#print axioms core_order_at_shortage
end LeanCH.BR.ExtLayerTailBounds
