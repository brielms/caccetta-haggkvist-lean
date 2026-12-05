import checkpoints.laws_external_20261130.results.ext_p1_reach_clock

namespace LeanCH.BR.ExtP1OneRise
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar

private theorem sink_fan {D : CH.Digraph} {V Y A : Finset ℕ} {q r y : ℕ}
    (free : QFree D V q) (yv : Y ⊆ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (acyc : Y.card ≤ q) (width : A.card ≤ r) (ym : y ∈ Y)
    (closed : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) :
    ∃ s, Near D V y (Y.card-1) s ∧ ∀ a ∈ A, D s a=true := by
  classical
  obtain ⟨h,rank⟩ := ExtTightDipAndWindow.exists_rank Y (free.mono_set yv) acyc
  obtain ⟨s,sm,near,sink⟩ := ExtLawSB3.Rch_sink yv rank ym
  have sy := ExtLawSB3.Rch_sub sm
  have onlyA : outN D V s ⊆ A := fun z zo =>
    (mem_union.mp (closed s sy zo)).resolve_left (fun zy => sink z zy (mem_outN.mp zo).2)
  have eq := eq_of_subset_of_card_le onlyA (width.trans (deg s (yv sy)))
  obtain ⟨n,bound,path⟩ := near
  have card := card_le_card (ExtLawSB3.Rch_sub (D := D) (P := Y) (w := y))
  exact ⟨s,⟨n,by omega,path⟩,fun a ha => (mem_outN.mp (eq.symm ▸ ha)).2⟩

/-- Above a single unit rise every subsequent flat or narrow shell is
tail-free. The distance budget grows with q and reaches its full half. -/
theorem tail_free {D : CH.Digraph} {V : Finset ℕ} {u q r w k : ℕ}
    (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (H : ExtLawSB3.WideFlatH D V (bfs D V u) q r w k u)
    (r10 : 10 ≤ r) (clock : k + r / 2+1 ≤ q) :
    ∀ i, w < i → i ≤ k → ∀ v ∈ bfs D V u i,
      outN D V v ⊆ bfs D V u i ∪ bfs D V u (i+1) := by
  classical
  let L := bfs D V u
  let Y := ExtLawSB3.WideFlatH.coreY D V L w
  let C := r/2
  have w2 := H.m2
  have rq := H.rq
  have cap (m : ℕ) (m1 : 1 ≤ m) (mk : m < k) : (L m).card ≤ r+1 := by
    rcases lt_trichotomy m w with low | eq | high
    · exact (H.sizeBelow m m1 low).trans_le (by omega)
    · rw [eq]; exact H.wideM.le
    · exact (H.sizeAbove m high mk).trans_le (by omega)
  have YL (m : ℕ) : Y m ⊆ L m := by
    change (if m=w then ExtLawSB3.WideFlatH.Ym D V L w else L m) ⊆ L m
    split
    · next eq => subst m; exact filter_subset _ _
    · exact subset_rfl
  have Ysize (m : ℕ) (m1 : 1 ≤ m) (mk : m < k) : r ≤ (Y m).card := by
    rcases lt_trichotomy m w with low | eq | high
    · simpa [Y,ExtLawSB3.WideFlatH.coreY,low.ne] using (H.sizeBelow m m1 low).ge
    · subst m; simpa [Y,ExtLawSB3.WideFlatH.coreY] using H.Ym_card_ge
    · simpa [Y,ExtLawSB3.WideFlatH.coreY,high.ne'] using (H.sizeAbove m high mk).ge
  have htri : 2*(r+1) ≤ C*(C+1) := by
    have c5 : 5 ≤ C := by dsimp [C]; omega
    have span : r ≤ 2*C+1 := by dsimp [C]; omega
    have := Nat.mul_le_mul_left C (show 5 ≤ C+1 by omega)
    omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro wi ik b bm x xo
    have atMost : (L i).card ≤ r := by
      rcases eq_or_lt_of_le ik with rfl | lt
      · exact H.narrow
      exact (H.sizeAbove i wi lt).le
    have closed (m : ℕ) (m1 : 1 ≤ m) (mi : m < i) : ∀ v ∈ Y m, outN D V v ⊆ Y m ∪ L (m+1) := by
      rcases lt_trichotomy m w with low | eq | high
      · simpa [Y,ExtLawSB3.WideFlatH.coreY,low.ne] using
          (H.toWideH.keep m m1 (by omega))
      · subst m; simpa [Y,ExtLawSB3.WideFlatH.coreY] using H.Ym_cl
      · simpa [Y,ExtLawSB3.WideFlatH.coreY,high.ne'] using
          (ih m mi high (by omega))
    have far {j y s : ℕ} (j1 : 1 ≤ j) (gap : j+2 ≤ i) (ys : y ∈ Y j)
        (back : Walk D V b y s) (s1 : 1 ≤ s) (s2 : s ≤ 2) : False := by
      have suffix (m : ℕ) : 0 ≤ suffixExcess L r m i ∧ suffixExcess L r m i ≤ 1 := by
        by_cases before : m < w
        · have one : suffixExcess L r m i=1 := H.se_lt_m before wi ik
          omega
        have zero : suffixExcess L r m i=0 := H.se_ge_m (by omega) ik
        omega
      obtain ⟨n,nb,path⟩ := ExtP1ReachClock.bfs_reach (Y := Y) (g := C+1) (C := C)
        H.free hu deg gap (fun m _ _ => YL m)
        (fun m jm mi => (card_le_card (YL m)).trans ((cap m (by omega) (by omega)).trans (by omega)))
        (fun m jm mi => closed m (by omega) mi)
        (fun m jm mi => by
          have h := Ysize m (by omega) (by omega)
          have s0 : 0 ≤ suffixExcess (bfs D V u) r m i := (suffix m).1
          dsimp [C]; omega)
        (by have s1 : suffixExcess (bfs D V u) r j i ≤ 1 := (suffix j).2; omega)
        ((Nat.mul_le_mul_left 2 ((card_le_card (YL j)).trans (cap j j1 (by omega)))).trans htri)
        atMost bm ys
      exact H.free b _ (by omega) (by dsimp [C] at nb; omega) (back.append path)
    obtain ⟨j,jmax,xj⟩ := H.step i (by omega) ik b bm x xo
    by_cases own : j=i
    · subst j; exact mem_union_left _ xj
    by_cases next : j=i+1
    · subst j; exact mem_union_right _ xj
    exfalso
    have j1 : 1 ≤ j := by
      by_contra! zero
      exact H.noRoot (by omega) ik bm xo (by simpa [show j=0 by omega] using xj)
    have ji : j < i := by omega
    have edge : Walk D V b x 1 := .step (mem_outN.mp xo).1 (mem_outN.mp xo).2 (.refl _)
    by_cases xs : x ∈ Y j
    · by_cases adjacent : i=j+1
      · obtain ⟨sink,⟨n,nb,path⟩,full⟩ := sink_fan H.free ((YL j).trans (bfs_sub hu j)) deg
          ((card_le_card (YL j)).trans ((cap j j1 (by omega)).trans (by omega)))
          (A := L (j+1)) (by simpa [←adjacent] using atMost) xs (closed j j1 ji)
        have sz := (card_le_card (YL j)).trans (cap j j1 (by omega))
        exact H.free b _ (by omega) (by omega)
          ((edge.append path).snoc (bfs_sub hu i bm) (full b (by simpa [←adjacent] using bm)))
      exact far j1 (by omega) xs edge le_rfl (by omega)
    have eq : j=w := by
      by_contra ne
      exact xs (by simpa [Y,L,ExtLawSB3.WideFlatH.coreY,ne] using xj)
    subst j
    have tail : ¬outN D V x ⊆ L w ∪ L (w+1) := fun contained =>
      xs (by simpa [Y,ExtLawSB3.WideFlatH.coreY,ExtLawSB3.WideFlatH.Ym] using And.intro xj contained)
    obtain ⟨y,yo,yp⟩ := H.toWideH.tail_headP rq (by simpa using xj) (by simpa using tail)
    have yl : y ∈ L (w-1) := by simpa using yp
    have ys : y ∈ Y (w-1) := by simpa [Y,ExtLawSB3.WideFlatH.coreY,show w-1 ≠ w by omega] using yl
    exact far (by omega) (by omega) ys (edge.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2) (by omega) (by omega)

#print axioms tail_free

private theorem next_floor {D : CH.Digraph} {V Y N : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (yv : Y ⊆ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (ne : Y.Nonempty) (small : Y.card ≤ q) (rows : ∀ y ∈ Y, outN D V y ⊆ Y ∪ N) : r ≤ N.card := by
  obtain ⟨s,sm,sink⟩ := BRq3.exists_sink (free.mono_set yv) ne small
  exact (deg s (yv sm)).trans (card_le_card (fun y ym =>
    (mem_union.mp (rows s sm ym)).resolve_left (fun yin => sink y yin (mem_outN.mp ym).2)))

/-- A single unit rise cannot be repaid by a dip at any position in the
stated clock budget. No pointwise lower bound after the first dip is assumed. -/
theorem no_repaid_dip {D : CH.Digraph} {V : Finset ℕ} {u q r w k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r + 2 ≤ q) (w2 : 2 ≤ w) (wk : w < k) (wr : w + 1 ≤ r)
    (clock : k + r / 2+1 ≤ q)
    (widths : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = if i = w then r + 1 else r) :
    r ≤ (bfs D V u k).card := by
  classical
  by_contra! narrow
  let L := bfs D V u
  have H : ExtLawSB3.WideFlatH D V L q r w k u := by
    refine ⟨free,bfs_sub hu,by omega,rq,w2,wk,by omega,wr,fun i _ => bfs_depth i,?_,?_,?_,
      narrow.le,bfs_disj,fun i _ _ v vm => degree v (bfs_sub hu i vm),
      fun i i1 ik => bfs_step free hu i i1 (by omega),?_⟩
    · intro i hi iw
      simpa [iw.ne] using widths i hi (by omega)
    · simpa using widths w (by omega) wk
    · intro i wi ik
      simpa [wi.ne'] using widths i (by omega) ik
    intro i wi _ z zm
    have zil : z ∈ L (i-1+1) := by simpa [show i-1+1=i by omega] using zm
    exact ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ i-1) zil
  by_cases adj : k=w+1
  · subst k
    let Y := ExtLawSB3.WideFlatH.Ym D V L w
    have sub : Y ⊆ L w := filter_subset _ _
    have small := (card_le_card sub).trans H.wideM.le
    have ne := H.Ym_card_ge
    exact narrow.not_ge (next_floor free (sub.trans (bfs_sub hu w)) degree
      (card_pos.mp (by change r ≤ Y.card at ne; omega)) (small.trans (by omega)) H.Ym_cl)
  have row := tail_free hu degree H r10 clock (k-1) (by omega) (by omega)
  have last : (L (k-1)).card=r := H.sizeAbove (k-1) (by omega) (by omega)
  have lower := next_floor free (bfs_sub hu (k-1)) degree
    (card_pos.mp (show 0 < (L (k-1)).card by omega)) (last.le.trans (by omega)) row
  exact narrow.not_ge (by simpa only [show k-1+1=k by omega] using lower)

/-- On the open frontier all choices of rise and repayment positions
through the full ceiling half-depth are covered. -/
theorem no_repaid_dip_half {D : CH.Digraph} {V : Finset ℕ} {u q r w k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r + 2 ≤ q) (strip : q ≤ 2 * r) (w2 : 2 ≤ w) (wk : w < k)
    (half : k ≤ q - q / 2)
    (widths : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = if i = w then r + 1 else r) :
    r ≤ (bfs D V u k).card :=
  no_repaid_dip free hu degree r10 rq w2 wk (by omega) (by omega) widths

#print axioms no_repaid_dip
#print axioms no_repaid_dip_half
end LeanCH.BR.ExtP1OneRise
