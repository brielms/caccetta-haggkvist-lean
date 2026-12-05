import checkpoints.laws_external_20261130.results.ext_l1_shifted_window

namespace LeanCH.BR.ExtL1FourRaised
open Finset BRq2 BRq3 ExtL1Geometry ExtL1Cycle ExtL1Cases ExtL1ShiftedWindow

/-- In the saturated raised case, every row of the three central shells
is within two steps from the cycle. Those rows cannot drop below the
minimum. The height-three theorem applies to the shifted layers. -/
private theorem raised_spill {D : CH.Digraph} {V C : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r B g : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (H : Window D V L q r B (B + 4)) (r11 : 11 ≤ r)
    (slack : r + 5 ≤ q) (g1 : g = q + 1) (flat : (L B).card = r)
    (onJ : L (B + 1) ⊆ C) (en : (L (B + 2) \ C).card + 1 = r)
    (tn : (L (B + 3) \ C).card = r) (un : (L (B + 4) \ C).card + 1 = r) : False := by
  classical
  let A := L B
  let J := L (B+1)
  let E := L (B+2)
  let T := L (B+3)
  let Y := E \ C
  let Z := T \ C
  have rows := ExtL1HeightThree.base_rows H (by omega)
  have yv : Y ⊆ V := sdiff_subset.trans (H.sub _)
  have jsize : r ≤ J.card := H.lo _ (by omega) (by omega)
  have j0 : J \ C=∅ := sdiff_eq_empty_iff_subset.mpr onJ
  have noA {i l x : ℕ} (ig : i<g) (l3 : l ≤ 3) (xa : x ∈ A) (p : Walk D V (F i) x l) : False := by
    have z := short_entry_price c (H.sub _) (by omega : (L B).card ≤ q) rows.a ig (by omega) xa p
    change 2*r ≤ (L B).card+2*((J \ C).card+(g-q)+l) at z
    rw [j0,card_empty] at z
    omega
  have hit (v : ℕ) (vj : v ∈ J) : ∀ y ∈ Y, D v y=true := by
    obtain ⟨i,ig,rfl⟩ := c.rep (onJ vj)
    apply complete c (by omega) (onJ vj) (rows.b _ vj).1 _ (by change (E \ C).card+(g-q) ≤ r; change (E \ C).card+1=r at en; omega)
    intro x xo
    by_cases xc : x ∈ C
    · exact mem_union_right _ xc
    rcases mem_union.mp ((rows.b _ vj).2 xo) with aj | xe
    · rcases mem_union.mp aj with xa | xj
      · exact (noA ig (by decide : 1 ≤ 3) xa (.step (H.sub _ xa) (mem_outN.mp xo).2 (.refl _))).elim
      exact (xc (onJ xj)).elim
    exact mem_union_left _ (mem_sdiff.mpr ⟨xe,xc⟩)
  obtain ⟨v,vj⟩ := card_pos.mp (by omega : 0<J.card)
  obtain ⟨i,ig,iv⟩ := c.rep (onJ vj)
  have reachY (x : ℕ) (xm : x ∈ Y) : Walk D V (F i) x 1 := by
    rw [iv]
    exact .step (yv xm) (hit v vj x xm) (.refl _)
  have ycard : Y.card+1=r := en
  obtain ⟨s,sy,dead⟩ := exists_sink (c.free.mono_set yv) (card_pos.mp (by omega : 0<Y.card)) (by omega)
  have blind := c.blind onJ (by change 1+(g-q) < J.card; omega) (by omega : 1+1 ≤ q)
    (fun a am => Walk.step (yv sy) (hit a am s sy) (Walk.refl _))
  have sell : outN D V s=Z := by
    apply eq_of_subset_of_card_le _ (by change (T \ C).card ≤ _; change (T \ C).card=r at tn; exact tn.le.trans (rows.e _ (mem_sdiff.mp sy).1).1)
    intro x xo
    have edge := (mem_outN.mp xo).2
    have xc : x ∉ C := fun xm => blind x xm edge
    rcases mem_union.mp ((rows.e _ (mem_sdiff.mp sy).1).2 xo) with aje | xt
    · rcases mem_union.mp aje with aj | xe
      · rcases mem_union.mp aj with xa | xj
        · exact (noA ig (by decide : 1+1 ≤ 3) xa ((reachY s sy).snoc (H.sub _ xa) edge)).elim
        exact (xc (onJ xj)).elim
      exact (dead x (mem_sdiff.mpr ⟨xe,xc⟩) edge).elim
    exact mem_sdiff.mpr ⟨xt,xc⟩
  have close (k : ℕ) (jk : B+1 ≤ k) (kt : k ≤ B+3) (x : ℕ) (xm : x ∈ L k) :
      ∃ a < g, ∃ n ≤ 2, Walk D V (F a) x n := by
    by_cases xc : x ∈ C
    · obtain ⟨a,ag,rfl⟩ := c.rep xc
      exact ⟨a,ag,0,by decide,.refl _⟩
    rcases (show k=B+1 ∨ k=B+2 ∨ k=B+3 by omega) with eq | eq | eq
    · exact (xc (onJ (eq ▸ xm))).elim
    · exact ⟨i,ig,1,by decide,reachY x (mem_sdiff.mpr ⟨by simpa [E,T,eq] using xm,xc⟩)⟩
    have target : x ∈ outN D V s := sell.symm ▸ mem_sdiff.mpr ⟨by simpa [E,T,eq] using xm,xc⟩
    exact ⟨i,ig,2,by decide,(reachY s sy).snoc (mem_outN.mp target).1 (mem_outN.mp target).2⟩
  have subwindow : Window D V L q r (B+1) (B+3) := by
    refine ⟨H.free,H.sub,H.disj,fun k lo hi => H.lo k (by omega) (by omega),
      fun k lo hi => H.quota k (by omega) (by omega),?_⟩
    intro k lo hi x xm y yo
    obtain ⟨j,bj,jk,yj⟩ := H.step k (by omega) (by omega) x xm y yo
    obtain ⟨a,ag,n,n2,path⟩ := close k lo hi x xm
    refine ⟨j,?_,jk,yj⟩
    by_contra! low
    have ya : y ∈ A := by simpa [A,show j=B by omega] using yj
    exact noA ag (by omega) ya (path.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2)
  have shifted := ExtL1HeightThree.base_rows subwindow (by omega)
  apply cycle_starts_first c shifted (by omega) (by omega)
  · change r ≤ (L (B+2) \ C).card+1
    omega
  · change r ≤ (L (B+3) \ C).card+1
    omega
  · change r ≤ (L (B+4) \ C).card+1
    omega
  change g+(J \ C).card+(L (B+2) \ C).card+(L (B+3) \ C).card+(L (B+4) \ C).card+1 ≤ q+3*r
  rw [j0,card_empty]
  omega

/-- No shortest auxiliary cycle with second-shell minimum can witness a
failed height-four window when the base is flat and r≥11. -/
theorem raised_impossible {D : CH.Digraph} {V C : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r B g : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (H : Window D V L q r B (B + 4)) (r11 : 11 ≤ r)
    (slack : r + 5 ≤ q) (flat : (L B).card = r) (low : Disjoint C (L B))
    (cross : ∀ i, B + 1 < i → i ≤ B + 4 → r ≤ (L i \ C).card + 1)
    (size : g + (∑ i ∈ Icc B (B + 4), (L i \ C).card) + 1 ≤ q + 4 * r) : False := by
  classical
  have eq := sdiff_eq_left.mpr low.symm
  rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
    sum_Icc_succ_top (by omega)] at size
  simp only [Icc_self,sum_singleton,Nat.add_assoc,Nat.reduceAdd] at size
  rw [eq,flat] at size
  have en := cross (B+2) (by omega) (by omega)
  have tn := cross (B+3) (by omega) (by omega)
  have un := cross (B+4) (by omega) (by omega)
  have gq := c.long
  by_cases small : (L (B+3) \ C).card < r
  · exact raised_small_fourth (h := 4) c (ExtL1HeightThree.base_rows H (by omega))
      (by decide) (by omega) slack flat en small (by omega)
  have zero : L (B+1) \ C=∅ := card_eq_zero.mp (by omega)
  exact raised_spill c H r11 slack (by omega) flat (sdiff_eq_empty_iff_subset.mp zero) (by omega)
    (by omega) (by omega)

#print axioms raised_impossible
end LeanCH.BR.ExtL1FourRaised
