import checkpoints.laws_external_20261130.results.ext_d3_exact_dominance
import checkpoints.laws_external_20261130.results.ext_dense_private_children
import checkpoints.laws_external_20261130.results.ext_strict_core_donors

namespace LeanCH.BR.ExtD3Dominance
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtDensePrivateChildren

/-- At degree q+1, a sinkless first shell would give each row one internal
head and one missed second-shell vertex. Private third-shell children
make the required incidence counts impossible. -/
theorem sink_first_subdiagonal {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (gr : ExactGrowth D V q r) (free : QFree D V q) (order : V.card = q * r+1)
    (q3 : 3 ≤ q) (eqr : r = q + 1) : SinkRows D V := by
  classical
  intro v hv
  let A := bfs D V v 1
  let B := bfs D V v 2
  let C := bfs D V v 3
  have az : A=outN D V v := first free (by omega) hv
  rw [←az]
  have av : A ⊆ V := bfs_sub hv _
  have bv : B ⊆ V := bfs_sub hv _
  have cv : C ⊆ V := bfs_sub hv _
  have aN : A.card=r := width gr hv (by decide) (by omega)
  have bN : B.card=r := width gr hv (by decide) (by omega)
  have cN : C.card=r := width gr hv (by decide) (by omega)
  have ab : Disjoint A B := bfs_disj 1 2 (by decide)
  have ac : Disjoint A C := bfs_disj 1 3 (by decide)
  have bc : Disjoint B C := bfs_disj 2 3 (by decide)
  have regular {y} (yv : y ∈ V) : (outN D V y).card=r := by
    rw [←first free (by omega) yv]; exact width gr yv le_rfl (by omega)
  have revRegular {y} (yv : y ∈ V) : (outN (rev D) V y).card=r := by
    rw [←first free.reverse (by omega) yv]
    exact width (gr.reverse free order) yv le_rfl (by omega)
  have noRoot {j y} (yj : y ∈ bfs D V v j) (lim : j+1 ≤ q) : D y v ≠ true := by
    intro edge
    exact free v _ (by omega) lim ((bfs_depth j y yj).snoc hv edge)
  have early (a : ℕ) (aa : a ∈ A) : outN D V a ⊆ A ∪ B := by
    intro x xo
    obtain ⟨i,it,xi⟩ := bfs_step free hv 1 le_rfl (by omega) a aa x xo
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl
    · rw [bfs_zero,mem_singleton] at xi
      exact (noRoot aa (by omega) (xi ▸ (mem_outN.mp xo).2)).elim
    · exact mem_union_left _ xi
    exact mem_union_right _ xi
  have later (b : ℕ) (bb : b ∈ B) : outN D V b ⊆ A ∪ B ∪ C := by
    intro x xo
    obtain ⟨i,it,xi⟩ := bfs_step free hv 2 (by decide) (by omega) b bb x xo
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl | rfl | rfl | rfl
    · rw [bfs_zero,mem_singleton] at xi
      exact (noRoot bb q3 (xi ▸ (mem_outN.mp xo).2)).elim
    · exact mem_union_left _ (mem_union_left _ xi)
    · exact mem_union_left _ (mem_union_right _ xi)
    exact mem_union_right _ xi
  have aNe : A.Nonempty := card_pos.mp (by omega)
  by_contra! bad
  have pos (a : ℕ) (aa : a ∈ A) : 1 ≤ (outN D A a).card := by
    obtain ⟨z,za,edge⟩ := bad a aa
    exact card_pos.mpr ⟨z,mem_outN.mpr ⟨za,edge⟩⟩
  have quota := ExtStrictCoreDonors.strict_core_donors (by omega : 1 ≤ q) (free.mono_set av) aNe pos (by omega)
  have all := eq_of_subset_of_card_le (filter_subset (fun a => (outN D A a).card=1) A) (by omega)
  have internal (a : ℕ) (aa : a ∈ A) : (outN D A a).card=1 := by
    have mem : a ∈ A.filter (fun z => (outN D A z).card=1) := all.symm ▸ aa
    exact (mem_filter.mp mem).2
  have missing (a : ℕ) (aa : a ∈ A) : (B \ outN D B a).card=1 := by
    have joined : outN D V a = outN D A a ∪ outN D B a := by
      ext x
      constructor
      · intro xo
        rcases mem_union.mp (early a aa xo) with xa | xb
        · exact mem_union_left _ (mem_outN.mpr ⟨xa,(mem_outN.mp xo).2⟩)
        exact mem_union_right _ (mem_outN.mpr ⟨xb,(mem_outN.mp xo).2⟩)
      · intro xo
        rcases mem_union.mp xo with xa | xb
        · exact mem_outN.mpr ⟨av (mem_outN.mp xa).1,(mem_outN.mp xa).2⟩
        exact mem_outN.mpr ⟨bv (mem_outN.mp xb).1,(mem_outN.mp xb).2⟩
    have sep := ab.mono (show outN D A a ⊆ A from fun _ hx => (mem_outN.mp hx).1)
      (show outN D B a ⊆ B from fun _ hx => (mem_outN.mp hx).1)
    have count := regular (av aa)
    rw [joined,card_union_of_disjoint sep,internal a aa] at count
    have part := card_sdiff_add_card_eq_card (show outN D B a ⊆ B from fun _ hx => (mem_outN.mp hx).1)
    omega
  let M := B.filter (fun b => ∃ a ∈ A, D a b ≠ true)
  let G := fun b => C.filter (fun x => ∀ y ∈ B, D y x=true → y=b)
  have mB : M ⊆ B := filter_subset _ _
  have mNe : M.Nonempty := by
    obtain ⟨a,aa⟩ := aNe
    obtain ⟨b,bm⟩ := card_pos.mp (by rw [missing a aa]; decide : 0 < (B \ outN D B a).card)
    obtain ⟨bb,notHead⟩ := mem_sdiff.mp bm
    exact ⟨b,mem_filter.mpr ⟨bb,a,aa,fun edge => notHead (mem_outN.mpr ⟨bb,edge⟩)⟩⟩
  have gc (b : ℕ) : G b ⊆ C := filter_subset _ _
  have full {b : ℕ} (bb : b ∈ B) (bm : b ∉ M) (a : ℕ) (aa : a ∈ A) : D a b=true := by
    by_contra no
    exact bm (mem_filter.mpr ⟨bb,a,aa,no⟩)
  have parent {b c : ℕ} (cg : c ∈ G b) : D b c=true := by
    obtain ⟨z,zb,zc⟩ := ExtFlatTopTail.bfs_parent hv (by decide : 1 ≤ 2) (gc b cg)
    exact (mem_filter.mp cg).2 z zb zc ▸ zc
  apply private_children_contradiction (D := D) (V := V) bN cN mNe G (fun b _ => gc b) _
    (fun _ _ _ cg => (mem_filter.mp cg).2) (fun _ _ _ cg => parent cg) mB _ (fun _ bb => (regular (bv bb)).ge)
  · intro b bm
    obtain ⟨bb,a0,a0a,a0miss⟩ := mem_filter.mp bm
    let S := A.filter (fun a => D a b ≠ true)
    have sA : S ⊆ A := filter_subset _ _
    obtain ⟨y,ya,yb⟩ := ExtFlatTopTail.bfs_parent hv (by decide : 1 ≤ 1) bb
    have omitsParent : S ⊆ A.erase y := by
      intro x xs
      refine mem_erase.mpr ⟨?_,sA xs⟩
      rintro rfl
      exact (mem_filter.mp xs).2 yb
    have sc := card_le_card omitsParent
    rw [card_erase_of_mem ya] at sc
    change S.card ≤ A.card-1 at sc
    have sNe : S.Nonempty := ⟨a0,mem_filter.mpr ⟨a0a,a0miss⟩⟩
    obtain ⟨a,as,sink⟩ := exists_sink (free.mono_set (sA.trans av)) sNe (by omega)
    have aa := sA as
    obtain ⟨a',a'a,aa'⟩ := bad a aa
    have a'b : D a' b=true := by
      by_contra no
      exact sink a' (mem_filter.mpr ⟨a'a,no⟩) aa'
    obtain ⟨z,za,az⟩ := bad a' a'a
    have rm : B \ outN D B a = {b} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨bb,fun h => (mem_filter.mp as).2 (mem_outN.mp h).2⟩))
      rw [missing a aa,card_singleton]
    have hits (x : ℕ) (xb : x ∈ B) (dif : x ≠ b) : D a x=true := by
      by_contra no
      have got : x ∈ B \ outN D B a := mem_sdiff.mpr ⟨xb,fun h => no (mem_outN.mp h).2⟩
      rw [rm,mem_singleton] at got
      exact dif got
    have n1 : a ≠ a' := by
      rintro rfl
      exact free a 1 (by decide) (by omega) (.step (av aa) aa' (.refl _))
    have n2 : a' ≠ z := by
      rintro rfl
      exact free _ 1 (by decide) (by omega) (.step (av a'a) az (.refl _))
    have n3 : a ≠ z := by
      rintro rfl
      exact free a 2 (by decide) (by omega) (.step (av a'a) aa' (.step (av aa) az (.refl _)))
    let A3 : Finset ℕ := {a,a',z}
    have incl : A3 ⊆ A := insert_subset aa (insert_subset a'a (singleton_subset_iff.mpr za))
    apply two_children (A3 := A3) (ball := ball D V a 2) (by simp [A3,n1,n2,n3])
      bN cN (by rw [gr a (av aa) 2 (by omega)]; omega) (gc b)
      (ab.mono_left incl) (ac.mono_left incl) bc _ _ _
    · intro x xm
      simp only [A3,mem_insert,mem_singleton] at xm
      rcases xm with rfl | rfl | rfl
      · exact self_mem_ball (av aa)
      · exact mem_ball.mpr ⟨av a'a,1,by decide,.step (av a'a) aa' (.refl _)⟩
      exact mem_ball.mpr ⟨av za,2,le_rfl,.step (av a'a) aa' (.step (av za) az (.refl _))⟩
    · intro x xb
      by_cases same : x=b
      · subst x
        exact mem_ball.mpr ⟨bv bb,2,le_rfl,.step (av a'a) aa' (.step (bv bb) a'b (.refl _))⟩
      exact mem_ball.mpr ⟨bv xb,1,by decide,.step (bv xb) (hits x xb same) (.refl _)⟩
    · intro x xm
      obtain ⟨xc,ng⟩ := mem_sdiff.mp xm
      have another : ∃ y ∈ B, D y x=true ∧ y ≠ b := by
        by_contra! no
        exact ng (mem_filter.mpr ⟨xc,no⟩)
      obtain ⟨y,yb,edge,ne⟩ := another
      exact mem_ball.mpr ⟨cv xc,2,le_rfl,.step (bv yb) (hits y yb ne) (.step (cv xc) edge (.refl _))⟩
  · intro x xb xm y yo
    rcases mem_union.mp (later x xb yo) with ab' | cy
    · rcases mem_union.mp ab' with ya | yb
      · exact (free x 2 (by decide) (by omega) (.step (av ya) (mem_outN.mp yo).2
          (.step (bv xb) (full xb xm y ya) (.refl _)))).elim
      by_cases ym : y ∈ M
      · exact mem_union_left _ ym
      have sat : A=outN (rev D) V y := eq_of_subset_of_card_le
        (fun a aa => mem_outN.mpr ⟨av aa,full yb ym a aa⟩) (by rw [revRegular (bv yb),aN])
      have hit : x ∈ outN (rev D) V y := mem_outN.mpr ⟨bv xb,(mem_outN.mp yo).2⟩
      exact (disjoint_left.mp ab (sat.symm ▸ hit) xb).elim
    exact mem_union_right _ cy

theorem law_D_first_subdiagonal {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (gr : ExactGrowth D V q (q + 1)) (free : QFree D V q) (order : V.card = q * (q + 1) + 1)
    (q3 : 3 ≤ q) : DominatingRows D V ∧ DominatingRows (rev D) V := by
  have back := gr.reverse free order
  exact ⟨incoming_of_sink_rows (D := rev D) back free.reverse order (by omega)
      (sink_first_subdiagonal back free.reverse order q3 rfl),
    incoming_of_sink_rows gr free order (by omega) (sink_first_subdiagonal gr free order q3 rfl)⟩

#print axioms sink_first_subdiagonal
#print axioms law_D_first_subdiagonal
end LeanCH.BR.ExtD3Dominance
