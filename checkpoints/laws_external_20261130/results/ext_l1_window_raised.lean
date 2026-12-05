import checkpoints.laws_external_20261130.results.ext_l1_window_cases

namespace LeanCH.BR.ExtL1Cases
open Finset BRq2 BRq3 ExtL1Geometry
variable {D : CH.Digraph} {V C A B E T : Finset ℕ} {q g r : ℕ} {F : ℕ → ℕ}

/-- A short edge from the cycle cannot land in an acyclic size-r layer
whose rows must point into that layer or back to the cycle. -/
theorem no_drop_into_flat (c : Circuit D V C q g F) (r5 : 5 ≤ r) (rq : r ≤ q) (g1 : g = q + 1)
    (av : A ⊆ V) (an : A.card = r) (rows : ∀ a ∈ A, r ≤ (outN D V a).card ∧ outN D V a ⊆ A ∪ C) :
    ∀ y ∈ C, ∀ a ∈ A, D y a ≠ true := by
  intro y yc a aa ya
  obtain ⟨i,ig,rfl⟩ := c.rep yc
  have path : Walk D V (F i) a 1 := .step (av aa) ya (.refl _)
  have cap := c.out_cap ig (by omega : 1+1 ≤ q) path
  have pay := pay_off (rows a aa).1 (rows a aa).2
  let U := outN D A a
  have ua : U ⊆ A := fun _ m => (mem_outN.mp m).1
  have size := card_le_card ua
  have small : U.card ≤ q := size.trans (an.le.trans rq)
  have big : r ≤ U.card+2 := by change r ≤ (outN D A a).card+2; omega
  obtain ⟨z,zu,sink⟩ := exists_sink (c.free.mono_set (ua.trans av)) (card_pos.mp (by omega : 0 < U.card)) small
  have za := ua zu
  have az := (mem_outN.mp zu).2
  have zcap := c.out_cap ig (by omega : (1+1)+1 ≤ q) (path.snoc (av za) az)
  have zpay := pay_off (rows z za).1 (rows z za).2
  have sep : Disjoint U (outN D A z) := disjoint_left.mpr (fun x xu xo => sink x xu (mem_outN.mp xo).2)
  have cut : U ∪ outN D A z ⊆ A.erase a := by
    intro x xm
    rcases mem_union.mp xm with xu | xz
    · refine mem_erase.mpr ⟨?_,ua xu⟩
      rintro rfl
      exact c.free x 1 (by decide) (by omega) (.step (av aa) (mem_outN.mp xu).2 (.refl _))
    refine mem_erase.mpr ⟨?_,(mem_outN.mp xz).1⟩
    rintro rfl
    exact c.free x 2 (by decide) (by omega) (.step (av za) az (.step (av aa) (mem_outN.mp xz).2 (.refl _)))
  have limited := card_le_card cut
  rw [card_union_of_disjoint sep,card_erase_of_mem aa] at limited
  omega

/-- If the lowest cycle layer is the second one, every member of that
layer lies on the cycle. Complete rows to the following off-cycle segment
force a short return or an undersized row. -/
theorem cycle_starts_second (c : Circuit D V C q g F) (h : Rows D V A B E T r)
    (r5 : 5 ≤ r) (slack : r + 1 ≤ q) (g1 : g = q + 1) (an : A.card = r)
    (onB : B ⊆ C) (en : (E \ C).card + 1 = r) (tn : (T \ C).card < r) : False := by
  let Y := E\C
  have yv : Y ⊆ V := sdiff_subset.trans h.ev
  have bn := h.bl
  have noLow := no_drop_into_flat c r5 (by omega) g1 h.av an (fun a aa => by
    obtain ⟨deg,row⟩ := h.a a aa
    exact ⟨deg,row.trans (union_subset_union subset_rfl onB)⟩)
  have hit (b : ℕ) (bb : b ∈ B) : ∀ z ∈ Y, D b z=true := by
    apply complete c (by omega) (onB bb) (h.b b bb).1 _ (by change (E\C).card+_ ≤ r; omega)
    intro z zo
    rcases mem_union.mp ((h.b b bb).2 zo) with ab | ze
    · rcases mem_union.mp ab with za | zb
      · exact (noLow b (onB bb) z za (mem_outN.mp zo).2).elim
      exact mem_union_right _ (onB zb)
    by_cases zc : z ∈ C
    · exact mem_union_right _ zc
    exact mem_union_left _ (mem_sdiff.mpr ⟨ze,zc⟩)
  obtain ⟨z,zy,sink⟩ := exists_sink (c.free.mono_set yv)
    (card_pos.mp (by change 0 < (E\C).card; omega)) (by change (E\C).card ≤ q; omega)
  have blind := c.blind onB (by omega : 1+(g-q) < B.card) (by omega : 1+1 ≤ q)
    (fun b bb => Walk.step (yv zy) (hit b bb z zy) (Walk.refl _))
  have noA (a : ℕ) (aa : a ∈ A) (edge : D z a=true) : False := by
    have noC := c.blind onB (by omega : 2+(g-q) < B.card) (by omega : 2+1 ≤ q)
      (fun b bb => Walk.step (yv zy) (hit b bb z zy) (Walk.step (h.av aa) edge (Walk.refl _)))
    have row := h.a a aa
    have sub : outN D V a ⊆ A := by
      intro x xo
      exact (mem_union.mp (row.2 xo)).resolve_right (fun xb => noC x (onB xb) (mem_outN.mp xo).2)
    have eq := eq_of_subset_of_card_le sub (an.le.trans row.1)
    exact c.free a 1 (by decide) (by omega) (.step (h.av aa) (mem_outN.mp (eq.symm ▸ aa)).2 (.refl _))
  have row := h.e z (mem_sdiff.mp zy).1
  have sub : outN D V z ⊆ T\C := by
    intro x xo
    have edge := (mem_outN.mp xo).2
    have xc : x ∉ C := fun xm => blind x xm edge
    rcases mem_union.mp (row.2 xo) with abe | xt
    · rcases mem_union.mp abe with ab | xe
      · rcases mem_union.mp ab with xa | xb
        · exact (noA x xa edge).elim
        exact (xc (onB xb)).elim
      exact (sink x (mem_sdiff.mpr ⟨xe,xc⟩) edge).elim
    exact mem_sdiff.mpr ⟨xt,xc⟩
  exact (Nat.not_le_of_gt tn) (row.1.trans (card_le_card sub))

#print axioms no_drop_into_flat
#print axioms cycle_starts_second
end LeanCH.BR.ExtL1Cases
