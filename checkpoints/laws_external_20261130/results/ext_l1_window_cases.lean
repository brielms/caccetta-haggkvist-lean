import checkpoints.laws_external_20261130.results.ext_l1_cycle_frame
import checkpoints.laws_external_20261130.results.ext_l1_cycle_geometry
import checkpoints.laws_external_20261130.results.ext_tight_dip_and_window

namespace LeanCH.BR.ExtL1Cases
open Finset BRq2 BRq3 ExtL1Geometry

structure Rows (D : CH.Digraph) (V A B E T : Finset ℕ) (r : ℕ) : Prop where
  av : A ⊆ V
  bv : B ⊆ V
  ev : E ⊆ V
  al : r ≤ A.card
  bl : r ≤ B.card
  el : r ≤ E.card
  a : ∀ x ∈ A, r ≤ (outN D V x).card ∧ outN D V x ⊆ A ∪ B
  b : ∀ x ∈ B, r ≤ (outN D V x).card ∧ outN D V x ⊆ A ∪ B ∪ E
  e : ∀ x ∈ E, r ≤ (outN D V x).card ∧ outN D V x ⊆ A ∪ B ∪ E ∪ T

variable {D : CH.Digraph} {V C A B E T : Finset ℕ} {q g r : ℕ} {F : ℕ → ℕ}

theorem pay_off {x : ℕ} {X : Finset ℕ} (deg : r ≤ (outN D V x).card)
    (row : outN D V x ⊆ X ∪ C) : r ≤ (outN D X x).card+(outN D V x ∩ C).card := by
  apply deg.trans ((card_le_card ?_).trans (card_union_le _ _))
  intro z zo
  rcases mem_union.mp (row zo) with zx | zc
  · exact mem_union_left _ (mem_outN.mpr ⟨zx,(mem_outN.mp zo).2⟩)
  exact mem_union_right _ (mem_inter.mpr ⟨zo,zc⟩)

theorem complete (c : Circuit D V C q g F) {a : ℕ} {X : Finset ℕ} (q1 : 1 ≤ q)
    (ac : a ∈ C) (deg : r ≤ (outN D V a).card) (row : outN D V a ⊆ X ∪ C)
    (price : X.card + (g - q) ≤ r) : ∀ z ∈ X, D a z=true := by
  obtain ⟨i,ig,rfl⟩ := c.rep ac
  have clip := c.out_cap ig q1 (.refl _)
  have pay := pay_off deg row
  have eq := eq_of_subset_of_card_le (show outN D X (F i) ⊆ X from fun _ h => (mem_outN.mp h).1) (by omega)
  exact fun z zm => (mem_outN.mp (eq.symm ▸ zm)).2

/-- The lowest cycle layer is A and the off-cycle part of E is small.
Two separated sources point to all but one vertex of the same set. -/
private theorem first_pair (c : Circuit D V C q g F) (h : Rows D V A B E T r)
    (r5 : 5 ≤ r) (slack : r + 1 ≤ q) (mid : (E \ C).card < r)
    (bc : r ≤ (B \ C).card + 1) (ec : r ≤ (E \ C).card + 1) (tc : r ≤ (T \ C).card + 1)
    (bill : g + (A \ C).card + (B \ C).card + (E \ C).card + (T \ C).card + 1 ≤ q + 3 * r) : False := by
  let X := (A\C) ∪ (B\C)
  let S := A ∩ C
  have cut := card_inter_add_card_sdiff A C
  have av := h.al
  have xa := card_union_le (A\C) (B\C)
  have xb := card_le_card (show B\C ⊆ X from subset_union_right)
  change X.card ≤ _ at xa
  have gq := c.long
  apply c.two (S := S) (X := X) (r := r) (by omega) (by omega) inter_subset_right
    (by change g-q+2 < (A∩C).card; omega)
    (union_subset (sdiff_subset.trans h.av) (sdiff_subset.trans h.bv)) (by omega) (by omega) (by omega) _ _
  · intro a as
    obtain ⟨aa,_⟩ := mem_inter.mp as
    refine ⟨(h.a a aa).1,?_⟩
    intro z zo
    have loc := (h.a a aa).2 zo
    by_cases zc : z ∈ C
    · exact mem_union_right _ zc
    rcases mem_union.mp loc with za | zb
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨za,zc⟩))
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨zb,zc⟩))
  · intro x xx blind
    have row : r ≤ (outN D V x).card ∧ outN D V x ⊆ A ∪ B ∪ E := by
      rcases mem_union.mp xx with xa | xb
      · have z := h.a x (mem_sdiff.mp xa).1
        exact ⟨z.1,z.2.trans subset_union_left⟩
      exact h.b x (mem_sdiff.mp xb).1
    by_contra! no
    have inc : outN D V x ⊆ E\C := by
      intro z zo
      have zc : z ∉ C := fun zm => blind z zm (mem_outN.mp zo).2
      rcases mem_union.mp (row.2 zo) with ab | ze
      · rcases mem_union.mp ab with za | zb
        · exact (no z (mem_union_left _ (mem_sdiff.mpr ⟨za,zc⟩)) (mem_outN.mp zo).2).elim
        exact (no z (mem_union_right _ (mem_sdiff.mpr ⟨zb,zc⟩)) (mem_outN.mp zo).2).elim
      exact mem_sdiff.mpr ⟨ze,zc⟩
    exact (Nat.not_le_of_gt mid) (row.1.trans (card_le_card inc))

/-- A one-vertex surplus at E makes sinks of B outside the cycle complete
to the r off-cycle vertices of E. Returns from E to B would close a cycle. -/
private theorem first_spill (c : Circuit D V C q g F) (h : Rows D V A B E T r)
    (r5 : 5 ≤ r) (slack : r + 1 ≤ q) (g1 : g = q + 1) (onA : A ⊆ C)
    (bn : (B \ C).card + 1 = r) (en : (E \ C).card = r) (tn : (T \ C).card < r) : False := by
  let Y := B\C
  let Z := E\C
  have yv : Y ⊆ V := sdiff_subset.trans h.bv
  have zv : Z ⊆ V := sdiff_subset.trans h.ev
  have av := h.al
  have hit (a : ℕ) (aa : a ∈ A) : ∀ y ∈ Y, D a y=true := by
    apply complete c (by omega) (onA aa) (h.a a aa).1 _ (by change (B\C).card+_ ≤ r; omega)
    intro y yo
    rcases mem_union.mp ((h.a a aa).2 yo) with ya | yb
    · exact mem_union_right _ (onA ya)
    by_cases yc : y ∈ C
    · exact mem_union_right _ yc
    exact mem_union_left _ (mem_sdiff.mpr ⟨yb,yc⟩)
  have blindY (y : ℕ) (yy : y ∈ Y) := c.blind onA (by omega : 1+(g-q) < A.card)
    (by omega : 1+1 ≤ q) (fun a aa => Walk.step (yv yy) (hit a aa y yy) (Walk.refl _))
  have sinkAll {s : ℕ} (sy : s ∈ Y) (sink : ∀ x ∈ Y, D s x ≠ true) : outN D V s=Z := by
    have row := h.b s (mem_sdiff.mp sy).1
    apply eq_of_subset_of_card_le _ (by change (E\C).card ≤ _; omega)
    intro z zo
    have zc : z ∉ C := fun zm => blindY s sy z zm (mem_outN.mp zo).2
    rcases mem_union.mp (row.2 zo) with ab | ze
    · rcases mem_union.mp ab with za | zb
      · exact (zc (onA za)).elim
      exact (sink z (mem_sdiff.mpr ⟨zb,zc⟩) (mem_outN.mp zo).2).elim
    exact mem_sdiff.mpr ⟨ze,zc⟩
  have yq : Y.card ≤ q := by change (B\C).card ≤ q; omega
  have yn : Y.Nonempty := card_pos.mp (by change 0 < (B\C).card; omega)
  obtain ⟨s,sy,sink⟩ := exists_sink (c.free.mono_set yv) yn yq
  have all := sinkAll sy sink
  have blindZ (z : ℕ) (zz : z ∈ Z) := c.blind onA (by omega : 2+(g-q) < A.card)
    (by omega : 2+1 ≤ q) (fun a aa => Walk.step (yv sy) (hit a aa s sy)
      (Walk.step (zv zz) (mem_outN.mp (all.symm ▸ zz)).2 (Walk.refl _)))
  have noReturn {x y : ℕ} (xz : x ∈ Z) (yy : y ∈ Y) : D x y ≠ true := by
    intro edge
    obtain ⟨rank,up⟩ := ExtTightDipAndWindow.exists_rank Y (c.free.mono_set yv) yq
    obtain ⟨t,tm,⟨n,nt,path⟩,dead⟩ := ExtUniformFar.Rch_sink yv up yy
    have eq := sinkAll (ExtUniformFar.Rch_sub tm) dead
    have count := card_le_card (ExtUniformFar.Rch_sub (D := D) (P := Y) (w := y))
    have ycard : Y.card+1=r := bn
    exact c.free x _ (by omega) (by omega) (.step (yv yy) edge (path.snoc (zv xz) (mem_outN.mp (eq.symm ▸ xz)).2))
  obtain ⟨z,zz,dead⟩ := exists_sink (c.free.mono_set zv) (card_pos.mp (by change 0 < (E\C).card; omega))
    (by change (E\C).card ≤ q; omega)
  have row := h.e z (mem_sdiff.mp zz).1
  have inc : outN D V z ⊆ T\C := by
    intro x xo
    have edge := (mem_outN.mp xo).2
    have xc : x ∉ C := fun xm => blindZ z zz x xm edge
    rcases mem_union.mp (row.2 xo) with abe | xt
    · rcases mem_union.mp abe with ab | xe
      · rcases mem_union.mp ab with xa | xb
        · exact (xc (onA xa)).elim
        exact (noReturn zz (mem_sdiff.mpr ⟨xb,xc⟩) edge).elim
      exact (dead x (mem_sdiff.mpr ⟨xe,xc⟩) edge).elim
    exact mem_sdiff.mpr ⟨xt,xc⟩
  exact (Nat.not_le_of_gt tn) (row.1.trans (card_le_card inc))

/-- The graph-theoretic work for a cycle whose lowest level is A. -/
theorem cycle_starts_first (c : Circuit D V C q g F) (h : Rows D V A B E T r)
    (r5 : 5 ≤ r) (slack : r + 1 ≤ q)
    (bc : r ≤ (B \ C).card + 1) (ec : r ≤ (E \ C).card + 1) (tc : r ≤ (T \ C).card + 1)
    (bill : g + (A \ C).card + (B \ C).card + (E \ C).card + (T \ C).card + 1 ≤ q + 3 * r) : False := by
  by_cases mid : (E\C).card < r
  · exact first_pair c h r5 slack mid bc ec tc bill
  have gq := c.long
  have empty : A\C = ∅ := card_eq_zero.mp (by omega)
  have onA : A ⊆ C := by
    intro a aa
    by_contra no
    have m := mem_sdiff.mpr ⟨aa,no⟩
    rw [empty] at m
    exact notMem_empty _ m
  exact first_spill c h r5 slack (by omega) onA (by omega) (by omega) (by omega)

#print axioms cycle_starts_first
end LeanCH.BR.ExtL1Cases
