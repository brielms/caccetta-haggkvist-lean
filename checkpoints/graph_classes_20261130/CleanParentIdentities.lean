import checkpoints.shen_extension.SharedArcPivotMerge

/-!
# Exact Inverse-Matrix Identities, Doubly-Clean Elimination, and Bipartite Merge Bounds
# for Single-Pivot Clean Parents

Extends `SharedArcPivotMerge` Part 3 at a stopped single-pivot puncture `U = X.V \ {a}` with a
clean fresh parent `t` (`∀ x ∈ U, X.D t x = true → X.D a x = true`, all `q ≥ 3`; zero `sorry`,
zero `native_decide`, standard axioms only):

1. **Exact six-block partition & puncture neighborhood (`clean_parent_block_structure`):**
   - Proves `N⁺_U(t) = H0` identically and `N⁻_U(t) = P0 ∪ Y`, pairwise disjointness of
     `{t}, P0, H0, H1, Y ⊆ rest a`, and `C₃`-forbidding of `H0 → P0`, `H1 → P0`, and `H0 → Y`.
2. **Exact inverse-matrix row & column difference laws (`clean_parent_row_diff_H`,
   `clean_parent_col_diff_H`, `clean_parent_H1_col_eq_and_Htt`):**
   - Canceling the rank-1 shift `J` in `(R_D - J) H = I` and `H (R_D - J) = I` yields:
     - `∀ j : X.V, q * ∑_{h ∈ H1} H h j - (q - 1) * H a j - H t j = δ_{a,j} - δ_{t,j}`,
     - `∀ i : X.V, q * ∑_{y ∈ Y} H i y - (q - 1) * H i t - H i a = δ_{i,t} - δ_{i,a}`,
     - `q * ∑_{h ∈ H1} H h a = H t a + 1`,
     - `H t t = q * (∑_{h ∈ H1} H h t - ∑_{y ∈ Y} H a y)` and `∑_{y ∈ Y} H a y ≤ ∑_{h ∈ H1} H h t`.
3. **Unconditional elimination of doubly-clean pivots (`clean_parent_no_clean_head`):**
   - No fresh head `h ∈ H1` can satisfy `∀ x ∈ U, X.D x h = true → X.D x a = true`.
4. **Bipartite subset-merge bounds (`clean_parent_bipartite_merge_bounds`,
   `clean_parent_spanning_merge_bounds`):**
   - `P0.Nonempty → (∑_{x ∈ P0} H x a) + (q + 1) * H t a + 1 ≤ ∑_j H j a` (and `1 < ∑_j H j a`),
   - `H0.Nonempty → (∑_{x ∈ H0} H a x) + q * H a t ≤ ∑_j H a j` and
     `(∑_{x ∈ H0} H a x) + 1 ≤ q * ∑_{x ∈ P0} H a x`,
   - `(∑_{x ∈ P0} H x a) + (∑_{y ∈ Y} H y a) + q * H t a ≤ ∑_j H j a` unconditionally.
5. **Singleton fresh-head row dominance (`clean_parent_single_H1_row_dom`):**
   - If `H1 = {h}`, then `0 < H h h` and `∀ j ∈ (rest a).erase t, (q - 1) * H a j < q * H h j`.
6. **Exact distance `q - 2` from `H1` to `Y` (`clean_parent_H1_Y_exact_dist`):**
   - Every `y ∈ Y` admits a walk of exact length `q - 2` from some `h ∈ H1` inside `U \ {t}`
     and admits no walk of length `< q - 2` from any `h ∈ H1` in all of `X.V`.
-/

namespace LeanCH.BR.CleanParentIdentities

open Finset Matrix BRq2 BRq3 BR45 WeightedSD FiniteCutInverse
open Closure Closure.ShortestCycleWeights Closure.SharedArcBarrier Closure.SharedArcComponentExchange
open Closure.FirstPacketBarrier Closure.MarkedCyclePeeling Closure.SharedArcPivotDetour
open Closure.SharedArcPivotMerge
open scoped Matrix

section Helpers

private lemma ne_of_arc {q n : ℕ} (X : Model q n) (hq : 2 ≤ q) {i j : X.V}
    (e : X.D i.val j.val = true) : i ≠ j :=
  fun eq => loopfree X.free (by omega) j.property (eq ▸ e)

private lemma mem_U_of_rest {V : Finset ℕ} {a i : V} (hi : i ∈ rest a) :
    i.val ∈ V.erase a.val :=
  mem_erase.mpr ⟨fun e => (mem_erase.mp hi).1 (Subtype.ext e), i.property⟩

private lemma rest_of_ne {V : Finset ℕ} {a i : V} (hne : i ≠ a) : i ∈ rest a :=
  mem_erase.mpr ⟨hne, mem_univ _⟩

private lemma native_of_old {D : CH.Digraph} {F : Family} {i j : ℕ}
    (h : graph D F i j = true) : D i j = true :=
  (mem_col.mp (active.mp h).choose_spec).2.2.2

private lemma sum_rest_filter_eq_mass_local {U V : Finset ℕ} {a : V}
    (hU : U = V.erase a.val) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℚ) (g : V → ℝ) (S : ℝ)
    (hmatch : ∀ i : V, i ≠ a → (f i.val : ℝ) = g i / S) :
    (mass (U.filter P) f : ℝ) = (∑ i ∈ (rest a).filter (fun i : V => P i.val), g i) / S := by
  rw [mass, Rat.cast_sum, sum_div]
  refine Finset.sum_bij (fun x hx => (⟨x, (mem_erase.mp (hU ▸ (mem_filter.mp hx).1)).2⟩ : V))
    ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxU, hP⟩ := mem_filter.mp hx
    rw [hU] at hxU
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => (mem_erase.mp hxU).1 (congrArg Subtype.val e),
      mem_univ _⟩, hP⟩
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro i hi
    obtain ⟨hirest, hP⟩ := mem_filter.mp hi
    have hne : i.val ≠ a.val := fun e => (mem_erase.mp hirest).1 (Subtype.ext e)
    exact ⟨i.val, mem_filter.mpr ⟨hU ▸ mem_erase.mpr ⟨hne, i.property⟩, hP⟩, rfl⟩
  · intro x hx
    have hxU := hU ▸ (mem_filter.mp hx).1
    exact hmatch ⟨x, (mem_erase.mp hxU).2⟩ (fun e => (mem_erase.mp hxU).1 (congrArg Subtype.val e))

private lemma mulVec_realMatrix_apply {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (i : V) (v : V → ℝ) :
    (realMatrix q D V *ᵥ v) i = v i + (q : ℝ) * ∑ j ∈ univ.filter (fun j : V => D i j = true), v j := by
  classical
  simp only [mulVec, dotProduct, realMatrix_entry, add_mul, ite_mul, one_mul, zero_mul,
    sum_add_distrib, sum_ite_eq, mem_univ, ite_true, mul_sum, sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hd : D i j = true <;> simp [hd]

private lemma vecMul_realMatrix_apply {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (v : V → ℝ) (j : V) :
    (v ᵥ* realMatrix q D V) j = v j + (q : ℝ) * ∑ i ∈ univ.filter (fun i : V => D i j = true), v i := by
  classical
  simp only [vecMul, dotProduct, realMatrix_entry, mul_add, mul_ite, mul_one, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true, mul_sum, sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hd : D i j = true <;> simp [hd, mul_comm]

end Helpers

/-! ### Section 1: Six-Block Partition and Exact Puncture Neighborhoods -/

/-- At a stopped single-pivot puncture `U = X.V \ {a}` with clean fresh parent `t`,
the puncture out-neighborhood of `t` is identically `H0`, the puncture in-neighborhood of `t`
is `P0 ∪ Y`, the five blocks `{t}, P0, H0, H1, Y` are pairwise disjoint inside `rest a`, and
`C₃`-freeness forbids all arcs `H0 → P0`, `H1 → P0`, and `H0 → Y`. -/
theorem clean_parent_block_structure {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B} (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {t : X.V} (ft : Fresh X F (t, a))
    (clean : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true) :
    let P0 := (rest a).filter (fun x : X.V => graph X.D F x a = true)
    let H0 := (rest a).filter (fun x : X.V => graph X.D F a x = true)
    let H1 := (rest a).filter (fun h : X.V => X.D a h = true ∧ graph X.D F a h = false)
    let Y := (rest a).filter (fun y : X.V => X.D y t = true ∧ graph X.D F y a = false)
    ((rest a).filter (fun j : X.V => X.D t j = true) = H0) ∧
    ((rest a).filter (fun j : X.V => X.D j t = true) = P0 ∪ Y) ∧
    (t ∉ P0 ∧ t ∉ H0 ∧ t ∉ H1 ∧ t ∉ Y) ∧
    (Disjoint P0 H0 ∧ Disjoint P0 H1 ∧ Disjoint P0 Y ∧
     Disjoint H0 H1 ∧ Disjoint H0 Y ∧ Disjoint H1 Y) ∧
    (∀ x ∈ H0, ∀ p ∈ P0, X.D x p = false) ∧
    (∀ h ∈ H1, ∀ p ∈ P0, X.D h p = false) ∧
    (∀ x ∈ H0, ∀ y ∈ Y, X.D x y = false) := by
  classical
  intro P0 H0 H1 Y
  have two : 2 ≤ q := by omega
  have hta_ne : t ≠ a := ne_of_arc X two ft.2.2.1
  have htU : t.val ∈ X.V.erase a.val := mem_erase.mpr ⟨fun e => hta_ne (Subtype.ext e), t.property⟩
  obtain ⟨_, sat, _, _⟩ := (SharedArcPivot.alternatives X two small step least multi edge).resolve_left no
  have cross := SharedArcPivotPaths.crossed X two small step least multi edge no
  have hP0_to_t : ∀ x ∈ P0, X.D x t = true := by
    intro x hx
    obtain ⟨xrest, xold⟩ := mem_filter.mp hx
    have hxt_ne : t.val ≠ x.val := fun e =>
      Bool.noConfusion (ft.2.2.2.symm.trans (by simpa [e] using xold))
    exact SharedArcPivotGate.forced_parent X.free sat a.property htU (mem_U_of_rest xrest)
      hxt_ne (native_of_old xold) clean (by omega)
  have hout_t : (rest a).filter (fun j : X.V => X.D t j = true) = H0 := by
    ext j
    simp only [mem_filter, H0]
    constructor
    · rintro ⟨jrest, htj⟩
      have haj : X.D a j = true := clean j.val (mem_U_of_rest jrest) htj
      refine ⟨jrest, ?_⟩
      cases hjF : graph X.D F a j
      · have fh : Fresh X F (a, j) := ⟨a.property, j.property, haj, hjF⟩
        have habs := (SharedArcPivotChoice.stopped_rectangle X two small step least stop multi edge no ft fh).1
        exact absurd htj (by simp [habs])
      · rfl
    · rintro ⟨jrest, hjold⟩
      exact ⟨jrest, cross t j ft.2.2.1 (native_of_old hjold) (by simp [ft.2.2.2, hjold])⟩
  have hin_t : (rest a).filter (fun j : X.V => X.D j t = true) = P0 ∪ Y := by
    ext j
    simp only [mem_filter, mem_union, P0, Y]
    constructor
    · rintro ⟨jrest, hjt⟩
      cases hjF : graph X.D F j a
      · exact Or.inr ⟨jrest, hjt, rfl⟩
      · exact Or.inl ⟨jrest, rfl⟩
    · rintro (⟨jrest, hjold⟩ | ⟨jrest, hjt, _⟩)
      · exact ⟨jrest, hP0_to_t j (mem_filter.mpr ⟨jrest, hjold⟩)⟩
      · exact ⟨jrest, hjt⟩
  have noC2 {u v : X.V} (h1 : X.D u v = true) (h2 : X.D v u = true) : False :=
    X.free u.val 2 (by decide) two (.step v.property h1 (.step u.property h2 (.refl _)))
  have noC3 {u v w : X.V} (h1 : X.D u v = true) (h2 : X.D v w = true) (h3 : X.D w u = true) : False :=
    X.free u.val 3 (by decide) hq (.step v.property h1 (.step w.property h2 (.step u.property h3 (.refl _))))
  have htNotP0 : t ∉ P0 := fun hm => Bool.noConfusion (ft.2.2.2.symm.trans (mem_filter.mp hm).2)
  have htNotH0 : t ∉ H0 := fun hm => noC2 ft.2.2.1 (native_of_old (mem_filter.mp hm).2)
  have htNotH1 : t ∉ H1 := fun hm => noC2 ft.2.2.1 (mem_filter.mp hm).2.1
  have htNotY : t ∉ Y := fun hm => loopfree X.free (by omega) t.property (mem_filter.mp hm).2.1
  have hdP0H0 : Disjoint P0 H0 := disjoint_left.mpr fun x h1 h2 =>
    noC2 (native_of_old (mem_filter.mp h1).2) (native_of_old (mem_filter.mp h2).2)
  have hdP0H1 : Disjoint P0 H1 := disjoint_left.mpr fun x h1 h2 =>
    noC2 (native_of_old (mem_filter.mp h1).2) (mem_filter.mp h2).2.1
  have hdP0Y : Disjoint P0 Y := disjoint_left.mpr fun x h1 h2 =>
    Bool.noConfusion ((mem_filter.mp h2).2.2.symm.trans (mem_filter.mp h1).2)
  have hdH0H1 : Disjoint H0 H1 := disjoint_left.mpr fun x h1 h2 =>
    Bool.noConfusion ((mem_filter.mp h2).2.2.symm.trans (mem_filter.mp h1).2)
  have hdH0Y : Disjoint H0 Y := disjoint_left.mpr fun x h1 h2 =>
    noC2 (cross t x ft.2.2.1 (native_of_old (mem_filter.mp h1).2) (by simp [ft.2.2.2, (mem_filter.mp h1).2]))
      (mem_filter.mp h2).2.1
  have hdH1Y : Disjoint H1 Y := disjoint_left.mpr fun x h1 h2 =>
    noC3 ft.2.2.1 (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
  have hnoH0P0 : ∀ x ∈ H0, ∀ p ∈ P0, X.D x p = false := fun x hx p hp =>
    Bool.eq_false_iff.mpr fun hxp =>
      noC3 (native_of_old (mem_filter.mp hx).2) hxp (native_of_old (mem_filter.mp hp).2)
  have hnoH1P0 : ∀ h ∈ H1, ∀ p ∈ P0, X.D h p = false := fun h hh p hp =>
    Bool.eq_false_iff.mpr fun hhp =>
      noC3 (mem_filter.mp hh).2.1 hhp (native_of_old (mem_filter.mp hp).2)
  have hnoH0Y : ∀ x ∈ H0, ∀ y ∈ Y, X.D x y = false := fun x hx y hy =>
    Bool.eq_false_iff.mpr fun hxy =>
      noC3 (cross t x ft.2.2.1 (native_of_old (mem_filter.mp hx).2) (by simp [ft.2.2.2, (mem_filter.mp hx).2]))
        hxy (mem_filter.mp hy).2.1
  exact ⟨hout_t, hin_t, ⟨htNotP0, htNotH0, htNotH1, htNotY⟩,
    ⟨hdP0H0, hdP0H1, hdP0Y, hdH0H1, hdH0Y, hdH1Y⟩, hnoH0P0, hnoH1P0, hnoH0Y⟩

/-! ### Section 2: Exact Inverse-Matrix Row and Column Difference Identities -/

/-- **Exact row-difference identity for `H = (R_D - J)⁻¹` at a clean parent `t`:**
subtracting row `t` from row `a` of `(R_D - J) H = I` cancels the rank-1 shift `J H`
identically and yields `q * ∑_{h ∈ H1} H h j - (q - 1) * H a j - H t j = δ_{a,j} - δ_{t,j}`
for *every* vertex `j ∈ X.V`. -/
theorem clean_parent_row_diff_H {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B} (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {H : Matrix X.V X.V ℝ} (inv : CommonInverse (realMatrix q X.D X.V) H)
    {t : X.V} (ft : Fresh X F (t, a))
    (clean : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true)
    (j : X.V) :
    let H1 := (rest a).filter (fun h : X.V => X.D a h = true ∧ graph X.D F a h = false)
    (q : ℝ) * (∑ h ∈ H1, H h j) - ((q : ℝ) - 1) * H a j - H t j =
      (if a = j then (1 : ℝ) else 0) - (if t = j then (1 : ℝ) else 0) := by
  classical
  intro H1
  have two : 2 ≤ q := by omega
  let H0 := (rest a).filter (fun x : X.V => graph X.D F a x = true)
  obtain ⟨hout_t, _, _, ⟨_, _, _, hdH0H1, _, _⟩, _, _, _⟩ :=
    clean_parent_block_structure X hq small step least stop multi edge no ft clean
  have eq_a : (excess (realMatrix q X.D X.V) *ᵥ (fun k => H k j)) a = (if a = j then (1 : ℝ) else 0) := by
    have h1 := congrArg (fun M : Matrix X.V X.V ℝ => M a j) inv.right
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply] using h1
  have eq_t : (excess (realMatrix q X.D X.V) *ᵥ (fun k => H k j)) t = (if t = j then (1 : ℝ) else 0) := by
    have h1 := congrArg (fun M : Matrix X.V X.V ℝ => M t j) inv.right
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply] using h1
  rw [mulVec_excess, mulVec_realMatrix_apply] at eq_a eq_t
  have hfilter_a : univ.filter (fun k : X.V => X.D a k = true) = H0 ∪ H1 := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_union, H0, H1, rest, mem_erase]
    constructor
    · intro hak
      have hne : k ≠ a := (ne_of_arc X two hak).symm
      cases hkF : graph X.D F a k
      · exact Or.inr ⟨⟨hne, trivial⟩, hak, rfl⟩
      · exact Or.inl ⟨⟨hne, trivial⟩, rfl⟩
    · rintro (⟨_, hkold⟩ | ⟨_, hak, _⟩)
      · exact native_of_old hkold
      · exact hak
  have hfilter_t : univ.filter (fun k : X.V => X.D t k = true) = insert a H0 := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro htk
      by_cases hka : k = a
      · exact Or.inl hka
      · right
        dsimp only [H0]
        rw [← hout_t]
        exact mem_filter.mpr ⟨rest_of_ne hka, htk⟩
    · rintro (rfl | hkH0)
      · exact ft.2.2.1
      · dsimp only [H0] at hkH0
        rw [← hout_t] at hkH0
        exact (mem_filter.mp hkH0).2
  have haNotH0 : a ∉ H0 := fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
  rw [hfilter_a, sum_union hdH0H1] at eq_a
  rw [hfilter_t, sum_insert haNotH0] at eq_t
  linarith

/-- **Exact column-difference identity for `H = (R_D - J)⁻¹` at a clean parent `t`:**
subtracting column `a` from column `t` of `H (R_D - J) = I` cancels `H J` identically and yields
`q * ∑_{y ∈ Y} H i y - (q - 1) * H i t - H i a = δ_{i,t} - δ_{i,a}` for *every* `i ∈ X.V`. -/
theorem clean_parent_col_diff_H {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B} (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {H : Matrix X.V X.V ℝ} (inv : CommonInverse (realMatrix q X.D X.V) H)
    {t : X.V} (ft : Fresh X F (t, a))
    (clean : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true)
    (i : X.V) :
    let Y := (rest a).filter (fun y : X.V => X.D y t = true ∧ graph X.D F y a = false)
    (q : ℝ) * (∑ y ∈ Y, H i y) - ((q : ℝ) - 1) * H i t - H i a =
      (if i = t then (1 : ℝ) else 0) - (if i = a then (1 : ℝ) else 0) := by
  classical
  intro Y
  have two : 2 ≤ q := by omega
  let P0 := (rest a).filter (fun x : X.V => graph X.D F x a = true)
  obtain ⟨_, hin_t, ⟨htNotP0, _, _, _⟩, ⟨_, _, hdP0Y, _, _, _⟩, _, _, _⟩ :=
    clean_parent_block_structure X hq small step least stop multi edge no ft clean
  have huniq : ∀ u : X.V, Fresh X F (u, a) → u = t := fun u fu =>
    SharedArcPivotGate.clean_parent_only X hq small step least stop multi edge no ft clean fu
  have hinv_left := mul_eq_one_comm.mp inv.right
  have eq_a : ((fun k => H i k) ᵥ* excess (realMatrix q X.D X.V)) a = (if i = a then (1 : ℝ) else 0) := by
    have h1 := congrArg (fun M : Matrix X.V X.V ℝ => M i a) hinv_left
    simpa [Matrix.mul_apply, vecMul, dotProduct, Matrix.one_apply] using h1
  have eq_t : ((fun k => H i k) ᵥ* excess (realMatrix q X.D X.V)) t = (if i = t then (1 : ℝ) else 0) := by
    have h1 := congrArg (fun M : Matrix X.V X.V ℝ => M i t) hinv_left
    simpa [Matrix.mul_apply, vecMul, dotProduct, Matrix.one_apply] using h1
  rw [vecMul_excess, vecMul_realMatrix_apply] at eq_a eq_t
  have hfilter_a : univ.filter (fun k : X.V => X.D k a = true) = insert t P0 := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, P0, rest, mem_erase]
    constructor
    · intro hka
      have hne : k ≠ a := ne_of_arc X two hka
      cases hkF : graph X.D F k a
      · exact Or.inl (huniq k ⟨k.property, a.property, hka, hkF⟩)
      · exact Or.inr ⟨⟨hne, trivial⟩, rfl⟩
    · rintro (rfl | ⟨_, hkold⟩)
      · exact ft.2.2.1
      · exact native_of_old hkold
  have hfilter_t : univ.filter (fun k : X.V => X.D k t = true) = P0 ∪ Y := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    rw [← hin_t, mem_filter]
    constructor
    · intro hkt
      have hka : k ≠ a := fun eq => by
        have htk : X.D t k = true := eq.symm ▸ ft.2.2.1
        exact X.free k.val 2 (by decide) two (.step t.property hkt (.step k.property htk (.refl _)))
      exact ⟨rest_of_ne hka, hkt⟩
    · exact And.right
  rw [hfilter_a, sum_insert htNotP0] at eq_a
  rw [hfilter_t, sum_union hdP0Y] at eq_t
  linarith

/-- Immediate consequences of the exact row/column difference identities at `a` and `t`:
`q * ∑_{h ∈ H1} H h a = H t a + 1`, `H t t = q * (∑_{h ∈ H1} H h t - ∑_{y ∈ Y} H a y)`,
and `∑_{y ∈ Y} H a y ≤ ∑_{h ∈ H1} H h t`. -/
theorem clean_parent_H1_col_eq_and_Htt {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B} (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {H : Matrix X.V X.V ℝ} (inv : CommonInverse (realMatrix q X.D X.V) H)
    {t : X.V} (ft : Fresh X F (t, a))
    (clean : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true) :
    let H1 := (rest a).filter (fun h : X.V => X.D a h = true ∧ graph X.D F a h = false)
    let Y := (rest a).filter (fun y : X.V => X.D y t = true ∧ graph X.D F y a = false)
    ((q : ℝ) * (∑ h ∈ H1, H h a) = H t a + 1) ∧
    (H t t = (q : ℝ) * ((∑ h ∈ H1, H h t) - (∑ y ∈ Y, H a y))) ∧
    ((∑ y ∈ Y, H a y) ≤ ∑ h ∈ H1, H h t) := by
  intro H1 Y
  have two : 2 ≤ q := by omega
  have hta_ne : t ≠ a := ne_of_arc X two ft.2.2.1
  have diag : H a a = 0 := SharedArcPunctureExpansion.zero_diagonal X two small step least multi edge no inv
  have hr_a := clean_parent_row_diff_H X hq small step least stop multi edge no inv ft clean a
  have hr_t := clean_parent_row_diff_H X hq small step least stop multi edge no inv ft clean t
  have hc_a := clean_parent_col_diff_H X hq small step least stop multi edge no inv ft clean a
  simp only [diag, hta_ne, hta_ne.symm, ↓reduceIte, mul_zero, sub_zero] at hr_a hr_t hc_a
  have h1 : (q : ℝ) * (∑ h ∈ H1, H h a) = H t a + 1 := by linarith
  have h2 : H t t = (q : ℝ) * ((∑ h ∈ H1, H h t) - (∑ y ∈ Y, H a y)) := by linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hnn : 0 ≤ H t t := inv.nonneg t t
  have h3 : (∑ y ∈ Y, H a y) ≤ ∑ h ∈ H1, H h t := by nlinarith
  exact ⟨h1, h2, h3⟩

/-! ### Section 3: Unconditional Elimination of Doubly-Clean Single Pivots -/

/-- **No doubly-clean single pivot:** if a stopped single-pivot puncture has a clean fresh
parent `t`, then NO fresh head `h ∈ H1` can be clean (`∀ x ∈ U, X.D x h = true → X.D x a = true`). -/
theorem clean_parent_no_clean_head {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B} (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {t h : X.V} (ft : Fresh X F (t, a)) (fh : Fresh X F (a, h))
    (clean_t : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true)
    (clean_h : ∀ x ∈ X.V.erase a.val, X.D x h.val = true → X.D x a.val = true) : False := by
  classical
  have two : 2 ≤ q := by omega
  obtain ⟨H, inv⟩ := strict_inverse_of_proper_smallRow (small.induced X.free)
    (fun i => (X.weights i : ℚ)) (fun _ _ => Nat.cast_nonneg _) X.strict
  have diag : H a a = 0 := SharedArcPunctureExpansion.zero_diagonal X two small step least multi edge no inv
  have hta_ne : t ≠ a := ne_of_arc X two ft.2.2.1
  have hha_ne : h ≠ a := (ne_of_arc X two fh.2.2.1).symm
  have huniq : ∀ u : X.V, Fresh X F (u, a) → u = t := fun u fu =>
    SharedArcPivotGate.clean_parent_only X hq small step least stop multi edge no ft clean_t fu
  have cross := SharedArcPivotPaths.crossed X two small step least multi edge no
  have habs_th : X.D t h = false :=
    (SharedArcPivotChoice.stopped_rectangle X two small step least stop multi edge no ft fh).1
  let P0 := (rest a).filter (fun x : X.V => graph X.D F x a = true)
  let H1 := (rest a).filter (fun j : X.V => X.D a j = true ∧ graph X.D F a j = false)
  have hinv_left := mul_eq_one_comm.mp inv.right
  have col_h : ((fun k => H a k) ᵥ* excess (realMatrix q X.D X.V)) h = 0 := by
    have h1 := congrArg (fun M : Matrix X.V X.V ℝ => M a h) hinv_left
    simpa [Matrix.mul_apply, vecMul, dotProduct, Matrix.one_apply, hha_ne.symm] using h1
  have col_a : ((fun k => H a k) ᵥ* excess (realMatrix q X.D X.V)) a = 1 := by
    have h1 := congrArg (fun M : Matrix X.V X.V ℝ => M a a) hinv_left
    simpa [Matrix.mul_apply, vecMul, dotProduct, Matrix.one_apply] using h1
  rw [vecMul_excess, vecMul_realMatrix_apply] at col_h col_a
  have hfilter_h : univ.filter (fun k : X.V => X.D k h = true) = insert a P0 := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, P0, rest, mem_erase]
    constructor
    · intro hkh
      by_cases hka : k = a
      · exact Or.inl hka
      · right
        have hka_D : X.D k a = true := clean_h k.val (mem_U_of_rest (rest_of_ne hka)) hkh
        cases hkF : graph X.D F k a
        · have hkt : k = t := huniq k ⟨k.property, a.property, hka_D, hkF⟩
          subst hkt
          exact absurd hkh (by simp [habs_th])
        · exact ⟨⟨hka, trivial⟩, rfl⟩
    · rintro (rfl | ⟨_, hkold⟩)
      · exact fh.2.2.1
      · exact cross k h (native_of_old hkold) fh.2.2.1 (by simp [hkold, fh.2.2.2])
  have hfilter_a : univ.filter (fun k : X.V => X.D k a = true) = insert t P0 := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, P0, rest, mem_erase]
    constructor
    · intro hka
      have hne : k ≠ a := ne_of_arc X two hka
      cases hkF : graph X.D F k a
      · exact Or.inl (huniq k ⟨k.property, a.property, hka, hkF⟩)
      · exact Or.inr ⟨⟨hne, trivial⟩, rfl⟩
    · rintro (rfl | ⟨_, hkold⟩)
      · exact ft.2.2.1
      · exact native_of_old hkold
  have haNotP0 : a ∉ P0 := fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
  have htNotP0 : t ∉ P0 := fun hm => Bool.noConfusion (ft.2.2.2.symm.trans (mem_filter.mp hm).2)
  rw [hfilter_h, sum_insert haNotP0, diag, zero_add] at col_h
  rw [hfilter_a, sum_insert htNotP0, diag, zero_add] at col_a
  have hEq : (q : ℝ) * H a t = H a h + 1 := by linarith
  obtain ⟨hgap, _, hbank, _, _, _⟩ :=
    clean_parent_sharp_bounds X hq small step least stop multi edge no inv ft clean_t
  have hhH1 : h ∈ H1 := mem_filter.mpr ⟨rest_of_ne hha_ne, fh.2.2.1, fh.2.2.2⟩
  have hle_H1 : H a h ≤ ∑ j ∈ H1, H a j :=
    single_le_sum (fun j _ => inv.nonneg a j) hhH1
  have hHat_pos : 0 < H a t := InverseOffDiagonal.graph_positive two inv hta_ne.symm
  linarith

/-! ### Section 4: Bipartite Subset-Merge Bounds on `U = X.V \ {a}` -/

/-- **Bipartite subset-merge bounds at a clean parent `t`:**
applying `flat_common_out_bound` to `P0 → {t} ∪ H1` and `P0 ∪ Y → {t}` and
`flat_common_in_bound` to `H0 ← {t}` inside `U = X.V \ {a}` yields:
1. `P0.Nonempty → (∑_{x ∈ P0} H x a) + (q + 1) * H t a + 1 ≤ ∑_j H j a` (and `1 < ∑_j H j a`),
2. `H0.Nonempty → (∑_{x ∈ H0} H a x) + q * H a t ≤ ∑_j H a j` and
   `(∑_{x ∈ H0} H a x) + 1 ≤ q * ∑_{x ∈ P0} H a x`,
3. `(∑_{x ∈ P0} H x a) + (∑_{y ∈ Y} H y a) + q * H t a ≤ ∑_j H j a` unconditionally. -/
theorem clean_parent_bipartite_merge_bounds {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B} (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {H : Matrix X.V X.V ℝ} (inv : CommonInverse (realMatrix q X.D X.V) H)
    {t : X.V} (ft : Fresh X F (t, a))
    (clean : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true) :
    let P0 := (rest a).filter (fun x : X.V => graph X.D F x a = true)
    let H0 := (rest a).filter (fun x : X.V => graph X.D F a x = true)
    let Y := (rest a).filter (fun y : X.V => X.D y t = true ∧ graph X.D F y a = false)
    (P0.Nonempty →
      (∑ x ∈ P0, H x a) + ((q : ℝ) + 1) * H t a + 1 ≤ ∑ j : X.V, H j a ∧
      (1 : ℝ) < ∑ j : X.V, H j a) ∧
    (H0.Nonempty →
      (∑ x ∈ H0, H a x) + (q : ℝ) * H a t ≤ ∑ j : X.V, H a j ∧
      (∑ x ∈ H0, H a x) + 1 ≤ (q : ℝ) * (∑ x ∈ P0, H a x)) ∧
    ((∑ x ∈ P0, H x a) + (∑ y ∈ Y, H y a) + (q : ℝ) * H t a ≤ ∑ j : X.V, H j a) := by
  classical
  intro P0 H0 Y
  have two : 2 ≤ q := by omega
  obtain ⟨hSw, hSp, w, p, hpos, hmw, hmp, hrc, hmatch⟩ :=
    puncture_flat_weights X two small step least multi edge no inv
  have diag : H a a = 0 := SharedArcPunctureExpansion.zero_diagonal X two small step least multi edge no inv
  let U := X.V.erase a.val
  have hsmallU : SmallerSmallRow q U.card := fun E K hlt hfr =>
    small E K (hlt.trans (card_erase_lt_of_mem a.property)) hfr
  have hfreeU : QFree X.D U q := X.free.mono_set (erase_subset _ _)
  have cross := SharedArcPivotPaths.crossed X two small step least multi edge no
  obtain ⟨hout_t, hin_t, ⟨htNotP0, _, htNotH1, htNotY⟩, ⟨_, _, hdP0Y, _, _, _⟩, _, _, _⟩ :=
    clean_parent_block_structure X hq small step least stop multi edge no ft clean
  obtain ⟨hH1_col_eq, _, _⟩ :=
    clean_parent_H1_col_eq_and_Htt X hq small step least stop multi edge no inv ft clean
  obtain ⟨_, _, _, _, hYne, _⟩ :=
    clean_parent_sharp_bounds X hq small step least stop multi edge no inv ft clean
  have hta_ne : t ≠ a := ne_of_arc X two ft.2.2.1
  have htU : t.val ∈ U := mem_U_of_rest (rest_of_ne hta_ne)
  let H1 := (rest a).filter (fun h : X.V => X.D a h = true ∧ graph X.D F a h = false)
  let P0U := U.filter (fun x => graph X.D F x a.val = true)
  let H0U := U.filter (fun x => graph X.D F a.val x = true)
  let H1U := U.filter (fun x => X.D a.val x = true ∧ graph X.D F a.val x = false)
  let YU := U.filter (fun x => X.D x t.val = true ∧ graph X.D F x a.val = false)
  have hP0_to_t : ∀ x ∈ P0, X.D x t = true := fun x hx => by
    have h1 : x ∈ (rest a).filter (fun j : X.V => X.D j t = true) :=
      hin_t.symm ▸ mem_union_left Y hx
    exact (mem_filter.mp h1).2
  have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  -- Part 1: P0 -> {t} ∪ H1
  have hpart1 : P0.Nonempty →
      (∑ x ∈ P0, H x a) + ((q : ℝ) + 1) * H t a + 1 ≤ ∑ j : X.V, H j a ∧
      (1 : ℝ) < ∑ j : X.V, H j a := by
    rintro ⟨x0, hx0⟩
    have hP0Une : P0U.Nonempty := ⟨x0.val, mem_filter.mpr ⟨mem_U_of_rest (mem_filter.mp hx0).1, (mem_filter.mp hx0).2⟩⟩
    have hsub_tH1 : insert t.val H1U ⊆ U.filter (fun y => ∀ s ∈ P0U, X.D s y = true) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hyH1
      · refine mem_filter.mpr ⟨htU, fun s hs => ?_⟩
        obtain ⟨hsU, hsold⟩ := mem_filter.mp hs
        have hsP0 : (⟨s, (mem_erase.mp hsU).2⟩ : X.V) ∈ P0 :=
          mem_filter.mpr ⟨rest_of_ne (fun e => (mem_erase.mp hsU).1 (congrArg Subtype.val e)), hsold⟩
        exact hP0_to_t _ hsP0
      · obtain ⟨hyU, hay, hayF⟩ := mem_filter.mp hyH1
        refine mem_filter.mpr ⟨hyU, fun s hs => ?_⟩
        obtain ⟨hsU, hsold⟩ := mem_filter.mp hs
        exact cross ⟨s, (mem_erase.mp hsU).2⟩ ⟨y, (mem_erase.mp hyU).2⟩
          (native_of_old hsold) hay (by simp [hsold, hayF])
    have htNotH1U : t.val ∉ H1U := fun hm =>
      htNotH1 (mem_filter.mpr ⟨rest_of_ne hta_ne, (mem_filter.mp hm).2⟩)
    have hbdQ := flat_common_out_bound two hfreeU hsmallU (filter_subset _ _) hP0Une w
      (fun i hi => (hpos i hi).1) (fun i hi => (hrc i hi).1.trans hmw.symm)
    rw [hmw] at hbdQ
    have hmono : mass (insert t.val H1U) w ≤ mass (U.filter (fun y => ∀ s ∈ P0U, X.D s y = true)) w :=
      sum_le_sum_of_subset_of_nonneg hsub_tH1 fun i hi _ => (hpos i (mem_filter.mp hi).1).1.le
    rw [mass, sum_insert htNotH1U] at hmono
    have hQ : mass P0U w + (q : ℚ) * (w t.val + mass H1U w) ≤ 1 := by
      change w t.val + mass H1U w ≤ mass (U.filter (fun y => ∀ s ∈ P0U, X.D s y = true)) w at hmono
      change mass P0U w + (q : ℚ) * mass (U.filter (fun y => ∀ s ∈ P0U, X.D s y = true)) w ≤ 1 at hbdQ
      nlinarith
    have hR : (mass P0U w : ℝ) + (q : ℝ) * ((w t.val : ℝ) + (mass H1U w : ℝ)) ≤ 1 := by exact_mod_cast hQ
    rw [sum_rest_filter_eq_mass_local rfl (fun x => graph X.D F x a.val = true) w (fun i => H i a) _ (fun i hi => (hmatch i hi).1),
        sum_rest_filter_eq_mass_local rfl (fun x => X.D a.val x = true ∧ graph X.D F a.val x = false) w (fun i => H i a) _ (fun i hi => (hmatch i hi).1),
        (hmatch t hta_ne).1] at hR
    have hmul := mul_le_mul_of_nonneg_right hR hSw.le
    rw [add_mul, mul_assoc, add_mul, div_mul_cancel₀ _ hSw.ne', div_mul_cancel₀ _ hSw.ne',
        div_mul_cancel₀ _ hSw.ne', one_mul] at hmul
    have hlin : (∑ x ∈ P0, H x a) + ((q : ℝ) + 1) * H t a + 1 ≤ ∑ j : X.V, H j a := by linarith
    have hHta_pos : 0 < H t a := InverseOffDiagonal.graph_positive two inv hta_ne
    have hP0_nn : 0 ≤ ∑ x ∈ P0, H x a := sum_nonneg fun x _ => inv.nonneg x a
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    exact ⟨hlin, by nlinarith⟩
  -- Part 2: H0 <- {t}
  have hpart2 : H0.Nonempty →
      (∑ x ∈ H0, H a x) + (q : ℝ) * H a t ≤ ∑ j : X.V, H a j ∧
      (∑ x ∈ H0, H a x) + 1 ≤ (q : ℝ) * (∑ x ∈ P0, H a x) := by
    rintro ⟨x0, hx0⟩
    have hH0Une : H0U.Nonempty := ⟨x0.val, mem_filter.mpr ⟨mem_U_of_rest (mem_filter.mp hx0).1, (mem_filter.mp hx0).2⟩⟩
    have hsub_t : ({t.val} : Finset ℕ) ⊆ U.filter (fun y => ∀ s ∈ H0U, X.D y s = true) := by
      intro y hy
      rw [mem_singleton.mp hy]
      refine mem_filter.mpr ⟨htU, fun s hs => ?_⟩
      obtain ⟨hsU, hsold⟩ := mem_filter.mp hs
      have hsH0 : (⟨s, (mem_erase.mp hsU).2⟩ : X.V) ∈ H0 :=
        mem_filter.mpr ⟨rest_of_ne (fun e => (mem_erase.mp hsU).1 (congrArg Subtype.val e)), hsold⟩
      have h1 : (⟨s, (mem_erase.mp hsU).2⟩ : X.V) ∈ (rest a).filter (fun j : X.V => X.D t j = true) :=
        hout_t.symm ▸ hsH0
      exact (mem_filter.mp h1).2
    have hbdQ := flat_common_in_bound two hfreeU hsmallU (filter_subset _ _) hH0Une p
      (fun i hi => (hpos i hi).2) (fun i hi => (hrc i hi).2.trans hmp.symm)
    rw [hmp] at hbdQ
    have hmono : p t.val ≤ mass (U.filter (fun y => ∀ s ∈ H0U, X.D y s = true)) p := by
      have h1 := sum_le_sum_of_subset_of_nonneg hsub_t fun i hi _ => (hpos i (mem_filter.mp hi).1).2.le
      simpa [mass] using h1
    have hQ : mass H0U p + (q : ℚ) * p t.val ≤ 1 := by nlinarith
    have hR : (mass H0U p : ℝ) + (q : ℝ) * (p t.val : ℝ) ≤ 1 := by exact_mod_cast hQ
    rw [sum_rest_filter_eq_mass_local rfl (fun x => graph X.D F a.val x = true) p (fun i => H a i) _ (fun i hi => (hmatch i hi).2),
        (hmatch t hta_ne).2] at hR
    have hmul := mul_le_mul_of_nonneg_right hR hSp.le
    rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hSp.ne', div_mul_cancel₀ _ hSp.ne', one_mul] at hmul
    -- Combine with hacc2: q * (H(a, P0) + H a t) = S_p + 1
    have huniq : ∀ u : X.V, Fresh X F (u, a) → u = t := fun u fu =>
      SharedArcPivotGate.clean_parent_only X hq small step least stop multi edge no ft clean fu
    have hacc2 := (SharedArcPunctureExpansion.inverse_accounts X inv a).2
    rw [diag, zero_add] at hacc2
    have hin_a : (∑ j : X.V, if X.D j a = true then H a j else 0) = (∑ x ∈ P0, H a x) + H a t := by
      rw [← sum_filter]
      have hset : univ.filter (fun j : X.V => X.D j a = true) = insert t P0 := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, P0, rest, mem_erase]
        constructor
        · intro hja
          have hne : j ≠ a := ne_of_arc X two hja
          cases hjF : graph X.D F j a
          · exact Or.inl (huniq j ⟨j.property, a.property, hja, hjF⟩)
          · exact Or.inr ⟨⟨hne, trivial⟩, rfl⟩
        · rintro (rfl | ⟨_, old⟩)
          · exact ft.2.2.1
          · exact native_of_old old
      rw [hset, sum_insert htNotP0, add_comm]
    rw [hin_a] at hacc2
    exact ⟨hmul, by linarith⟩
  -- Part 3: P0 ∪ Y -> {t}
  have hpart3 : (∑ x ∈ P0, H x a) + (∑ y ∈ Y, H y a) + (q : ℝ) * H t a ≤ ∑ j : X.V, H j a := by
    obtain ⟨y0, hy0⟩ := hYne
    have hSUne : (P0U ∪ YU).Nonempty :=
      ⟨y0.val, mem_union_right _ (mem_filter.mpr ⟨mem_U_of_rest (mem_filter.mp hy0).1, (mem_filter.mp hy0).2⟩)⟩
    have hSsub : P0U ∪ YU ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
    have hdisjU : Disjoint P0U YU := disjoint_left.mpr fun x h1 h2 =>
      Bool.noConfusion ((mem_filter.mp h2).2.2.symm.trans (mem_filter.mp h1).2)
    have hsub_t : ({t.val} : Finset ℕ) ⊆ U.filter (fun z => ∀ s ∈ P0U ∪ YU, X.D s z = true) := by
      intro z hz
      rw [mem_singleton.mp hz]
      refine mem_filter.mpr ⟨htU, fun s hs => ?_⟩
      rcases mem_union.mp hs with hsP0 | hsY
      · obtain ⟨hsU, hsold⟩ := mem_filter.mp hsP0
        exact hP0_to_t ⟨s, (mem_erase.mp hsU).2⟩
          (mem_filter.mpr ⟨rest_of_ne (fun e => (mem_erase.mp hsU).1 (congrArg Subtype.val e)), hsold⟩)
      · exact (mem_filter.mp hsY).2.1
    have hbdQ := flat_common_out_bound two hfreeU hsmallU hSsub hSUne w
      (fun i hi => (hpos i hi).1) (fun i hi => (hrc i hi).1.trans hmw.symm)
    rw [hmw] at hbdQ
    have hmono : w t.val ≤ mass (U.filter (fun z => ∀ s ∈ P0U ∪ YU, X.D s z = true)) w := by
      have h1 := sum_le_sum_of_subset_of_nonneg hsub_t fun i hi _ => (hpos i (mem_filter.mp hi).1).1.le
      simpa [mass] using h1
    have hsplitM : mass (P0U ∪ YU) w = mass P0U w + mass YU w := sum_union hdisjU
    have hQ : mass P0U w + mass YU w + (q : ℚ) * w t.val ≤ 1 := by nlinarith
    have hR : (mass P0U w : ℝ) + (mass YU w : ℝ) + (q : ℝ) * (w t.val : ℝ) ≤ 1 := by exact_mod_cast hQ
    rw [sum_rest_filter_eq_mass_local rfl (fun x => graph X.D F x a.val = true) w (fun i => H i a) _ (fun i hi => (hmatch i hi).1),
        sum_rest_filter_eq_mass_local rfl (fun x => X.D x t.val = true ∧ graph X.D F x a.val = false) w (fun i => H i a) _ (fun i hi => (hmatch i hi).1),
        (hmatch t hta_ne).1] at hR
    have hmul := mul_le_mul_of_nonneg_right hR hSw.le
    rw [add_mul, add_mul, mul_div_assoc', div_mul_cancel₀ _ hSw.ne', div_mul_cancel₀ _ hSw.ne',
        div_mul_cancel₀ _ hSw.ne', one_mul] at hmul
    exact hmul
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Spanning-family corollary: when `F ⊆ family X` spans `X.V` (`support F = X.V`, as in
`Capstone.lean`), both `P0` and `H0` are automatically nonempty, so all bipartite subset-merge
bounds hold unconditionally. -/
theorem clean_parent_spanning_merge_bounds {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B}
    (native : F ⊆ family X) (spans : SharedArcExpansion.support F = X.V)
    (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {H : Matrix X.V X.V ℝ} (inv : CommonInverse (realMatrix q X.D X.V) H)
    {t : X.V} (ft : Fresh X F (t, a))
    (clean : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true) :
    let P0 := (rest a).filter (fun x : X.V => graph X.D F x a = true)
    let H0 := (rest a).filter (fun x : X.V => graph X.D F a x = true)
    let Y := (rest a).filter (fun y : X.V => X.D y t = true ∧ graph X.D F y a = false)
    ((∑ x ∈ P0, H x a) + ((q : ℝ) + 1) * H t a + 1 ≤ ∑ j : X.V, H j a) ∧
    ((1 : ℝ) < ∑ j : X.V, H j a) ∧
    ((∑ x ∈ H0, H a x) + (q : ℝ) * H a t ≤ ∑ j : X.V, H a j) ∧
    ((∑ x ∈ H0, H a x) + 1 ≤ (q : ℝ) * (∑ x ∈ P0, H a x)) ∧
    ((∑ x ∈ P0, H x a) + (∑ y ∈ Y, H y a) + (q : ℝ) * H t a ≤ ∑ j : X.V, H j a) := by
  classical
  intro P0 H0 Y
  have two : 2 ≤ q := by omega
  have haS : a.val ∈ SharedArcExpansion.support F := spans.symm ▸ a.property
  obtain ⟨M, hMF, haM⟩ := mem_biUnion.mp haS
  have cyc : ShenCycleSuccessor.Cycle X.D X.V q M := (mem_filter.mp (native hMF)).2
  obtain ⟨p0, hp0⟩ := card_pos.mp (show 0 < (inN X.D M a.val).card by
    have h1 : (inN X.D M a.val).card = 1 := cyc.incoming a.val haM; omega)
  obtain ⟨hp0M, hp0a⟩ := mem_inN.mp hp0
  have hp0V : p0 ∈ X.V := cyc.sub hp0M
  have hp0F : graph X.D F p0 a.val = true := active.mpr ⟨M, mem_col.mpr ⟨hMF, hp0M, haM, hp0a⟩⟩
  have hP0ne : P0.Nonempty := ⟨⟨p0, hp0V⟩, mem_filter.mpr
    ⟨rest_of_ne (ne_of_arc X two (i := ⟨p0, hp0V⟩) (j := a) hp0a), hp0F⟩⟩
  obtain ⟨h0, hh0⟩ := card_pos.mp (show 0 < (outN X.D M a.val).card by
    have h1 : (outN X.D M a.val).card = 1 := cyc.heads a.val haM; omega)
  obtain ⟨hh0M, hah0⟩ := mem_outN.mp hh0
  have hh0V : h0 ∈ X.V := cyc.sub hh0M
  have hh0F : graph X.D F a.val h0 = true := active.mpr ⟨M, mem_col.mpr ⟨hMF, haM, hh0M, hah0⟩⟩
  have hH0ne : H0.Nonempty := ⟨⟨h0, hh0V⟩, mem_filter.mpr
    ⟨rest_of_ne (ne_of_arc X two (i := a) (j := ⟨h0, hh0V⟩) hah0).symm, hh0F⟩⟩
  obtain ⟨hb1, hb2, hb3⟩ := clean_parent_bipartite_merge_bounds X hq small step least stop multi edge no inv ft clean
  obtain ⟨h1a, h1b⟩ := hb1 hP0ne
  obtain ⟨h2a, h2b⟩ := hb2 hH0ne
  exact ⟨h1a, h1b, h2a, h2b, hb3⟩

/-! ### Section 5: Singleton Fresh-Head Dominance and Exact `H1 → Y` Distance -/

/-- When `H1 = {h}` is a singleton at a clean parent `t`, the diagonal entry `H h h` is strictly
positive and row `h` strictly dominates `((q - 1) / q) * row a` on every vertex outside `{a, t}`. -/
theorem clean_parent_single_H1_row_dom {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B} (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {H : Matrix X.V X.V ℝ} (inv : CommonInverse (realMatrix q X.D X.V) H)
    {t h : X.V} (ft : Fresh X F (t, a))
    (clean : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true)
    (hsingle : (rest a).filter (fun j : X.V => X.D a j = true ∧ graph X.D F a j = false) = {h}) :
    0 < H h h ∧ ∀ j : X.V, j ≠ a → j ≠ t → ((q : ℝ) - 1) * H a j < (q : ℝ) * H h j := by
  have two : 2 ≤ q := by omega
  have hrow : ∀ j : X.V, j ≠ a → j ≠ t → ((q : ℝ) - 1) * H a j < (q : ℝ) * H h j := by
    intro j hja hjt
    have hr := clean_parent_row_diff_H X hq small step least stop multi edge no inv ft clean j
    dsimp only at hr
    rw [hsingle, sum_singleton] at hr
    simp only [hja.symm, hjt.symm, ↓reduceIte, sub_zero] at hr
    have hHtj_pos : 0 < H t j := InverseOffDiagonal.graph_positive two inv hjt.symm
    linarith
  have hhH1 : h ∈ (rest a).filter (fun j : X.V => X.D a j = true ∧ graph X.D F a j = false) := by
    rw [hsingle]; exact mem_singleton_self h
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _⟩, _, _, _⟩ :=
    clean_parent_block_structure X hq small step least stop multi edge no ft clean
  have hha : h ≠ a := (mem_erase.mp (mem_filter.mp hhH1).1).1
  have hht : h ≠ t := fun eq => by
    subst eq
    exact X.free a.val 2 (by decide) two
      (.step h.property (mem_filter.mp hhH1).2.1 (.step a.property ft.2.2.1 (.refl _)))
  have hdom_h := hrow h hha hht
  have hHah_pos : 0 < H a h := InverseOffDiagonal.graph_positive two inv hha.symm
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hHhh_pos : 0 < H h h := by nlinarith
  exact ⟨hHhh_pos, hrow⟩

/-- **Exact distance `q - 2` from `H1` to `Y` inside `U \ {t}`:**
for every `y ∈ Y`, there exists `h ∈ H1` with a directed walk of exact length `q - 2` from `h` to
`y` avoiding both `a` and `t`, and no walk of length `< q - 2` exists from any `h ∈ H1` to `y`
even in the full digraph `X.V`. -/
theorem clean_parent_H1_Y_exact_dist {q n} (X : Model q n) (hq : 3 ≤ q)
    (small : SmallerSmallRow q X.V.card) {F B} (step : Boundary X F B)
    (least : ∀ M, Boundary X F M → (targets X.D X.V F B).card ≤ (targets X.D X.V F M).card)
    (stop : ∀ M, Boundary X F M → ¬SmallRow q (graph X.D (insert M F)) X.V)
    (multi : 1 < (targets X.D X.V F B).card) {a b : X.V} (edge : Fresh X F (a, b))
    (no : ¬SharedArcReachMargin.StrictColumns q (insertArc (graph X.D F) a b) X.V)
    {t : X.V} (ft : Fresh X F (t, a))
    (clean : ∀ x ∈ X.V.erase a.val, X.D t.val x = true → X.D a.val x = true) :
    let H1 := (rest a).filter (fun h : X.V => X.D a h = true ∧ graph X.D F a h = false)
    let Y := (rest a).filter (fun y : X.V => X.D y t = true ∧ graph X.D F y a = false)
    ∀ y ∈ Y,
      (∃ h ∈ H1, Walk X.D ((X.V.erase a.val).erase t.val) h.val y.val (q - 2)) ∧
      (∀ h ∈ H1, ∀ l < q - 2, ¬Walk X.D X.V h.val y.val l) := by
  classical
  intro H1 Y y hy
  have two : 2 ≤ q := by omega
  obtain ⟨hout_t, _, ⟨_, _, htNotH1, htNotY⟩, _, _, _, _⟩ :=
    clean_parent_block_structure X hq small step least stop multi edge no ft clean
  have huniq : ∀ u : X.V, Fresh X F (u, a) → u = t := fun u fu =>
    SharedArcPivotGate.clean_parent_only X hq small step least stop multi edge no ft clean fu
  obtain ⟨hyrest, hyt, hyF⟩ := mem_filter.mp hy
  have hya_ne : y ≠ a := (mem_erase.mp hyrest).1
  have hyt_ne : y ≠ t := fun eq => by subst eq; exact htNotY hy
  have hlower : ∀ h ∈ H1, ∀ l < q - 2, ¬Walk X.D X.V h.val y.val l := by
    intro h hh l hl w
    have hah : X.D a h = true := (mem_filter.mp hh).2.1
    have hcycle : Walk X.D X.V a.val a.val (l + 3) :=
      Walk.step h.property hah ((w.snoc t.property hyt).snoc a.property ft.2.2.1)
    exact X.free a.val (l + 3) (by omega) (by omega) hcycle
  have hy_no_a : X.D y a = false := by
    cases hya : X.D y a
    · rfl
    · exact absurd (huniq y ⟨y.property, a.property, hya, hyF⟩) hyt_ne
  obtain ⟨_, k, hk_le, w_ay⟩ := mem_ball.mp (X.sat a a.property y y.property (by simp [hy_no_a]))
  generalize ha_eq : a.val = av at w_ay
  generalize hy_eq : y.val = yv at w_ay
  cases w_ay with
  | refl => exact (hya_ne (Subtype.ext (hy_eq.trans ha_eq.symm))).elim
  | @step _ hval _ m hhV hah tail =>
    subst ha_eq; subst hy_eq
    let h : X.V := ⟨hval, hhV⟩
    have hha_ne : h ≠ a := (ne_of_arc X two (i := a) (j := h) hah).symm
    have hhH1 : h ∈ H1 := by
      refine mem_filter.mpr ⟨rest_of_ne hha_ne, hah, ?_⟩
      cases hhF : graph X.D F a h
      · rfl
      · have hhH0 : h ∈ (rest a).filter (fun x : X.V => graph X.D F a x = true) :=
          mem_filter.mpr ⟨rest_of_ne hha_ne, hhF⟩
        have hhT : h ∈ (rest a).filter (fun j : X.V => X.D t j = true) := hout_t.symm ▸ hhH0
        have hth : X.D t h = true := (mem_filter.mp hhT).2
        exact (X.free t.val (m + 2) (by omega) (by omega)
          (Walk.step h.property hth (tail.snoc t.property hyt))).elim
    have hm_ge : q - 2 ≤ m := by
      by_contra! hm_lt
      exact hlower h hhH1 m hm_lt tail
    have hm_eq : m = q - 2 := by omega
    subst hm_eq
    -- Lift `tail : Walk X.D X.V h.val y.val (q - 2)` to `(X.V.erase a.val).erase t.val`
    have lift_avoid : ∀ {u v l} (p : Walk X.D X.V u v l), v = y.val →
        Walk X.D X.V a.val u (q - 1 - l) → l ≤ q - 2 →
        Walk X.D ((X.V.erase a.val).erase t.val) u v l := by
      intro u v l p
      induction p with
      | refl => intro _ _ _; exact .refl _
      | @step x z w r hzV hxz rest_p ih =>
        intro hw pre hr
        subst hw
        have hza : z ≠ a.val := fun eq => by
          subst eq
          exact X.free a.val (q - 1 - (r + 1) + 1) (by omega) (by omega) (pre.snoc hzV hxz)
        have hzt : z ≠ t.val := fun eq => by
          subst eq
          exact X.free t.val (r + 1) (by omega) (by omega) (rest_p.snoc t.property hyt)
        have hzU : z ∈ (X.V.erase a.val).erase t.val :=
          mem_erase.mpr ⟨hzt, mem_erase.mpr ⟨hza, hzV⟩⟩
        have pre_next : Walk X.D X.V a.val z (q - 1 - r) := by
          have hstep : Walk X.D X.V a.val z ((q - 1 - (r + 1)) + 1) := pre.snoc hzV hxz
          have heq : (q - 1 - (r + 1)) + 1 = q - 1 - r := by omega
          exact heq ▸ hstep
        exact Walk.step hzU hxz (ih rfl pre_next (by omega))
    have hpre : Walk X.D X.V a.val h.val (q - 1 - (q - 2)) := by
      have heq : 1 = q - 1 - (q - 2) := by omega
      exact heq ▸ Walk.step h.property hah (.refl _)
    exact ⟨⟨h, hhH1, lift_avoid tail rfl hpre le_rfl⟩, hlower⟩

/-! ### Section 6: Standard Axiom Verification -/

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_block_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_block_structure

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_row_diff_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_row_diff_H

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_col_diff_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_col_diff_H

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_H1_col_eq_and_Htt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_H1_col_eq_and_Htt

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_no_clean_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_no_clean_head

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_bipartite_merge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_bipartite_merge_bounds

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_spanning_merge_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_spanning_merge_bounds

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_single_H1_row_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_single_H1_row_dom

/-- info: 'LeanCH.BR.CleanParentIdentities.clean_parent_H1_Y_exact_dist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clean_parent_H1_Y_exact_dist

end LeanCH.BR.CleanParentIdentities
