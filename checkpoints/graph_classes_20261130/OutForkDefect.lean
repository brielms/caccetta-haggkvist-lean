import checkpoints.graph_classes_20261130.NoOutFork
import checkpoints.graph_classes_20261130.CommonExitMargin
import checkpoints.shen_extension.ShortestCycleWeights

/-!
# Quantitative Out-Fork Defect and Twin-Module Asymmetry Bridge (Generic All-`(q, r)`)

Generalizes `NoOutFork.lean` from a binary forbidden-subgraph condition (`0` out-forks)
to an exact, finite-`n`, all-`(q, r)` quantitative defect law and bridges it with
one-sided out-uniform contraction (`CommonExitMargin.lean` / `BRWeightedOutUniformContraction.lean`)
and normalized minimal countermodels (`ShortestCycleWeights.Model`):

1. **Unconditional quantitative `NoOutFork` defect identity (`walk_overlap_defect`,
   `row_sum_defect_bound`, `order_defect_bound`):**
   For every `q`-free digraph `(D, V)` (`1 ≤ q`), every nonnegative weighting `w`, and
   every `q`-vertex directed walk `u₀ → u₁ → … → u_{q-1}` in `V`, the excess
   `∑_{i < q} (row_q(u_i) - mass(V))` (and `1 + q * r - |V|` when `w ≡ 1`) is bounded
   explicitly by `q` times the sum along the walk of the forward-arc set `fwdSet(u_j, u_{j+1})`
   (empty at any sink of `N⁺(u_j)`) plus the exact out-fork set `forkSet(u_j, u_{j+1})`
   (empty under `NoOutFork`).
2. **Exact twin-module / out-fork asymmetry charges (`independent_pair_asymmetry`,
   `independent_pair_symmDiff_floor`, `no_nonadj_outDominated`, `independent_set_asymmetry`,
   `forkSet_asymmetry_charge`):**
   Under the common-exit ceiling (supplied automatically by *either* `SmallerSmallRow q |V|`
   *or* directly by `ShortestCycleWeights.Model.minimal` with zero inductive assumption),
   every non-adjacent pair `{a, b}` (in particular, every out-fork `{a, b} ⊆ N⁺(u)`) pays a
   strict bilateral non-twin asymmetry charge, ruling out exact out-twins and one-sided
   out-inclusion `N⁺(a) ⊆ N⁺(b)`, and charging every nonempty `forkSet(u, s)` by
   `q * mass(forkAsym(u, s))`.
3. **Unified Out-Fork / Twin-Asymmetry Bridge (`outFork_asymmetry_bridge`,
   `smallRow_of_sink_twinFork`, `model_outFork_asymmetry_bridge`):**
   Substitutes the asymmetry charge directly into the `NoOutFork` defect identity, proving
   that every minimal counterexample must carry strict forward-defect or non-twin fork
   asymmetry along every walk from a maximum-weight vertex, and strictly generalizing
   `NoOutFork.smallRow_of_noOutFork` to arbitrary twin-fork neighborhoods.
-/

namespace LeanCH.BR.OutForkDefect
open Finset BRq2 BRq3 BR45 BRsub WeightedSD OutFork CommonExitMargin
open Closure.ShortestCycleWeights

variable {D : CH.Digraph} {V : Finset ℕ}

/-! ### Section 1: Core Defect and Asymmetry Sets -/

/-- Out-neighbors of `u` that `s` still beats inside `N⁺(u)` (empty iff `s` is a sink of `N⁺(u)`). -/
def fwdSet (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) : Finset ℕ :=
  (outN D V u).filter (fun y => D s y = true)

/-- Exact out-fork partners of `s` inside `N⁺(u)`: vertices `y ∈ N⁺(u)` distinct from and
non-adjacent to `s` in both directions. Empty under `NoOutFork`. -/
def forkSet (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) : Finset ℕ :=
  (outN D V u).filter (fun y => y ≠ s ∧ D s y = false ∧ D y s = false)

/-- Out-neighbors of `s` missed by at least one fork partner `y ∈ forkSet D V u s`.
Empty whenever `forkSet D V u s = ∅` or every fork partner out-dominates `s`. -/
def forkAsym (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) : Finset ℕ :=
  (outN D V s).filter (fun z => ∃ y ∈ forkSet D V u s, D y z = false)

/-- A `q`-vertex directed walk `u 0 → u 1 → … → u (q - 1)` inside `V` (no sink assumption). -/
def IsOutWalk (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (u : ℕ → ℕ) : Prop :=
  (∀ i < q, u i ∈ V) ∧ ∀ i, i + 1 < q → u (i + 1) ∈ outN D V (u i)

lemma fwdSet_subset (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) :
    fwdSet D V u s ⊆ outN D V u :=
  filter_subset _ _

lemma forkSet_subset (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) :
    forkSet D V u s ⊆ outN D V u :=
  filter_subset _ _

lemma forkAsym_subset (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) :
    forkAsym D V u s ⊆ outN D V s :=
  filter_subset _ _

lemma disjoint_fwdSet_forkSet (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) :
    Disjoint (fwdSet D V u s) (forkSet D V u s) := by
  rw [disjoint_left]
  intro y hfwd hfork
  have h1 : D s y = true := (mem_filter.mp hfwd).2
  have h2 : D s y = false := (mem_filter.mp hfork).2.2.1
  exact Bool.noConfusion (h1.symm.trans h2)

lemma forkSet_eq_empty_of_noOutFork (hout : NoOutFork D V) {u s : ℕ}
    (hu : u ∈ V) (hs : s ∈ outN D V u) :
    forkSet D V u s = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hyu, hne, hsy, hys⟩ := mem_filter.mp hy
  obtain ⟨hsV, hus⟩ := mem_outN.mp hs
  obtain ⟨hyV, huy⟩ := mem_outN.mp hyu
  rcases hout u hu y hyV s hsV hne huy hus with h | h
  · exact Bool.noConfusion (h.symm.trans hys)
  · exact Bool.noConfusion (h.symm.trans hsy)

lemma forkAsym_eq_empty_of_forkSet_empty {u s : ℕ} (he : forkSet D V u s = ∅) :
    forkAsym D V u s = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨_, y, hy, _⟩ := mem_filter.mp hz
  simp [he] at hy

/-! ### Section 2: Unconditional Quantitative `NoOutFork` Defect Identity (All `q ≥ 1`) -/

private lemma outWalk_walk {q : ℕ} {u : ℕ → ℕ} (hw : IsOutWalk D V q u) :
    ∀ j k, j + k < q → Walk D V (u j) (u (j + k)) k := by
  intro j k hjk
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    have hstep := hw.2 (j + k) (by omega)
    exact (ih (by omega)).snoc (hw.1 _ (by omega)) (mem_outN.mp hstep).2

lemma outWalk_start_notMem_outN {q : ℕ} (free : QFree D V q) {u : ℕ → ℕ}
    (hw : IsOutWalk D V q u) {i : ℕ} (hi : i < q) :
    u 0 ∉ outN D V (u i) := by
  intro hmem
  have p := outWalk_walk hw 0 i (by omega)
  rw [zero_add] at p
  exact free (u 0) (i + 1) (by omega) (by omega) (p.snoc (hw.1 0 (by omega)) (mem_outN.mp hmem).2)

/-- Every vertex appearing in both `N⁺(u_j)` and a later `N⁺(u_m)` (`j < m < q`) along a walk in a
`q`-free digraph must lie in `fwdSet(u_j, u_{j+1}) ∪ forkSet(u_j, u_{j+1})`. -/
lemma outWalk_overlap_mem {q : ℕ} (free : QFree D V q) {u : ℕ → ℕ}
    (hw : IsOutWalk D V q u) {j m y : ℕ} (hjm : j < m) (hmq : m < q)
    (hyj : y ∈ outN D V (u j)) (hym : y ∈ outN D V (u m)) :
    y ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1)) := by
  by_cases hstep : m = j + 1
  · subst hstep
    exact mem_union_left _ (mem_filter.mpr ⟨hyj, (mem_outN.mp hym).2⟩)
  · have hwalk := outWalk_walk hw (j + 1) (m - (j + 1)) (by omega)
    rw [show j + 1 + (m - (j + 1)) = m by omega] at hwalk
    obtain ⟨hyV, hmy⟩ := mem_outN.mp hym
    have hback : Walk D V (u (j + 1)) y (m - j) := by
      have hb := hwalk.snoc hyV hmy
      rwa [show m - (j + 1) + 1 = m - j by omega] at hb
    have hne : y ≠ u (j + 1) := by
      rintro rfl
      exact free _ (m - j) (by omega) (by omega) hback
    have hno_back : D y (u (j + 1)) = false := by
      rw [Bool.eq_false_iff]
      intro hyu
      have hcyc := hback.snoc (hw.1 (j + 1) (by omega)) hyu
      exact free _ (m - j + 1) (by omega) (by omega) hcyc
    cases hsy : D (u (j + 1)) y with
    | true => exact mem_union_left _ (mem_filter.mpr ⟨hyj, hsy⟩)
    | false => exact mem_union_right _ (mem_filter.mpr ⟨hyj, hne, hsy, hno_back⟩)

/-- **Exact quantitative `NoOutFork` walk overlap identity (all `q ≥ 1`, arbitrary `w ≥ 0`):**
along any `q`-vertex walk `u₀ → … → u_{q-1}` in a `q`-free digraph, the weighted overlap of
`{u₀}` and `N⁺(u₀), …, N⁺(u_{q-1})` is bounded by the total `fwdSet + forkSet` defect mass. -/
theorem walk_overlap_defect {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    (w : ℕ → ℚ) (w0 : ∀ x ∈ V, 0 ≤ w x) {u : ℕ → ℕ} (hw : IsOutWalk D V q u) :
    w (u 0) + ∑ i ∈ range q, outW D V w (u i) ≤
      mass V w + ∑ j ∈ range (q - 1),
        (mass (fwdSet D V (u j) (u (j + 1))) w + mass (forkSet D V (u j) (u (j + 1))) w) := by
  classical
  have h1 : ∀ i, outW D V w (u i) = ∑ y ∈ V, if y ∈ outN D V (u i) then w y else 0 := by
    intro i
    unfold outW
    refine sum_congr rfl fun y hy => ?_
    simp [mem_outN, hy]
  have h2 : ∀ j, mass (fwdSet D V (u j) (u (j + 1))) w +
      mass (forkSet D V (u j) (u (j + 1))) w =
      ∑ y ∈ V, if y ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1))
        then w y else 0 := by
    intro j
    have hdisj := disjoint_fwdSet_forkSet D V (u j) (u (j + 1))
    unfold mass
    rw [← sum_union hdisj, ← sum_filter]
    congr 1
    ext y
    simp only [mem_filter]
    exact ⟨fun hy => ⟨outN_subset (union_subset (fwdSet_subset _ _ _ _) (forkSet_subset _ _ _ _) hy), hy⟩,
      And.right⟩
  have hu0 : w (u 0) = ∑ y ∈ V, if y = u 0 then w y else 0 := by
    rw [sum_ite_eq' V (u 0) w]
    simp [hw.1 0 (by omega)]
  rw [hu0, sum_congr rfl (fun i _ => h1 i), sum_comm, ← sum_add_distrib,
    sum_congr rfl (fun j _ => h2 j), sum_comm]
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  have hwy : 0 ≤ w y := w0 y hy
  by_cases hy0 : y = u 0
  · subst hy0
    have hzero : ∑ i ∈ range q, (if u 0 ∈ outN D V (u i) then w (u 0) else 0) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp [outWalk_start_notMem_outN free hw (mem_range.mp hi)]
    have hnn : 0 ≤ ∑ j ∈ range (q - 1),
        if u 0 ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1))
        then w (u 0) else 0 :=
      sum_nonneg fun j _ => by split_ifs <;> linarith
    simp only [ite_true, hzero, add_zero]
    linarith
  · simp only [hy0, ite_false, zero_add]
    let S := (range q).filter (fun i => y ∈ outN D V (u i))
    have hS : ∑ i ∈ range q, (if y ∈ outN D V (u i) then w y else 0) = (S.card : ℚ) * w y := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hS]
    by_cases hSne : S.Nonempty
    · let m := S.max' hSne
      have hmS : m ∈ S := max'_mem S hSne
      have hmq : m < q := mem_range.mp (mem_filter.mp hmS).1
      have hym : y ∈ outN D V (u m) := (mem_filter.mp hmS).2
      have hsub : S.erase m ⊆ (range (q - 1)).filter
          (fun j => y ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1))) := by
        intro j hj
        obtain ⟨hjm_ne, hjS⟩ := mem_erase.mp hj
        have hle : j ≤ m := le_max' S j hjS
        have hjm : j < m := lt_of_le_of_ne hle hjm_ne
        have hyj : y ∈ outN D V (u j) := (mem_filter.mp hjS).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),
          outWalk_overlap_mem free hw hjm hmq hyj hym⟩
      have hcard : S.card ≤ 1 + ((range (q - 1)).filter
          (fun j => y ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1)))).card := by
        have h1' : S.card = (S.erase m).card + 1 := (card_erase_add_one hmS).symm
        have h2' := card_le_card hsub
        omega
      have hrhs : ∑ j ∈ range (q - 1),
          (if y ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1))
            then w y else 0) =
          (((range (q - 1)).filter
            (fun j => y ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1)))).card : ℚ) * w y := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hrhs]
      have hcast : (S.card : ℚ) ≤ 1 + (((range (q - 1)).filter
          (fun j => y ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1)))).card : ℚ) := by
        exact_mod_cast hcard
      nlinarith
    · rw [not_nonempty_iff_eq_empty] at hSne
      rw [hSne, card_empty, Nat.cast_zero, zero_mul]
      have hnn : 0 ≤ ∑ j ∈ range (q - 1),
          if y ∈ fwdSet D V (u j) (u (j + 1)) ∪ forkSet D V (u j) (u (j + 1))
          then w y else 0 :=
        sum_nonneg fun j _ => by split_ifs <;> linarith
      linarith

/-- **Quantitative weighted `NoOutFork` row-excess bound (all `q ≥ 1`, arbitrary `w ≥ 0`):**
starting from a `w`-maximal vertex `u 0`, the total row excess over `mass V w` along any
`q`-vertex walk is at most `q` times the walk's `fwdSet + forkSet` defect mass. -/
theorem row_sum_defect_bound {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    (w : ℕ → ℚ) (w0 : ∀ x ∈ V, 0 ≤ w x) {u : ℕ → ℕ} (hw : IsOutWalk D V q u)
    (hmax : ∀ x ∈ V, w x ≤ w (u 0)) :
    ∑ i ∈ range q, (row q D V w (u i) - mass V w) ≤
      (q : ℚ) * ∑ j ∈ range (q - 1),
        (mass (fwdSet D V (u j) (u (j + 1))) w + mass (forkSet D V (u j) (u (j + 1))) w) := by
  have hov := walk_overlap_defect hq free w w0 hw
  have hmul := mul_le_mul_of_nonneg_left hov (Nat.cast_nonneg q : (0 : ℚ) ≤ q)
  have hwsum : ∑ i ∈ range q, w (u i) ≤ (q : ℚ) * w (u 0) := by
    calc ∑ i ∈ range q, w (u i)
        ≤ ∑ _i ∈ range q, w (u 0) := sum_le_sum fun i hi => hmax _ (hw.1 i (mem_range.mp hi))
      _ = (q : ℚ) * w (u 0) := by simp
  have hrow : ∑ i ∈ range q, (row q D V w (u i) - mass V w) =
      (∑ i ∈ range q, w (u i)) + (q : ℚ) * (∑ i ∈ range q, outW D V w (u i)) -
        (q : ℚ) * mass V w := by
    simp only [row, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  linarith

/-- **Quantitative unweighted `(q, r)` cardinality defect bound (pure `ℕ`, zero `o(1)` error):**
for any `q`-free digraph with minimum outdegree `r` and any `q`-vertex walk `u₀ → … → u_{q-1}`,
`1 + q * r ≤ |V| + ∑_{j < q - 1} (|fwdSet(u_j, u_{j+1})| + |forkSet(u_j, u_{j+1})|)`.
When `fwdSet = forkSet = ∅` (the `NoOutFork` sink-chain case), this recovers `q * r < |V|`. -/
theorem order_defect_bound {q r : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    (hdeg : ∀ x ∈ V, r ≤ (outN D V x).card) {u : ℕ → ℕ} (hw : IsOutWalk D V q u) :
    1 + q * r ≤ V.card +
      ∑ j ∈ range (q - 1),
        ((fwdSet D V (u j) (u (j + 1))).card + (forkSet D V (u j) (u (j + 1))).card) := by
  have hov := walk_overlap_defect hq free (fun _ => (1 : ℚ)) (fun _ _ => by norm_num) hw
  have hout1 : ∀ x, outW D V (fun _ => (1 : ℚ)) x = ((outN D V x).card : ℚ) := by
    intro x
    calc outW D V (fun _ => (1 : ℚ)) x
        = ∑ _y ∈ outN D V x, (1 : ℚ) := (sum_filter _ _).symm
      _ = ((outN D V x).card : ℚ) := by simp
  have hmass1 : ∀ S : Finset ℕ, mass S (fun _ => (1 : ℚ)) = (S.card : ℚ) := by
    intro S; simp [mass]
  simp only [hout1, hmass1] at hov
  have hsumr : ((q * r : ℕ) : ℚ) ≤ ∑ i ∈ range q, ((outN D V (u i)).card : ℚ) := by
    calc ((q * r : ℕ) : ℚ)
        = ∑ _i ∈ range q, (r : ℚ) := by simp
      _ ≤ ∑ i ∈ range q, ((outN D V (u i)).card : ℚ) :=
          sum_le_sum fun i hi => by exact_mod_cast hdeg (u i) (hw.1 i (mem_range.mp hi))
  have hq_ineq : ((1 + q * r : ℕ) : ℚ) ≤
      ((V.card + ∑ j ∈ range (q - 1),
        ((fwdSet D V (u j) (u (j + 1))).card + (forkSet D V (u j) (u (j + 1))).card) : ℕ) : ℚ) := by
    push_cast at hsumr ⊢
    linarith
  exact_mod_cast hq_ineq

/-! ### Section 3: Twin-Module Collapse and Non-Adjacent / Out-Fork Asymmetry Charges -/

/-- The common-exit ceiling interface satisfied both by `SmallerSmallRow q V.card` (via
`CommonExitMargin.common_exit_ceiling`) and directly by `ShortestCycleWeights.Model` (via
`Model.minimal` + `outContract_qfree`). -/
def HasCommonExitCeiling (q : ℕ) (D : CH.Digraph) (V : Finset ℕ) (w : ℕ → ℚ) : Prop :=
  ∀ M ⊆ V, 2 ≤ M.card → ∀ P ⊆ V \ M,
    (∀ x ∈ M, ∀ y ∈ P, D x y = true) → mass M w + (q : ℚ) * mass P w ≤ mass V w

lemma hasCommonExitCeiling_of_smaller {q : ℕ} (small : SmallerSmallRow q V.card)
    (free : QFree D V q) {w : ℕ → ℚ} (w0 : ∀ x ∈ V, 0 ≤ w x)
    (hstrict : ∀ x ∈ V, mass V w < row q D V w x) :
    HasCommonExitCeiling q D V w := fun _ hMV hM _ hP hcom =>
  common_exit_ceiling small free hMV hM hP hcom w0 (fun x hx => hstrict x (mem_sdiff.mp hx).1)

/-- **Bilateral non-twin asymmetry floor for any non-adjacent pair `{a, b}`:**
under the common-exit ceiling, every independent pair `{a, b}` (in particular, every
out-fork `{a, b} ⊆ N⁺(u)`) forces `a` to have private out-neighbors `N⁺(a) \ N⁺(b)` of
weight at least `((row_q(a) - mass V w) + w b) / q`. -/
theorem independent_pair_asymmetry {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    (hab : D a b = false) (hba : D b a = false) :
    (row q D V w a - mass V w) + w b ≤ (q : ℚ) * mass (outN D V a \ outN D V b) w := by
  let M : Finset ℕ := {a, b}
  let P : Finset ℕ := outN D V a ∩ outN D V b
  have hMV : M ⊆ V := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [mem_singleton.mp hx]; exact hb
  have hM2 : 2 ≤ M.card := by simp [M, card_pair hne]
  have hPout : P ⊆ V \ M := by
    intro y hy
    obtain ⟨hya, hyb⟩ := mem_inter.mp hy
    refine mem_sdiff.mpr ⟨(mem_outN.mp hya).1, ?_⟩
    intro hyM
    rcases mem_insert.mp hyM with rfl | hyb'
    · exact loopfree free hq ha (mem_outN.mp hya).2
    · rw [mem_singleton.mp hyb'] at hya
      exact Bool.noConfusion ((mem_outN.mp hya).2.symm.trans hab)
  have hcom : ∀ x ∈ M, ∀ y ∈ P, D x y = true := by
    intro x hx y hy
    obtain ⟨hya, hyb⟩ := mem_inter.mp hy
    rcases mem_insert.mp hx with rfl | hxb
    · exact (mem_outN.mp hya).2
    · rw [mem_singleton.mp hxb]; exact (mem_outN.mp hyb).2
  have hc := hceil M hMV hM2 P hPout hcom
  have hmassM : mass M w = w a + w b := by simp [mass, M, sum_pair hne]
  have hsplit : outW D V w a = mass P w + mass (outN D V a \ outN D V b) w := by
    rw [outW_eq_mass]
    have hunion : P ∪ (outN D V a \ outN D V b) = outN D V a := by
      ext y; simp only [P, mem_union, mem_inter, mem_sdiff]; tauto
    have hdisj : Disjoint P (outN D V a \ outN D V b) := by
      rw [disjoint_left]; intro y hy1 hy2
      exact (mem_sdiff.mp hy2).2 (mem_inter.mp hy1).2
    conv_lhs => rw [← hunion]
    unfold mass; exact sum_union hdisj
  have _ := hba
  rw [row, hsplit]
  rw [hmassM] at hc
  linarith

/-- **Symmetric-difference asymmetry floor for any non-adjacent pair `{a, b}`.** -/
theorem independent_pair_symmDiff_floor {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    (hab : D a b = false) (hba : D b a = false) :
    (row q D V w a - mass V w) + (row q D V w b - mass V w) + w a + w b ≤
      (q : ℚ) * mass ((outN D V a \ outN D V b) ∪ (outN D V b \ outN D V a)) w := by
  have ha' := independent_pair_asymmetry hq free hceil ha hb hne hab hba
  have hb' := independent_pair_asymmetry hq free hceil hb ha hne.symm hba hab
  have hdisj : Disjoint (outN D V a \ outN D V b) (outN D V b \ outN D V a) := by
    rw [disjoint_left]; intro y h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  have hunion : mass ((outN D V a \ outN D V b) ∪ (outN D V b \ outN D V a)) w =
      mass (outN D V a \ outN D V b) w + mass (outN D V b \ outN D V a) w := by
    unfold mass; exact sum_union hdisj
  rw [hunion]
  linarith

/-- **Collapse of out-twins and one-sided out-domination on independent pairs:**
no non-adjacent pair `{a, b}` in a strict common-exit model can satisfy `N⁺(a) ⊆ N⁺(b)`. -/
theorem no_nonadj_outDominated {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    (hab : D a b = false) (hba : D b a = false)
    (hwb : 0 ≤ w b) (hstrict_a : mass V w < row q D V w a) :
    ¬ outN D V a ⊆ outN D V b := by
  intro hsub
  have hasym := independent_pair_asymmetry hq free hceil ha hb hne hab hba
  have hempty : outN D V a \ outN D V b = ∅ := sdiff_eq_empty_iff_subset.mpr hsub
  simp only [hempty, mass, sum_empty, mul_zero] at hasym
  unfold mass at hstrict_a
  linarith

/-- **Multi-prong (`k`-independent-set) asymmetry floor:** for any independent set `I ⊆ V`
of size `≥ 2`, every member `a ∈ I` must see private heads outside `⋂_{x ∈ I} N⁺(x)`. -/
theorem independent_set_asymmetry {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {I : Finset ℕ} (hIV : I ⊆ V) (hI2 : 2 ≤ I.card)
    (hind : ∀ x ∈ I, ∀ y ∈ I, D x y = false) {a : ℕ} (ha : a ∈ I) :
    (row q D V w a - mass V w) + mass (I.erase a) w ≤
      (q : ℚ) * mass (outN D V a \ V.filter (fun z => ∀ x ∈ I, D x z = true)) w := by
  classical
  let P : Finset ℕ := V.filter (fun z => ∀ x ∈ I, D x z = true)
  have hPout : P ⊆ V \ I := by
    intro z hz
    obtain ⟨hzV, hall⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hzV, fun hzI => ?_⟩
    exact Bool.noConfusion ((hall a ha).symm.trans (hind a ha z hzI))
  have hcom : ∀ x ∈ I, ∀ y ∈ P, D x y = true := fun x hx y hy => (mem_filter.mp hy).2 x hx
  have hc := hceil I hIV hI2 P hPout hcom
  have hPsub : P ⊆ outN D V a := by
    intro z hz
    exact mem_outN.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2 a ha⟩
  have hsplit : outW D V w a = mass P w + mass (outN D V a \ P) w := by
    rw [outW_eq_mass]
    have hdisj : Disjoint P (outN D V a \ P) := disjoint_sdiff
    have hunion : P ∪ (outN D V a \ P) = outN D V a := union_sdiff_of_subset hPsub
    conv_lhs => rw [← hunion]
    unfold mass; exact sum_union hdisj
  have hmassI : mass I w = w a + mass (I.erase a) w := by
    unfold mass; rw [add_comm, sum_erase_add _ _ ha]
  have _ := hq
  have _ := free
  rw [row, hsplit]
  rw [hmassI] at hc
  linarith

/-- **Star-fork asymmetry charge (nonempty `forkSet`):**
contracting `M = insert s (forkSet D V u s)` (which has zero outgoing arcs from `s` into `M`)
directly charges the entire fork mass `mass(forkSet(u, s))` plus the strict excess `row(s) - W`
against `q * mass(forkAsym(u, s))`. -/
theorem forkSet_asymmetry_charge_nonempty {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hs : s ∈ outN D V u) (hne : (forkSet D V u s).Nonempty) :
    (row q D V w s - mass V w) + mass (forkSet D V u s) w ≤
      (q : ℚ) * mass (forkAsym D V u s) w := by
  classical
  let F := forkSet D V u s
  let M := insert s F
  let P := (outN D V s).filter (fun z => ∀ y ∈ F, D y z = true)
  have hsV : s ∈ V := (mem_outN.mp hs).1
  have hsnotF : s ∉ F := fun h => (mem_filter.mp h).2.1 rfl
  have hFV : F ⊆ V := (forkSet_subset D V u s).trans outN_subset
  have hMV : M ⊆ V := insert_subset hsV hFV
  have hM2 : 2 ≤ M.card := by
    rw [card_insert_of_notMem hsnotF]
    have hFpos : 0 < F.card := card_pos.mpr hne
    omega
  have hPout : P ⊆ V \ M := by
    intro z hz
    obtain ⟨hzs, hall⟩ := mem_filter.mp hz
    obtain ⟨hzV, hsz⟩ := mem_outN.mp hzs
    refine mem_sdiff.mpr ⟨hzV, ?_⟩
    intro hzM
    rcases mem_insert.mp hzM with rfl | hzF
    · exact loopfree free hq hsV hsz
    · exact Bool.noConfusion (hsz.symm.trans (mem_filter.mp hzF).2.2.1)
  have hcom : ∀ x ∈ M, ∀ z ∈ P, D x z = true := by
    intro x hx z hz
    obtain ⟨hzs, hall⟩ := mem_filter.mp hz
    rcases mem_insert.mp hx with rfl | hxF
    · exact (mem_outN.mp hzs).2
    · exact hall x hxF
  have hc := hceil M hMV hM2 P hPout hcom
  have hmassM : mass M w = w s + mass F w := by
    unfold mass; exact sum_insert hsnotF
  have hpart : outN D V s = P ∪ forkAsym D V u s := by
    ext z
    simp only [P, forkAsym, mem_union, mem_filter]
    constructor
    · intro hzs
      by_cases hall : ∀ y ∈ F, D y z = true
      · exact Or.inl ⟨hzs, hall⟩
      · push Not at hall
        obtain ⟨y, hyF, hyz⟩ := hall
        exact Or.inr ⟨hzs, y, hyF, Bool.eq_false_iff.mpr hyz⟩
    · rintro (⟨hzs, _⟩ | ⟨hzs, _⟩) <;> exact hzs
  have hdisj : Disjoint P (forkAsym D V u s) := by
    rw [disjoint_left]
    intro z hzP hzA
    obtain ⟨_, hall⟩ := mem_filter.mp hzP
    obtain ⟨_, y, hyF, hyz⟩ := mem_filter.mp hzA
    exact Bool.noConfusion ((hall y hyF).symm.trans hyz)
  have hsplit : outW D V w s = mass P w + mass (forkAsym D V u s) w := by
    rw [outW_eq_mass, hpart]; unfold mass; exact sum_union hdisj
  rw [row, hsplit]
  rw [hmassM] at hc
  linarith

/-- **Unconditional star-fork charge (handles both empty and nonempty `forkSet`):** -/
theorem forkSet_le_asymmetry {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hs : s ∈ outN D V u) (hrow_s : mass V w ≤ row q D V w s) :
    mass (forkSet D V u s) w ≤ (q : ℚ) * mass (forkAsym D V u s) w := by
  by_cases hne : (forkSet D V u s).Nonempty
  · have h := forkSet_asymmetry_charge_nonempty hq free hceil hs hne
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, forkAsym_eq_empty_of_forkSet_empty hne, mass, sum_empty, mul_zero]

/-! ### Section 4: The Unified Out-Fork / Twin-Asymmetry Bridge Theorem -/

/-- **Main Bridge Theorem (`outFork_asymmetry_bridge`, generic all-`q`):**
substituting `forkSet_asymmetry_charge_nonempty` into `row_sum_defect_bound` shows that along
*every* `q`-vertex walk `u₀ → … → u_{q-1}` starting from a `w`-maximal vertex `u₀`, the combined
row excess is bounded solely by forward sink-failure mass `fwdSet` plus `q²` times the non-twin
fork-asymmetry mass `forkAsym`. -/
theorem outFork_asymmetry_bridge {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (w0 : ∀ x ∈ V, 0 ≤ w x) (hceil : HasCommonExitCeiling q D V w)
    (hrows : ∀ x ∈ V, mass V w ≤ row q D V w x)
    {u : ℕ → ℕ} (hw : IsOutWalk D V q u) (hmax : ∀ x ∈ V, w x ≤ w (u 0)) :
    ∑ i ∈ range q, (row q D V w (u i) - mass V w) +
      (q : ℚ) * ∑ j ∈ (range (q - 1)).filter (fun j => (forkSet D V (u j) (u (j + 1))).Nonempty),
        (row q D V w (u (j + 1)) - mass V w) ≤
      (q : ℚ) * ∑ j ∈ range (q - 1), mass (fwdSet D V (u j) (u (j + 1))) w +
      (q : ℚ) * (q : ℚ) * ∑ j ∈ range (q - 1), mass (forkAsym D V (u j) (u (j + 1))) w := by
  classical
  have hdef := row_sum_defect_bound hq free w w0 hw hmax
  have hstep : ∑ j ∈ range (q - 1),
      ((if (forkSet D V (u j) (u (j + 1))).Nonempty then row q D V w (u (j + 1)) - mass V w else 0) +
        mass (forkSet D V (u j) (u (j + 1))) w) ≤
      ∑ j ∈ range (q - 1), (q : ℚ) * mass (forkAsym D V (u j) (u (j + 1))) w := by
    refine sum_le_sum fun j hj => ?_
    have hjq : j + 1 < q := by have := mem_range.mp hj; omega
    have hs := hw.2 j hjq
    by_cases hne : (forkSet D V (u j) (u (j + 1))).Nonempty
    · simp only [hne, ite_true]
      exact forkSet_asymmetry_charge_nonempty hq free hceil hs hne
    · simp only [hne, ite_false, zero_add]
      exact forkSet_le_asymmetry hq free hceil hs (hrows _ (hw.1 _ hjq))
  have hfilt : ∑ j ∈ (range (q - 1)).filter (fun j => (forkSet D V (u j) (u (j + 1))).Nonempty),
      (row q D V w (u (j + 1)) - mass V w) =
      ∑ j ∈ range (q - 1),
        if (forkSet D V (u j) (u (j + 1))).Nonempty then row q D V w (u (j + 1)) - mass V w else 0 := by
    rw [sum_filter]
  rw [sum_add_distrib] at hdef
  rw [sum_add_distrib, ← mul_sum] at hstep
  have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hstep_q := mul_le_mul_of_nonneg_left hstep hqnn
  rw [hfilt]
  linarith

/-- **Strict generalization of `NoOutFork.smallRow_of_noOutFork`:**
under `SmallerSmallRow q |V|`, if every nonempty `N⁺(x)` admits a sink `s` (`fwdSet = ∅`)
whose out-fork partners all out-dominate `s` (`forkAsym = ∅`, covering both `NoOutFork` and
exact twin-fork neighborhoods), then `SmallRow q D V` holds for every nonnegative rational
weighting (and hence `q * r < |V|` for all `r`). -/
theorem smallRow_of_sink_twinFork {q : ℕ} (hq : 1 ≤ q)
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    (hsink : ∀ x ∈ V, (outN D V x).Nonempty →
      ∃ s ∈ outN D V x, fwdSet D V x s = ∅ ∧ forkAsym D V x s = ∅) :
    SmallRow q D V := by
  intro w w0 hne
  by_contra hcon
  push Not at hcon
  have hneA : ∀ x ∈ V, (outN D V x).Nonempty := by
    intro x hx
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have hlt := hcon x hx
    simp only [row, outW_eq_mass, he, mass, sum_empty, mul_zero, add_zero] at hlt
    exact absurd (single_le_sum (fun y hy => w0 y hy) hx) (not_le.mpr hlt)
  choose! sk hskA hskFwd hskAsym using fun x hx => hsink x hx (hneA x hx)
  obtain ⟨u0, hu0V, hmax⟩ := exists_max_image V w hne
  let u : ℕ → ℕ := fun i => sk^[i] u0
  have usucc : ∀ i, u (i + 1) = sk (u i) := fun i => Function.iterate_succ_apply' sk i u0
  have huV : ∀ i, u i ∈ V := by
    intro i
    induction i with
    | zero => exact hu0V
    | succ i ih => rw [usucc]; exact (mem_outN.mp (hskA _ ih)).1
  have hwalk : IsOutWalk D V q u :=
    ⟨fun i _ => huV i, fun i _ => by rw [usucc]; exact hskA _ (huV i)⟩
  have hceil := hasCommonExitCeiling_of_smaller small free w0 hcon
  have hbr := outFork_asymmetry_bridge hq free w0 hceil (fun x hx => (hcon x hx).le) hwalk hmax
  have hfwd0 : ∑ j ∈ range (q - 1), mass (fwdSet D V (u j) (u (j + 1))) w = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [usucc, hskFwd _ (huV j), mass, sum_empty]
  have hasym0 : ∑ j ∈ range (q - 1), mass (forkAsym D V (u j) (u (j + 1))) w = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [usucc, hskAsym _ (huV j), mass, sum_empty]
  have hpos1 : 0 < ∑ i ∈ range q, (row q D V w (u i) - mass V w) :=
    sum_pos (fun i _ => sub_pos.mpr (hcon _ (huV i))) (nonempty_range_iff.mpr (by omega))
  have hnn2 : 0 ≤ (q : ℚ) * ∑ j ∈ (range (q - 1)).filter
      (fun j => (forkSet D V (u j) (u (j + 1))).Nonempty), (row q D V w (u (j + 1)) - mass V w) :=
    mul_nonneg (Nat.cast_nonneg q) (sum_nonneg fun j _ => sub_nonneg.mpr (hcon _ (huV _)).le)
  rw [hfwd0, hasym0, mul_zero, mul_zero, add_zero] at hbr
  linarith

/-! ### Section 5: Direct Hook into `ShortestCycleWeights.Model` (All 16 Open Capstone Contexts) -/

/-- **Direct common-exit ceiling on `ShortestCycleWeights.Model` (NO `SmallerSmallRow` needed!):**
proved directly from `X.minimal` via `outContract_qfree` on the trimmed out-uniform digraph `F`. -/
theorem model_common_exit_ceiling {q budget : ℕ} (X : Model q budget) :
    HasCommonExitCeiling q X.D X.V (fun x => (X.weights x : ℚ)) := by
  classical
  intro M hMV hM2 P hPout hcom
  by_contra hgt
  push Not at hgt
  let wq : ℕ → ℚ := fun x => (X.weights x : ℚ)
  let F : CH.Digraph := fun x y => if x ∈ M ∧ y ∉ M then decide (y ∈ P) else X.D x y
  have hsub : ∀ a b, F a b = true → X.D a b = true := by
    intro a b hab
    by_cases hcut : a ∈ M ∧ b ∉ M
    · exact hcom a hcut.1 b (by simpa [F, hcut] using hab)
    · simpa [F, hcut] using hab
  have hout : OutUniform F X.V M := by
    intro a ha b hb z _ hzM; simp [F, ha, hb, hzM]
  obtain ⟨m, hm⟩ := card_pos.mp (by omega : 0 < M.card)
  let V' := representativeSet X.V M m
  let F' := outContract F M m
  let wNat : ℕ → ℕ := fun x => if x = m then ∑ y ∈ M, X.weights y else X.weights x
  have hcast : ∀ x, (wNat x : ℚ) = contractWeight M m wq x := by
    intro x
    by_cases hxm : x = m
    · simp [wNat, contractWeight, hxm, mass, wq]
    · simp [wNat, contractWeight, hxm, wq]
  have hV'ne : V'.Nonempty := ⟨m, mem_insert_self _ _⟩
  have hV'free : QFree F' V' q := outContract_qfree (qfree_sub hsub X.free) hMV hm hout
  have hV'pos : ∀ x ∈ V', 0 < wNat x := by
    intro x hx
    by_cases hxm : x = m
    · simp only [wNat, hxm, ite_true]
      exact sum_pos (fun y hy => X.positive y (hMV hy)) ⟨m, hm⟩
    · simp only [wNat, hxm, ite_false]
      exact X.positive x (representative_subset hMV hm hx)
  have hmass_eq : ((∑ x ∈ V', wNat x : ℕ) : ℚ) = mass X.V wq := by
    calc ((∑ x ∈ V', wNat x : ℕ) : ℚ)
        = ∑ x ∈ V', (wNat x : ℚ) := by push_cast; rfl
      _ = mass V' (contractWeight M m wq) := sum_congr rfl fun x _ => hcast x
      _ = mass X.V wq := contractWeight_mass hMV hm wq
  have hV'bound : ∑ x ∈ V', wNat x ≤ budget := by
    have hsum_eq : ∑ x ∈ V', wNat x = ∑ x ∈ X.V, X.weights x := by
      have : ((∑ x ∈ V', wNat x : ℕ) : ℚ) = ((∑ x ∈ X.V, X.weights x : ℕ) : ℚ) := by
        rw [hmass_eq]; simp [mass, wq]
      exact_mod_cast this
    rw [hsum_eq]; exact X.bounded
  have hV'strict : ShenPrimeTransition.Strict q F' V' wNat := by
    intro x hx
    have hfun : (fun v => (wNat v : ℚ)) = contractWeight M m wq := funext hcast
    rw [hfun, contractWeight_mass hMV hm wq]
    by_cases hxm : x = m
    · subst x
      rw [outContract_root_row F hm wq]
      have hexact : outW F (X.V \ M) wq m = mass P wq := by
        unfold outW mass
        calc ∑ y ∈ X.V \ M, (if F m y = true then wq y else 0)
            = ∑ y ∈ X.V \ M, if y ∈ P then wq y else 0 :=
                sum_congr rfl fun y hy => by simp [F, hm, (mem_sdiff.mp hy).2]
          _ = ∑ y ∈ (X.V \ M).filter (fun y => y ∈ P), wq y := (sum_filter _ _).symm
          _ = ∑ y ∈ P, wq y := by
                congr 1; ext y; simp only [mem_filter]
                exact ⟨And.right, fun hy => ⟨hPout hy, hy⟩⟩
      rwa [hexact]
    · have hxE : x ∈ X.V \ M := mem_sdiff.mpr (representative_outside hx hxm)
      have hxV : x ∈ X.V := (mem_sdiff.mp hxE).1
      have hsame : row q F X.V wq x = row q X.D X.V wq x := by
        simp [row, outW, F, (mem_sdiff.mp hxE).2]
      have hgain := outContract_exterior_row_le (D := F) (q := q) hMV hm hxE
        (fun i hi => Nat.cast_nonneg (X.weights i))
      exact (X.strict x hxV).trans_le (hsame ▸ hgain)
  have hlt : V'.card < X.V.card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨representative_subset hMV hm, representative_ne hMV hm hM2⟩)
  have hle := X.minimal F' V' wNat hV'ne hV'free hV'pos hV'bound hV'strict
  omega

/-- Every non-adjacent pair `{a, b}` in `Model q budget` pays strict bilateral out-asymmetry;
neither vertex can out-dominate the other. -/
theorem model_no_nonadj_outDominated {q budget : ℕ} (hq : 1 ≤ q) (X : Model q budget)
    {a b : ℕ} (ha : a ∈ X.V) (hb : b ∈ X.V) (hne : a ≠ b)
    (hab : X.D a b = false) (hba : X.D b a = false) :
    ¬ outN X.D X.V a ⊆ outN X.D X.V b :=
  no_nonadj_outDominated hq X.free (model_common_exit_ceiling X) ha hb hne hab hba
    (Nat.cast_nonneg _) (X.strict a ha)

/-- **Direct `Model q budget` Out-Fork / Twin-Asymmetry Bridge:**
along every `q`-vertex walk `u₀ → … → u_{q-1}` from a maximum-weight vertex `u₀` in a
normalized minimal countermodel `X : Model q budget`, the weighted `fwdSet` + `q * forkAsym`
defect strictly exceeds `(∑_{i < q} (row_q(u_i) - mass V w)) / q`. -/
theorem model_outFork_asymmetry_bridge {q budget : ℕ} (hq : 1 ≤ q) (X : Model q budget)
    {u : ℕ → ℕ} (hw : IsOutWalk X.D X.V q u)
    (hmax : ∀ x ∈ X.V, X.weights x ≤ X.weights (u 0)) :
    let w : ℕ → ℚ := fun x => (X.weights x : ℚ)
    ∑ i ∈ range q, (row q X.D X.V w (u i) - mass X.V w) +
      (q : ℚ) * ∑ j ∈ (range (q - 1)).filter
        (fun j => (forkSet X.D X.V (u j) (u (j + 1))).Nonempty),
          (row q X.D X.V w (u (j + 1)) - mass X.V w) ≤
      (q : ℚ) * ∑ j ∈ range (q - 1), mass (fwdSet X.D X.V (u j) (u (j + 1))) w +
      (q : ℚ) * (q : ℚ) * ∑ j ∈ range (q - 1), mass (forkAsym X.D X.V (u j) (u (j + 1))) w :=
  outFork_asymmetry_bridge hq X.free (fun x _ => Nat.cast_nonneg _)
    (model_common_exit_ceiling X) (fun x hx => (X.strict x hx).le) hw
    (fun x hx => by exact_mod_cast hmax x hx)

/-- In every `Model q budget` (`1 ≤ q`), along every `q`-vertex walk from a max-weight vertex,
at least one step has either a forward arc (`fwdSet ≠ ∅`, non-sink) or a strictly asymmetric
out-fork (`forkAsym ≠ ∅`). -/
theorem model_exists_fwd_or_asym_step {q budget : ℕ} (hq : 1 ≤ q) (X : Model q budget)
    {u : ℕ → ℕ} (hw : IsOutWalk X.D X.V q u)
    (hmax : ∀ x ∈ X.V, X.weights x ≤ X.weights (u 0)) :
    ∃ j < q - 1, (fwdSet X.D X.V (u j) (u (j + 1))).Nonempty ∨
      (forkAsym X.D X.V (u j) (u (j + 1))).Nonempty := by
  by_contra hall
  push Not at hall
  let w : ℕ → ℚ := fun x => (X.weights x : ℚ)
  have hbr := model_outFork_asymmetry_bridge hq X hw hmax
  dsimp only at hbr
  have hfwd0 : ∑ j ∈ range (q - 1), mass (fwdSet X.D X.V (u j) (u (j + 1))) w = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [(hall j (mem_range.mp hj)).1, mass, sum_empty]
  have hasym0 : ∑ j ∈ range (q - 1), mass (forkAsym X.D X.V (u j) (u (j + 1))) w = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [(hall j (mem_range.mp hj)).2, mass, sum_empty]
  have hpos : 0 < ∑ i ∈ range q, (row q X.D X.V w (u i) - mass X.V w) :=
    sum_pos (fun i hi => sub_pos.mpr (X.strict _ (hw.1 i (mem_range.mp hi))))
      (nonempty_range_iff.mpr (by omega))
  have hnn : 0 ≤ (q : ℚ) * ∑ j ∈ (range (q - 1)).filter
      (fun j => (forkSet X.D X.V (u j) (u (j + 1))).Nonempty),
        (row q X.D X.V w (u (j + 1)) - mass X.V w) :=
    mul_nonneg (Nat.cast_nonneg q)
      (sum_nonneg fun j hj => sub_nonneg.mpr
        (X.strict _ (hw.1 _ (by have := mem_range.mp (mem_filter.mp hj).1; omega))).le)
  rw [hfwd0, hasym0, mul_zero, mul_zero, add_zero] at hbr
  linarith

end LeanCH.BR.OutForkDefect

/-- info: 'LeanCH.BR.OutForkDefect.walk_overlap_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.walk_overlap_defect

/-- info: 'LeanCH.BR.OutForkDefect.order_defect_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.order_defect_bound

/-- info: 'LeanCH.BR.OutForkDefect.independent_pair_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.independent_pair_asymmetry

/-- info: 'LeanCH.BR.OutForkDefect.independent_pair_symmDiff_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.independent_pair_symmDiff_floor

/-- info: 'LeanCH.BR.OutForkDefect.forkSet_asymmetry_charge_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.forkSet_asymmetry_charge_nonempty

/-- info: 'LeanCH.BR.OutForkDefect.outFork_asymmetry_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.outFork_asymmetry_bridge

/-- info: 'LeanCH.BR.OutForkDefect.smallRow_of_sink_twinFork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.smallRow_of_sink_twinFork

/-- info: 'LeanCH.BR.OutForkDefect.model_common_exit_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.model_common_exit_ceiling

/-- info: 'LeanCH.BR.OutForkDefect.model_outFork_asymmetry_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.model_outFork_asymmetry_bridge

/-- info: 'LeanCH.BR.OutForkDefect.model_exists_fwd_or_asym_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.OutForkDefect.model_exists_fwd_or_asym_step
