import checkpoints.graph_classes_20261130.OutForkDefect
import checkpoints.graph_classes_20261130.DominanceCycle

/-!
# Phase 2: Transitive-Arc Ceiling, Minimal Out-Closed Terminal Clusters, and Weighted ABCZ Step Selection

Extends `OutForkDefect.lean` with generic, finite-`n`, all-`(q, r)` structural laws that squeeze
the `fwdSet` term in `outFork_asymmetry_bridge` and formalize the exact sink vs. cyclic-cluster
dichotomy inside out-neighborhoods:

1. **4-way out-neighborhood partition, transitive-arc ceiling, and `DominanceCycle` hook:**
   - `outN_four_way_mass`: under `2 ≤ q`, `N⁺(u) = {s} ⊔ fwdSet(u, s) ⊔ bwdSet(u, s) ⊔ forkSet(u, s)`.
   - `transitive_arc_ceiling`: `w u + w s + q * mass(fwdSet(u, s)) ≤ W` via `HasCommonExitCeiling` on `M = {u, s}`.
   - `reverse_nbhd_excess_bound` & `excess_degree_non_dominating_source`: eliminates `fwdSet` from
     `row_q(u) - W`, forcing `(bwdSet ∪ forkSet).Nonempty` whenever `(q - 1) * w s < row_q(u) - W`.
   - `model_terminal_bwd_or_fork`: translates `DominanceCycle.model_terminal` into
     `∃ t ∈ X.V, ∀ s ∈ N⁺(t), (bwdSet(t, s) ∪ forkSet(t, s)).Nonempty`.
2. **Pure `Finset` minimal out-closed cluster (`IsTerminalCluster`) dichotomy inside `N⁺(u)`:**
   - `exists_terminalCluster` & `terminalCluster_dichotomy`: every nonempty `N⁺(u)` contains a
     cardinality-minimal out-closed subset `T`, which is either a singleton sink `{s}` with
     `fwdSet(u, s) = ∅` or a strongly connected sinkless cluster of order `≥ q + 1`.
3. **Self-contained direct weighted ABCZ harmonic bound & optimal step selection:**
   - `weighted_digon_free_fwd_step`: zero-machinery `2 * mass(fwdSet(u, s)) < mass(T)` for `2 ≤ q`.
   - `weighted_abcz_harmonic_bound`: direct zero-blowup weighted integer ABCZ Theorem 2.2,
     `(q + 1) / 2 ≤ ∑ x ∈ W, w x / (outW_nat(W, w, x) + 1)`.
   - `terminalCluster_abcz_nat_step` & `terminalCluster_abcz_rat_step`: upgrades `< 1/2` to
     `(q + 1) * (mass(fwdSet) + 1) ≤ 2 * mass(T)` (positive integers) and
     `(q + 1) * mass(fwdSet) < 2 * mass(T)` (arbitrary positive rationals).
4. **Upgraded `Model q budget` terminal-cluster walk bridge (`model_terminal_cluster_walk_bridge`):**
   - Builds a `q`-vertex walk from a max-weight vertex `u₀` where every step is either a sink
     (`fwdSet = ∅`, leaving pure `q² * forkAsym`) or enters a strongly connected cyclic terminal
     cluster `T_j ⊆ N⁺(u_j)` of order `≥ q + 1` satisfying the sharp `2 / (q + 1)` ABCZ bound.
-/

namespace LeanCH.BR.TerminalClusterDefect
open Finset BRq2 BRq3 BR45 BRsub WeightedSD OutFork CommonExitMargin OutForkDefect
open Closure.ShortestCycleWeights

variable {D : CH.Digraph} {V : Finset ℕ}

/-! ### Section 1: 4-Way Partition, Transitive-Arc Ceiling & `DominanceCycle` Hook -/

/-- Out-neighbors of `u` that beat `s` inside `N⁺(u)` (empty iff `s` is a source of `N⁺(u)`). -/
def bwdSet (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) : Finset ℕ :=
  (outN D V u).filter (fun y => D y s = true)

lemma bwdSet_subset (D : CH.Digraph) (V : Finset ℕ) (u s : ℕ) :
    bwdSet D V u s ⊆ outN D V u :=
  filter_subset _ _

/-- **4-way disjoint mass decomposition of `N⁺(u)` relative to `s ∈ N⁺(u)` (`2 ≤ q`):**
`mass (outN D V u) w = w s + mass (fwdSet u s) w + mass (bwdSet u s) w + mass (forkSet u s) w`. -/
theorem outN_four_way_mass {q : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    (w : ℕ → ℚ) {u s : ℕ} (hs : s ∈ outN D V u) :
    mass (outN D V u) w =
      w s + mass (fwdSet D V u s) w + mass (bwdSet D V u s) w + mass (forkSet D V u s) w := by
  have hsV : s ∈ V := (mem_outN.mp hs).1
  have hno_loop : ¬ D s s = true := loopfree free (by omega) hsV
  have hpart : outN D V u =
      insert s (fwdSet D V u s ∪ (bwdSet D V u s ∪ forkSet D V u s)) := by
    ext y
    simp only [mem_insert, mem_union, fwdSet, bwdSet, forkSet, mem_filter]
    constructor
    · intro hy
      by_cases hys : y = s
      · exact Or.inl hys
      · right
        cases hsy : D s y with
        | true => exact Or.inl ⟨hy, rfl⟩
        | false =>
          cases hys' : D y s with
          | true => exact Or.inr (Or.inl ⟨hy, rfl⟩)
          | false => exact Or.inr (Or.inr ⟨hy, hys, rfl, rfl⟩)
    · rintro (rfl | ⟨hy, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩) <;> assumption
  have hs_not : s ∉ fwdSet D V u s ∪ (bwdSet D V u s ∪ forkSet D V u s) := by
    simp only [mem_union, fwdSet, bwdSet, forkSet, mem_filter, not_or]
    exact ⟨fun h => hno_loop h.2, fun h => hno_loop h.2, fun h => h.2.1 rfl⟩
  have hd_fb : Disjoint (fwdSet D V u s) (bwdSet D V u s) := by
    rw [disjoint_left]
    intro y hf hb
    have hyV : y ∈ V := (mem_outN.mp (mem_filter.mp hf).1).1
    exact digonfree free hq hsV hyV (mem_filter.mp hf).2 (mem_filter.mp hb).2
  have hd_bf : Disjoint (bwdSet D V u s) (forkSet D V u s) := by
    rw [disjoint_left]
    intro y hb hf
    exact Bool.noConfusion ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hf).2.2.2)
  have hd_f_bf : Disjoint (fwdSet D V u s) (bwdSet D V u s ∪ forkSet D V u s) :=
    disjoint_union_right.mpr ⟨hd_fb, disjoint_fwdSet_forkSet D V u s⟩
  unfold mass
  rw [hpart, sum_insert hs_not, sum_union hd_f_bf, sum_union hd_bf]
  ring

/-- **Transitive-arc ceiling:** applying `HasCommonExitCeiling` to the arc `M = {u, s}`
and common exits `P = fwdSet(u, s)` bounds `fwdSet(u, s)` directly by `(W - w u - w s) / q`. -/
theorem transitive_arc_ceiling {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hu : u ∈ V) (hs : s ∈ outN D V u) :
    w u + w s + (q : ℚ) * mass (fwdSet D V u s) w ≤ mass V w := by
  obtain ⟨hsV, hus⟩ := mem_outN.mp hs
  have hne : u ≠ s := by
    rintro rfl
    exact loopfree free hq hu hus
  let M : Finset ℕ := {u, s}
  have hMV : M ⊆ V := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [mem_singleton.mp hx]; exact hsV
  have hM2 : 2 ≤ M.card := by simp [M, card_pair hne]
  have hPout : fwdSet D V u s ⊆ V \ M := by
    intro y hy
    obtain ⟨hyu, hsy⟩ := mem_filter.mp hy
    obtain ⟨hyV, huy⟩ := mem_outN.mp hyu
    refine mem_sdiff.mpr ⟨hyV, ?_⟩
    intro hyM
    rcases mem_insert.mp hyM with rfl | hys
    · exact loopfree free hq hyV huy
    · rw [mem_singleton.mp hys] at hsy
      exact loopfree free hq hsV hsy
  have hcom : ∀ x ∈ M, ∀ y ∈ fwdSet D V u s, D x y = true := by
    intro x hx y hy
    obtain ⟨hyu, hsy⟩ := mem_filter.mp hy
    rcases mem_insert.mp hx with rfl | hxs
    · exact (mem_outN.mp hyu).2
    · rw [mem_singleton.mp hxs]; exact hsy
  have hc := hceil M hMV hM2 (fwdSet D V u s) hPout hcom
  have hmassM : mass M w = w u + w s := by simp [mass, M, sum_pair hne]
  rw [hmassM] at hc
  exact hc

/-- **Reverse-neighborhood excess bound:** subtracting `transitive_arc_ceiling` from `row_q(u)`
cancels `w u` and eliminates `fwdSet(u, s)` completely. -/
theorem reverse_nbhd_excess_bound {q : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hu : u ∈ V) (hs : s ∈ outN D V u) :
    row q D V w u - mass V w ≤
      ((q : ℚ) - 1) * w s + (q : ℚ) * mass (bwdSet D V u s) w +
        (q : ℚ) * mass (forkSet D V u s) w := by
  have hceil' := transitive_arc_ceiling (by omega) free hceil hu hs
  have h4 := outN_four_way_mass hq free w hs
  rw [row, outW_eq_mass, h4]
  linarith

/-- **Excess-degree non-dominating-source law:** whenever `row_q(u) - W > (q - 1) * w s`
(e.g., an unweighted vertex with `d⁺(u) ≥ r + 1` in `|V| ≤ qr`), `s` cannot beat every other
out-neighbor of `u`: `(bwdSet u s ∪ forkSet u s).Nonempty`. -/
theorem excess_degree_non_dominating_source {q : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hu : u ∈ V) (hs : s ∈ outN D V u)
    (hex : ((q : ℚ) - 1) * w s < row q D V w u - mass V w) :
    (bwdSet D V u s ∪ forkSet D V u s).Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty, union_eq_empty] at he
  have hrev := reverse_nbhd_excess_bound hq free hceil hu hs
  rw [he.1, he.2] at hrev
  simp only [mass, sum_empty, mul_zero, add_zero] at hrev
  unfold mass at hex
  linarith

/-- Combining `reverse_nbhd_excess_bound` with `forkSet_asymmetry_charge_nonempty` when
`(forkSet D V u s).Nonempty` eliminates both `fwdSet` and `forkSet` in two vertices. -/
theorem source_fork_asymmetry_bound {q : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hu : u ∈ V) (hs : s ∈ outN D V u) (hne : (forkSet D V u s).Nonempty) :
    (row q D V w u - mass V w) + (q : ℚ) * (row q D V w s - mass V w) ≤
      ((q : ℚ) - 1) * w s + (q : ℚ) * mass (bwdSet D V u s) w +
        (q : ℚ) * (q : ℚ) * mass (forkAsym D V u s) w := by
  have hrev := reverse_nbhd_excess_bound hq free hceil hu hs
  have hfk := forkSet_asymmetry_charge_nonempty (by omega) free hceil hs hne
  have hfk_q := mul_le_mul_of_nonneg_left hfk (Nat.cast_nonneg q : (0 : ℚ) ≤ q)
  linarith

/-- **Direct hook to `DominanceCycle.model_terminal`:** in every normalized minimal countermodel
`X : Model q budget` (`3 ≤ q`), there exists a vertex `t ∈ X.V` where no out-neighbor `s ∈ N⁺(t)`
dominates all other out-neighbors of `t` — i.e., `(bwdSet t s ∪ forkSet t s).Nonempty` for every
`s ∈ N⁺(t)`. -/
theorem model_terminal_bwd_or_fork {q budget : ℕ} (X : Model q budget) (hq : 3 ≤ q) :
    ∃ t ∈ X.V, ∀ s ∈ outN X.D X.V t, (bwdSet X.D X.V t s ∪ forkSet X.D X.V t s).Nonempty := by
  obtain ⟨t, htV, hmiss⟩ := DominanceCycle.model_terminal X hq
  refine ⟨t, htV, fun s hs => ?_⟩
  obtain ⟨z, hz, hzne, hsz⟩ := hmiss s hs
  cases hzs : X.D z s with
  | true => exact ⟨z, mem_union_left _ (mem_filter.mpr ⟨hz, hzs⟩)⟩
  | false => exact ⟨z, mem_union_right _ (mem_filter.mpr ⟨hz, hzne, hsz, hzs⟩)⟩

/-! ### Section 2: Minimal Out-Closed Terminal Clusters (Pure `Finset` Dichotomy) -/

/-- `T` is a nonempty out-closed subset of `A` under `D`. -/
def IsOutClosed (D : CH.Digraph) (A T : Finset ℕ) : Prop :=
  T ⊆ A ∧ T.Nonempty ∧ ∀ x ∈ T, ∀ y ∈ A, D x y = true → y ∈ T

/-- `T` is a cardinality-minimal nonempty out-closed subset of `A` (a terminal SCC of `D[A]`). -/
def IsTerminalCluster (D : CH.Digraph) (A T : Finset ℕ) : Prop :=
  IsOutClosed D A T ∧ ∀ T', IsOutClosed D A T' → T.card ≤ T'.card

/-- Every nonempty finite set `A` contains a minimal out-closed terminal cluster `T`. -/
theorem exists_terminalCluster (D : CH.Digraph) {A : Finset ℕ} (hne : A.Nonempty) :
    ∃ T, IsTerminalCluster D A T := by
  classical
  let C := A.powerset.filter (fun T => IsOutClosed D A T)
  have hAC : A ∈ C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, Subset.rfl, hne, fun _ _ _ hy _ => hy⟩
  obtain ⟨T, hTC, hmin⟩ := exists_min_image C Finset.card ⟨A, hAC⟩
  refine ⟨T, (mem_filter.mp hTC).2, fun T' hT' => ?_⟩
  exact hmin T' (mem_filter.mpr ⟨mem_powerset.mpr hT'.1, hT'⟩)

/-- Inside an out-closed subset `T ⊆ N⁺(u)`, `fwdSet(u, s)` coincides identically with `outN D T s`. -/
lemma fwdSet_eq_outN_of_outClosed {u s : ℕ} {T : Finset ℕ}
    (hT : IsOutClosed D (outN D V u) T) (hs : s ∈ T) :
    fwdSet D V u s = outN D T s := by
  ext y
  simp only [fwdSet, mem_filter]
  constructor
  · rintro ⟨hyu, hsy⟩
    exact mem_outN.mpr ⟨hT.2.2 s hs y hyu hsy, hsy⟩
  · intro hy
    obtain ⟨hyT, hsy⟩ := mem_outN.mp hy
    exact ⟨hT.1 hyT, hsy⟩

lemma fwdSet_subset_erase_of_outClosed {q u s : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {T : Finset ℕ} (hT : IsOutClosed D (outN D V u) T) (hs : s ∈ T) :
    fwdSet D V u s ⊆ T.erase s := by
  rw [fwdSet_eq_outN_of_outClosed hT hs]
  intro y hy
  obtain ⟨hyT, hsy⟩ := mem_outN.mp hy
  refine mem_erase.mpr ⟨?_, hyT⟩
  rintro rfl
  exact loopfree free hq (outN_subset (hT.1 hs)) hsy

private lemma card_gt_q_of_sinkless {q : ℕ} {T : Finset ℕ}
    (free : QFree D T q) (hne : T.Nonempty) (hsinkless : ∀ x ∈ T, (outN D T x).Nonempty) :
    q + 1 ≤ T.card := by
  classical
  choose! nxt hnxt using hsinkless
  obtain ⟨a0, ha0⟩ := hne
  let f : ℕ → ℕ := fun k => nxt^[k] a0
  have hf_succ : ∀ k, f (k + 1) = nxt (f k) := fun k => Function.iterate_succ_apply' nxt k a0
  have hf_mem : ∀ k, f k ∈ T := by
    intro k
    induction k with
    | zero => exact ha0
    | succ k ih =>
      rw [hf_succ]
      exact (mem_outN.mp (hnxt (f k) ih)).1
  have hf_step : ∀ k, D (f k) (f (k + 1)) = true := by
    intro k
    rw [hf_succ]
    exact (mem_outN.mp (hnxt (f k) (hf_mem k))).2
  have hwalk : ∀ i d, Walk D T (f i) (f (i + d)) d := by
    intro i d
    induction d with
    | zero => exact .refl _
    | succ d ih =>
      exact (ih).snoc (hf_mem (i + d + 1)) (hf_step (i + d))
  by_contra hlt
  have hle : T.card < T.card + 1 := Nat.lt_succ_self _
  have hmaps : Set.MapsTo f (↑(range (T.card + 1))) (↑T) := fun k _ => hf_mem k
  have hcard_lt : T.card < (range (T.card + 1)).card := by simp
  obtain ⟨i, hi, j, hj, hne_ij, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hi' : i < T.card + 1 := mem_range.mp hi
  have hj' : j < T.card + 1 := mem_range.mp hj
  rcases lt_or_gt_of_ne hne_ij with hij | hji
  · have hw := hwalk i (j - i)
    rw [show i + (j - i) = j by omega, ← heq] at hw
    exact free (f i) (j - i) (by omega) (by omega) hw
  · have hw := hwalk j (i - j)
    rw [show j + (i - j) = i by omega, heq] at hw
    exact free (f j) (i - j) (by omega) (by omega) hw

private lemma terminalCluster_strongly_connected {A T : Finset ℕ}
    (hT : IsTerminalCluster D A T) :
    ∀ x ∈ T, ∀ y ∈ T, ∃ k, Walk D T x y k := by
  classical
  intro x hx
  let R := T.filter (fun z => ∃ k, Walk D T x z k)
  have hRsub : R ⊆ T := filter_subset _ _
  have hxR : x ∈ R := mem_filter.mpr ⟨hx, 0, .refl x⟩
  have hRclosed : IsOutClosed D A R := by
    refine ⟨hRsub.trans hT.1.1, ⟨x, hxR⟩, fun a ha b hb hab => ?_⟩
    obtain ⟨haT, k, hxa⟩ := mem_filter.mp ha
    have hbT : b ∈ T := hT.1.2.2 a haT b hb hab
    exact mem_filter.mpr ⟨hbT, k + 1, hxa.snoc hbT hab⟩
  have hReq : R = T := eq_of_subset_of_card_le hRsub (hT.2 R hRclosed)
  intro y hy
  rw [← hReq] at hy
  exact (mem_filter.mp hy).2

/-- **Sink vs. Cyclic Terminal Cluster Dichotomy inside `N⁺(u)`:**
every minimal out-closed cluster `T ⊆ N⁺(u)` in a `q`-free digraph (`1 ≤ q`) is either:
(a) a singleton sink `{s}` with `fwdSet(u, s) = ∅`, or
(b) a strongly connected sinkless cluster of order `≥ q + 1`. -/
theorem terminalCluster_dichotomy {q u : ℕ} (free : QFree D V q)
    {T : Finset ℕ} (hT : IsTerminalCluster D (outN D V u) T) :
    (∃ s, T = {s} ∧ fwdSet D V u s = ∅) ∨
      (q + 1 ≤ T.card ∧ (∀ s ∈ T, (outN D T s).Nonempty) ∧
        (∀ x ∈ T, ∀ y ∈ T, ∃ k, Walk D T x y k)) := by
  by_cases hsink : ∃ s ∈ T, ¬ (outN D T s).Nonempty
  · obtain ⟨s, hsT, hns⟩ := hsink
    have hempty : outN D T s = ∅ := not_nonempty_iff_eq_empty.mp hns
    have hsing_closed : IsOutClosed D (outN D V u) {s} := by
      refine ⟨singleton_subset_iff.mpr (hT.1.1 hsT), singleton_nonempty s, fun x hx y hy hxy => ?_⟩
      rw [mem_singleton.mp hx] at hxy
      have hyT : y ∈ T := hT.1.2.2 s hsT y hy hxy
      have : y ∈ outN D T s := mem_outN.mpr ⟨hyT, hxy⟩
      rw [hempty] at this
      exact absurd this (notMem_empty y)
    have hTeq : T = {s} := by
      have hcard : T.card ≤ 1 := by simpa using hT.2 {s} hsing_closed
      have hsub : {s} ⊆ T := singleton_subset_iff.mpr hsT
      exact (eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
    left
    refine ⟨s, hTeq, ?_⟩
    rw [fwdSet_eq_outN_of_outClosed hT.1 hsT, hempty]
  · right
    push Not at hsink
    have hsinkless : ∀ s ∈ T, (outN D T s).Nonempty := hsink
    have hfreeT : QFree D T q := free.mono_set (hT.1.1.trans outN_subset)
    have hord : q + 1 ≤ T.card := card_gt_q_of_sinkless hfreeT hT.1.2.1 hsinkless
    exact ⟨hord, hsinkless, terminalCluster_strongly_connected hT⟩

/-! ### Section 3: Weighted Digon-Free Averaging & Direct Zero-Blowup Weighted ABCZ -/

/-- **Zero-import weighted digon-free averaging (`2 ≤ q`, `0 < w` on `T`):**
every nonempty out-closed cluster `T ⊆ N⁺(u)` contains a vertex `s ∈ T` with
`2 * mass (fwdSet D V u s) w < mass T w`. -/
theorem weighted_digon_free_fwd_step {q u : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    {T : Finset ℕ} (hT : IsOutClosed D (outN D V u) T)
    {w : ℕ → ℚ} (hwpos : ∀ x ∈ T, 0 < w x) :
    ∃ s ∈ T, 2 * mass (fwdSet D V u s) w < mass T w := by
  have hTV : T ⊆ V := hT.1.trans outN_subset
  have hpair : 2 * ∑ x ∈ T, w x * mass (outN D T x) w ≤
      mass T w * mass T w - ∑ x ∈ T, w x * w x := by
    have h1 : ∀ x ∈ T, w x * mass (outN D T x) w =
        ∑ y ∈ T, if D x y = true then w x * w y else 0 := by
      intro x _
      unfold mass
      rw [mul_sum, outN, sum_filter]
    have hsum1 : ∑ x ∈ T, w x * mass (outN D T x) w =
        ∑ x ∈ T, ∑ y ∈ T, if D x y = true then w x * w y else 0 :=
      sum_congr rfl h1
    have hsum2 : ∑ x ∈ T, w x * mass (outN D T x) w =
        ∑ x ∈ T, ∑ y ∈ T, if D y x = true then w x * w y else 0 := by
      rw [hsum1, sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    have h2 : 2 * ∑ x ∈ T, w x * mass (outN D T x) w =
        ∑ x ∈ T, ∑ y ∈ T,
          ((if D x y = true then w x * w y else 0) + (if D y x = true then w x * w y else 0)) := by
      rw [two_mul]
      conv_lhs => arg 1; rw [hsum1]
      conv_lhs => arg 2; rw [hsum2]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => (sum_add_distrib).symm
    have hrhs : mass T w * mass T w - ∑ x ∈ T, w x * w x =
        ∑ x ∈ T, ∑ y ∈ T, (if x = y then 0 else w x * w y) := by
      unfold mass
      rw [sum_mul]
      have hsq : ∑ x ∈ T, w x * w x = ∑ x ∈ T, ∑ y ∈ T, if x = y then w x * w y else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [sum_ite_eq T x (fun y => w x * w y)]
        simp [hx]
      rw [hsq, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    rw [h2, hrhs]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
    by_cases hxy : x = y
    · subst hxy
      have hnl : ¬ D x x = true := loopfree free (by omega) (hTV hx)
      simp [hnl]
    · simp only [hxy, ite_false]
      have hnn : 0 ≤ w x * w y := mul_nonneg (hwpos x hx).le (hwpos y hy).le
      by_cases hd1 : D x y = true
      · have hd2 : ¬ D y x = true := fun h => digonfree free hq (hTV hx) (hTV hy) hd1 h
        simp [hd1, hd2]
      · by_cases hd2 : D y x = true
        · simp [hd1, hd2]
        · simp [hd1, hd2, hnn]
  have hsq_pos : 0 < ∑ x ∈ T, w x * w x :=
    sum_pos (fun x hx => mul_pos (hwpos x hx) (hwpos x hx)) hT.2.1
  have hlt_sum : ∑ x ∈ T, w x * (2 * mass (outN D T x) w) < ∑ x ∈ T, w x * mass T w := by
    have hL : ∑ x ∈ T, w x * (2 * mass (outN D T x) w) =
        2 * ∑ x ∈ T, w x * mass (outN D T x) w := by
      rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
    have hR : ∑ x ∈ T, w x * mass T w = mass T w * mass T w := by
      rw [← sum_mul]; rfl
    linarith
  by_contra hall
  push Not at hall
  have hge : ∑ x ∈ T, w x * mass T w ≤ ∑ x ∈ T, w x * (2 * mass (outN D T x) w) := by
    refine sum_le_sum fun x hx => ?_
    have hx' := hall x hx
    rw [fwdSet_eq_outN_of_outClosed hT hx] at hx'
    exact mul_le_mul_of_nonneg_left hx' (hwpos x hx).le
  linarith

/-- Integer out-neighborhood weight inside `W`. -/
private def outWNat (D : CH.Digraph) (W : Finset ℕ) (w : ℕ → ℕ) (x : ℕ) : ℕ :=
  ∑ y ∈ outN D W x, w y

/-- Direct weighted harmonic potential `∑_{x ∈ W} w(x) / (outW_nat(W, w, x) + 1)`. -/
def weightedHarmPot (D : CH.Digraph) (W : Finset ℕ) (w : ℕ → ℕ) : ℚ :=
  ∑ x ∈ W, (w x : ℚ) / ((outWNat D W w x : ℚ) + 1)

private lemma outWNat_pos {W : Finset ℕ} {w : ℕ → ℕ} (hpos : ∀ x ∈ W, 1 ≤ w x)
    {x : ℕ} (hne : (outN D W x).Nonempty) : 1 ≤ outWNat D W w x := by
  obtain ⟨y, hy⟩ := hne
  have hyW : y ∈ W := (mem_outN.mp hy).1
  calc 1 ≤ w y := hpos y hyW
    _ ≤ ∑ z ∈ outN D W x, w z := single_le_sum (fun _ _ => Nat.zero_le _) hy

/-- Single unit decrement of integer weight at `v ∈ W`: if `w v = 1`, erase `v` from `W`;
otherwise keep `W` and decrement `w v` by `1`. -/
private def decSet (W : Finset ℕ) (w : ℕ → ℕ) (v : ℕ) : Finset ℕ :=
  if w v ≤ 1 then W.erase v else W

private def decW (w : ℕ → ℕ) (v : ℕ) : ℕ → ℕ :=
  fun x => if x = v then w v - 1 else w x

private lemma dec_total_mass {W : Finset ℕ} {w : ℕ → ℕ} {v : ℕ} (hv : v ∈ W) (hwv : 1 ≤ w v) :
    ∑ x ∈ decSet W w v, decW w v x + 1 = ∑ x ∈ W, w x := by
  by_cases h1 : w v ≤ 1
  · have hw1 : w v = 1 := by omega
    simp only [decSet, h1, ite_true]
    have hcong : ∑ x ∈ W.erase v, decW w v x = ∑ x ∈ W.erase v, w x :=
      sum_congr rfl fun x hx => by simp [decW, (mem_erase.mp hx).1]
    rw [hcong, ← hw1, add_comm, add_sum_erase _ _ hv]
  · simp only [decSet, h1, ite_false]
    have hsplit1 := (add_sum_erase W (decW w v) hv).symm
    have hsplit2 := (add_sum_erase W w hv).symm
    have hcong : ∑ x ∈ W.erase v, decW w v x = ∑ x ∈ W.erase v, w x :=
      sum_congr rfl fun x hx => by simp [decW, (mem_erase.mp hx).1]
    rw [hsplit1, hsplit2, hcong]
    simp only [decW, ite_true]
    omega

private lemma dec_outWNat {W : Finset ℕ} {w : ℕ → ℕ} {v u : ℕ} (hv : v ∈ W) (hwv : 1 ≤ w v) :
    outWNat D (decSet W w v) (decW w v) u =
      if D u v = true then outWNat D W w u - 1 else outWNat D W w u := by
  unfold outWNat
  by_cases h1 : w v ≤ 1
  · have hw1 : w v = 1 := by omega
    simp only [decSet, h1, ite_true]
    have hset : outN D (W.erase v) u = (outN D W u).erase v := by
      ext y; simp only [mem_outN, mem_erase]; tauto
    rw [hset]
    have hcong : ∑ y ∈ (outN D W u).erase v, decW w v y = ∑ y ∈ (outN D W u).erase v, w y :=
      sum_congr rfl fun y hy => by simp [decW, (mem_erase.mp hy).1]
    rw [hcong]
    by_cases huv : D u v = true
    · simp only [huv, ite_true]
      have hv_out : v ∈ outN D W u := mem_outN.mpr ⟨hv, huv⟩
      have hadd := add_sum_erase (outN D W u) w hv_out
      omega
    · simp [huv]
      have hv_not : v ∉ outN D W u := fun h => huv (mem_outN.mp h).2
      rw [erase_eq_of_notMem hv_not]
  · simp only [decSet, h1, ite_false]
    by_cases huv : D u v = true
    · simp only [huv, ite_true]
      have hv_out : v ∈ outN D W u := mem_outN.mpr ⟨hv, huv⟩
      have hsplit1 := (add_sum_erase (outN D W u) (decW w v) hv_out).symm
      have hsplit2 := (add_sum_erase (outN D W u) w hv_out).symm
      have hcong : ∑ y ∈ (outN D W u).erase v, decW w v y = ∑ y ∈ (outN D W u).erase v, w y :=
        sum_congr rfl fun y hy => by simp [decW, (mem_erase.mp hy).1]
      rw [hsplit1, hsplit2, hcong]
      simp only [decW, ite_true]
      omega
    · simp [huv]
      refine sum_congr rfl fun y hy => ?_
      have hyv : y ≠ v := by rintro rfl; exact huv (mem_outN.mp hy).2
      simp [decW, hyv]

private lemma weightedHarmPot_drop {W : Finset ℕ} {w : ℕ → ℕ} {v : ℕ}
    (hv : v ∈ W) (hloop : ∀ x ∈ W, D x x = false) (hpos : ∀ x ∈ W, 1 ≤ w x)
    (hmin : ∀ x ∈ W, 1 ≤ outWNat D W w x) :
    weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v) =
      (1 : ℚ) / ((outWNat D W w v : ℚ) + 1) -
        ∑ u ∈ W.filter (fun u => D u v = true),
          (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) := by
  have hwv : 1 ≤ w v := hpos v hv
  have hdv : outWNat D (decSet W w v) (decW w v) v = outWNat D W w v := by
    rw [dec_outWNat hv hwv, hloop v hv]; simp
  have hrest : ∀ u ∈ W.erase v,
      (w u : ℚ) / ((outWNat D W w u : ℚ) + 1) -
        (decW w v u : ℚ) / ((outWNat D (decSet W w v) (decW w v) u : ℚ) + 1) =
      if D u v = true then
        -((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
          (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)))
      else 0 := by
    intro u hu
    obtain ⟨huv_ne, huW⟩ := mem_erase.mp hu
    simp only [decW, huv_ne, ite_false, dec_outWNat hv hwv]
    by_cases huv : D u v = true
    · simp only [huv, ite_true]
      have hdu : 1 ≤ outWNat D W w u := hmin u huW
      have hcast : ((outWNat D W w u - 1 : ℕ) : ℚ) + 1 = (outWNat D W w u : ℚ) := by
        rw [Nat.cast_sub hdu]; push_cast; ring
      rw [hcast]; ring
    · simp [huv]
  have hsum_in : ∑ u ∈ W.filter (fun u => D u v = true),
      (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) - (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) =
      ∑ u ∈ W.erase v, if D u v = true then
        (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) - (1 : ℚ) / ((outWNat D W w u : ℚ) + 1))
      else 0 := by
    rw [← sum_filter]
    congr 1
    ext u
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨huW, huv⟩
      refine ⟨⟨?_, huW⟩, huv⟩
      rintro rfl
      rw [hloop u huW] at huv; exact Bool.noConfusion huv
    · rintro ⟨⟨_, huW⟩, huv⟩; exact ⟨huW, huv⟩
  unfold weightedHarmPot
  by_cases h1 : w v ≤ 1
  · have hw1 : w v = 1 := by omega
    have hrest' : ∀ u ∈ W.erase v,
        (w u : ℚ) / ((outWNat D W w u : ℚ) + 1) -
          (decW w v u : ℚ) / ((outWNat D (W.erase v) (decW w v) u : ℚ) + 1) =
        if D u v = true then
          -((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)))
        else 0 := by
      simpa only [decSet, h1, ite_true] using hrest
    simp only [decSet, h1, ite_true]
    rw [← add_sum_erase W _ hv, add_sub_assoc, ← sum_sub_distrib,
      sum_congr rfl hrest', hsum_in, hw1, Nat.cast_one]
    have hneg : ∑ u ∈ W.erase v, (if D u v = true then
          -((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1))) else 0) =
        -(∑ u ∈ W.erase v, if D u v = true then
          (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) else 0) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hneg]; ring
  · simp only [decSet, h1, ite_false]
    rw [← add_sum_erase W _ hv, ← add_sum_erase W (fun x => (decW w v x : ℚ) / _) hv]
    have hdiff_v : (w v : ℚ) / ((outWNat D W w v : ℚ) + 1) -
        (decW w v v : ℚ) / ((outWNat D (decSet W w v) (decW w v) v : ℚ) + 1) =
        (1 : ℚ) / ((outWNat D W w v : ℚ) + 1) := by
      simp only [decW, ite_true, hdv]
      rw [Nat.cast_sub hwv, Nat.cast_one]; ring
    have hcomb : (w v : ℚ) / ((outWNat D W w v : ℚ) + 1) +
        ∑ x ∈ W.erase v, (w x : ℚ) / ((outWNat D W w x : ℚ) + 1) -
        ((decW w v v : ℚ) / ((outWNat D W (decW w v) v : ℚ) + 1) +
          ∑ x ∈ W.erase v, (decW w v x : ℚ) / ((outWNat D W (decW w v) x : ℚ) + 1)) =
        ((w v : ℚ) / ((outWNat D W w v : ℚ) + 1) -
          (decW w v v : ℚ) / ((outWNat D (decSet W w v) (decW w v) v : ℚ) + 1)) +
        ∑ x ∈ W.erase v, ((w x : ℚ) / ((outWNat D W w x : ℚ) + 1) -
          (decW w v x : ℚ) / ((outWNat D (decSet W w v) (decW w v) x : ℚ) + 1)) := by
      simp only [decSet, h1, ite_false]
      rw [sum_sub_distrib]; ring
    rw [hcomb, hdiff_v, sum_congr rfl hrest, hsum_in]
    have hneg : ∑ u ∈ W.erase v, (if D u v = true then
          -((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1))) else 0) =
        -(∑ u ∈ W.erase v, if D u v = true then
          (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) else 0) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hneg]; ring

private lemma sum_weightedHarmPot_drop_eq_zero {W : Finset ℕ} {w : ℕ → ℕ}
    (hloop : ∀ x ∈ W, D x x = false) (hpos : ∀ x ∈ W, 1 ≤ w x)
    (hmin : ∀ x ∈ W, 1 ≤ outWNat D W w x) :
    ∑ v ∈ W, (w v : ℚ) * (weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v)) = 0 := by
  have hterm : ∀ v ∈ W,
      (w v : ℚ) * (weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v)) =
      (w v : ℚ) / ((outWNat D W w v : ℚ) + 1) -
        (w v : ℚ) * ∑ u ∈ W.filter (fun u => D u v = true),
          (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) := by
    intro v hv; rw [weightedHarmPot_drop hv hloop hpos hmin]; ring
  rw [sum_congr rfl hterm, sum_sub_distrib]
  have hswap : ∑ v ∈ W, (w v : ℚ) * ∑ u ∈ W.filter (fun u => D u v = true),
        (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
          (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) =
      ∑ u ∈ W, (w u : ℚ) / ((outWNat D W w u : ℚ) + 1) := by
    have h1 : ∀ v ∈ W, (w v : ℚ) * ∑ u ∈ W.filter (fun u => D u v = true),
          (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) =
        ∑ u ∈ W, if D u v = true then
          (w v : ℚ) * ((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1))) else 0 := by
      intro v _
      rw [mul_sum, sum_filter]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun u hu => ?_
    have h2 : ∑ v ∈ W, (if D u v = true then
          (w v : ℚ) * ((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1))) else 0) =
        (outWNat D W w u : ℚ) * ((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
          (1 : ℚ) / ((outWNat D W w u : ℚ) + 1))) := by
      have hf : ∑ v ∈ W, (if D u v = true then
            (w v : ℚ) * ((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
              (1 : ℚ) / ((outWNat D W w u : ℚ) + 1))) else 0) =
          ∑ v ∈ outN D W u, (w v : ℚ) * ((w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1))) := by
        simp only [outN, sum_filter]
      rw [hf, ← sum_mul]
      unfold outWNat
      push_cast; rfl
    rw [h2]
    have hdu : (1 : ℚ) ≤ (outWNat D W w u : ℚ) := by exact_mod_cast hmin u hu
    have hne1 : (outWNat D W w u : ℚ) ≠ 0 := by linarith
    have hne2 : (outWNat D W w u : ℚ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hswap, sub_self]

private lemma weighted_abcz_dichotomy {W : Finset ℕ} {w : ℕ → ℕ}
    (hloop : ∀ x ∈ W, D x x = false) (hpos : ∀ x ∈ W, 1 ≤ w x)
    (hmin : ∀ x ∈ W, 1 ≤ outWNat D W w x) :
    (∃ v ∈ W, weightedHarmPot D (decSet W w v) (decW w v) ≤ weightedHarmPot D W w ∧
        ∀ u ∈ decSet W w v, 1 ≤ outWNat D (decSet W w v) (decW w v) u) ∨
      (∀ v ∈ W, outWNat D W w v = 1) := by
  classical
  by_cases hreg : ∀ v ∈ W, outWNat D W w v = 1
  · exact Or.inr hreg
  · left
    by_contra hno
    push Not at hno
    have hle0 : ∀ v ∈ W,
        0 ≤ weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v) →
        outWNat D W w v = 1 ∧
          weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v) = 0 := by
      intro v hv hnn
      have hle : weightedHarmPot D (decSet W w v) (decW w v) ≤ weightedHarmPot D W w := by linarith
      obtain ⟨u0, hu0_dec, hu0_zero⟩ := hno v hv hle
      have hu0W : u0 ∈ W := by
        unfold decSet at hu0_dec
        split_ifs at hu0_dec
        · exact mem_of_mem_erase hu0_dec
        · exact hu0_dec
      have hdu0_min : 1 ≤ outWNat D W w u0 := hmin u0 hu0W
      have hdec_u0 := dec_outWNat (D := D) (W := W) (w := w) (u := u0) hv (hpos v hv)
      have hu0v : D u0 v = true := by
        by_contra hnoarc
        simp only [hnoarc, ite_false] at hdec_u0
        omega
      simp only [hu0v, ite_true] at hdec_u0
      have hdu0_eq : outWNat D W w u0 = 1 := by omega
      have hu0_in : u0 ∈ W.filter (fun u => D u v = true) := mem_filter.mpr ⟨hu0W, hu0v⟩
      have hterm_nn : ∀ u ∈ W.filter (fun u => D u v = true),
          (0 : ℚ) ≤ (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) := by
        intro u hu
        have hdu : (1 : ℚ) ≤ (outWNat D W w u : ℚ) := by
          exact_mod_cast hmin u (mem_filter.mp hu).1
        have hsub : (0 : ℚ) ≤ (1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1) := by
          have h1 : (1 : ℚ) / ((outWNat D W w u : ℚ) + 1) ≤ (1 : ℚ) / (outWNat D W w u : ℚ) :=
            one_div_le_one_div_of_le (by linarith) (by linarith)
          linarith
        exact mul_nonneg (Nat.cast_nonneg _) hsub
      have hsum_ge : (1 : ℚ) / 2 ≤ ∑ u ∈ W.filter (fun u => D u v = true),
          (w u : ℚ) * ((1 : ℚ) / (outWNat D W w u : ℚ) -
            (1 : ℚ) / ((outWNat D W w u : ℚ) + 1)) := by
        have hs := single_le_sum hterm_nn hu0_in
        have hw_u0 : (1 : ℚ) ≤ (w u0 : ℚ) := by exact_mod_cast hpos u0 hu0W
        have hval : (w u0 : ℚ) * ((1 : ℚ) / (outWNat D W w u0 : ℚ) -
            (1 : ℚ) / ((outWNat D W w u0 : ℚ) + 1)) = (w u0 : ℚ) * ((1 : ℚ) / 2) := by
          rw [hdu0_eq]; norm_num
        linarith
      have hdrop := weightedHarmPot_drop hv hloop hpos hmin
      have hdv1 : (1 : ℚ) ≤ (outWNat D W w v : ℚ) := by exact_mod_cast hmin v hv
      have hdv_le : (1 : ℚ) / ((outWNat D W w v : ℚ) + 1) ≤ (1 : ℚ) / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hdv_eq_q : (1 : ℚ) / ((outWNat D W w v : ℚ) + 1) = (1 : ℚ) / 2 := by linarith
      have hdv_eq : outWNat D W w v = 1 := by
        have hne : (outWNat D W w v : ℚ) + 1 ≠ 0 := by linarith
        have h2 : (outWNat D W w v : ℚ) + 1 = 2 := by
          have := (div_eq_div_iff hne (by norm_num : (2 : ℚ) ≠ 0)).mp hdv_eq_q
          linarith
        have h3 : (outWNat D W w v : ℚ) = 1 := by linarith
        exact_mod_cast h3
      exact ⟨hdv_eq, by linarith⟩
    have hall_le : ∀ v ∈ W,
        (w v : ℚ) * (weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v)) ≤ 0 := by
      intro v hv
      have hwv_nn : (0 : ℚ) ≤ (w v : ℚ) := Nat.cast_nonneg _
      by_cases h : 0 ≤ weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v)
      · rw [(hle0 v hv h).2, mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos hwv_nn (by linarith)
    push Not at hreg
    obtain ⟨v0, hv0, hne1⟩ := hreg
    have hlt0 : weightedHarmPot D W w - weightedHarmPot D (decSet W w v0) (decW w v0) < 0 := by
      by_contra hge
      push Not at hge
      exact hne1 (hle0 v0 hv0 hge).1
    have hwv0_pos : (0 : ℚ) < (w v0 : ℚ) := by exact_mod_cast hpos v0 hv0
    have hlt0_w : (w v0 : ℚ) * (weightedHarmPot D W w -
        weightedHarmPot D (decSet W w v0) (decW w v0)) < 0 :=
      mul_neg_of_pos_of_neg hwv0_pos hlt0
    have hsum_neg : ∑ v ∈ W, (w v : ℚ) *
        (weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v)) < 0 := by
      rw [← add_sum_erase _ _ hv0]
      have hrest : ∑ v ∈ W.erase v0, (w v : ℚ) *
          (weightedHarmPot D W w - weightedHarmPot D (decSet W w v) (decW w v)) ≤ 0 :=
        sum_nonpos fun v hv => hall_le v (mem_of_mem_erase hv)
      linarith
    have hsum0 := sum_weightedHarmPot_drop_eq_zero hloop hpos hmin
    linarith

/-- **Direct zero-blowup weighted ABCZ harmonic bound (all `1 ≤ q`, positive integer `w`):**
for any nonempty `q`-free sinkless digraph `(D, W)` and positive integer weights `w : ℕ → ℕ`,
`(q + 1) / 2 ≤ ∑ x ∈ W, w(x) / (outW_nat(W, w, x) + 1)`. -/
theorem weighted_abcz_harmonic_bound {q : ℕ} (hq : 1 ≤ q) {W : Finset ℕ}
    (free : QFree D W q) (hne : W.Nonempty)
    {w : ℕ → ℕ} (hpos : ∀ x ∈ W, 1 ≤ w x) (hsinkless : ∀ x ∈ W, (outN D W x).Nonempty) :
    ((q + 1 : ℕ) : ℚ) / 2 ≤ weightedHarmPot D W w := by
  have main : ∀ M (S : Finset ℕ) (v : ℕ → ℕ),
      (∑ x ∈ S, v x) = M → QFree D S q → S.Nonempty →
      (∀ x ∈ S, 1 ≤ v x) → (∀ x ∈ S, 1 ≤ outWNat D S v x) →
      ((q + 1 : ℕ) : ℚ) / 2 ≤ weightedHarmPot D S v := by
    intro M
    induction M with
    | zero =>
      intro S v hM _ hneS hposS _
      obtain ⟨x, hx⟩ := hneS
      have hge : 1 ≤ ∑ y ∈ S, v y :=
        (hposS x hx).trans (single_le_sum (fun _ _ => Nat.zero_le _) hx)
      omega
    | succ M ih =>
      intro S v hM hfreeS hneS hposS hminS
      have hloopS : ∀ x ∈ S, D x x = false := fun x hx =>
        Bool.eq_false_iff.mpr (loopfree hfreeS hq hx)
      rcases weighted_abcz_dichotomy hloopS hposS hminS with ⟨a, ha, hdrop, hmin'⟩ | hreg
      · have hM' : ∑ x ∈ decSet S v a, decW v a x = M := by
          have := dec_total_mass ha (hposS a ha)
          omega
        have hsub' : decSet S v a ⊆ S := by
          unfold decSet; split_ifs
          · exact erase_subset _ _
          · exact Subset.rfl
        have hne' : (decSet S v a).Nonempty := by
          by_contra he
          rw [not_nonempty_iff_eq_empty] at he
          have h1 : 1 ≤ outWNat D S v a := hminS a ha
          obtain ⟨y, hy⟩ : (outN D S a).Nonempty := by
            by_contra hno
            rw [not_nonempty_iff_eq_empty] at hno
            simp [outWNat, hno] at h1
          have hyS : y ∈ S := (mem_outN.mp hy).1
          have hya : y ≠ a := by
            rintro rfl
            exact loopfree hfreeS hq ha (mem_outN.mp hy).2
          have hy_dec : y ∈ decSet S v a := by
            unfold decSet; split_ifs
            · exact mem_erase.mpr ⟨hya, hyS⟩
            · exact hyS
          rw [he] at hy_dec
          exact notMem_empty y hy_dec
        have hpos' : ∀ x ∈ decSet S v a, 1 ≤ decW v a x := by
          intro x hx
          unfold decSet at hx
          split_ifs at hx with h1
          · obtain ⟨hxa, hxS⟩ := mem_erase.mp hx
            simp only [decW, hxa, ite_false]; exact hposS x hxS
          · by_cases hxa : x = a
            · simp only [decW, hxa, ite_true]; omega
            · simp only [decW, hxa, ite_false]; exact hposS x hx
        have hih := ih (decSet S v a) (decW v a) hM' (hfreeS.mono_set hsub') hne' hpos' hmin'
        linarith
      · have hsinklessS : ∀ x ∈ S, (outN D S x).Nonempty := by
          intro x hx
          by_contra he
          rw [not_nonempty_iff_eq_empty] at he
          have h1 := hminS x hx
          simp [outWNat, he] at h1
        have hord : q + 1 ≤ S.card := card_gt_q_of_sinkless hfreeS hneS hsinklessS
        have hmass_ge : q + 1 ≤ ∑ x ∈ S, v x := by
          calc q + 1 ≤ S.card := hord
            _ = ∑ _x ∈ S, 1 := by simp
            _ ≤ ∑ x ∈ S, v x := sum_le_sum hposS
        have hpot : weightedHarmPot D S v = ((∑ x ∈ S, v x : ℕ) : ℚ) / 2 := by
          unfold weightedHarmPot
          have h1 : ∀ x ∈ S, (v x : ℚ) / ((outWNat D S v x : ℚ) + 1) = (v x : ℚ) / 2 := by
            intro x hx; rw [hreg x hx]; norm_num
          rw [sum_congr rfl h1, ← sum_div]
          push_cast; rfl
        rw [hpot]
        have hq_le : ((q + 1 : ℕ) : ℚ) ≤ ((∑ x ∈ S, v x : ℕ) : ℚ) := by exact_mod_cast hmass_ge
        linarith
  exact main (∑ x ∈ W, w x) W w rfl free hne hpos (fun x hx => outWNat_pos hpos (hsinkless x hx))

/-- **Optimal integer-weight terminal-cluster step (`(q + 1) * (mass(fwdSet) + 1) ≤ 2 * mass(T)`):**
beats the `1/2` digon-free bound by `(q + 1)/2` for every `q ≥ 3` and retains the sharp `+ 1`
discrete term (directly applicable to `X.weights` on `Model q budget`). -/
theorem terminalCluster_abcz_nat_step {q u : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {T : Finset ℕ} (hT : IsOutClosed D (outN D V u) T)
    (hsinkless : ∀ x ∈ T, (outN D T x).Nonempty)
    {w : ℕ → ℕ} (hpos : ∀ x ∈ T, 1 ≤ w x) :
    ∃ s ∈ T, ((q + 1 : ℕ) : ℚ) *
        (mass (fwdSet D V u s) (fun x => (w x : ℚ)) + 1) ≤
      2 * mass T (fun x => (w x : ℚ)) := by
  obtain ⟨s, hsT, hmin⟩ := exists_min_image T (fun x => outWNat D T w x) hT.2.1
  have habcz := weighted_abcz_harmonic_bound hq (free.mono_set (hT.1.trans outN_subset))
    hT.2.1 hpos hsinkless
  have hden_pos : (0 : ℚ) < (outWNat D T w s : ℚ) + 1 := by positivity
  have hsum_le : weightedHarmPot D T w ≤
      mass T (fun x => (w x : ℚ)) / ((outWNat D T w s : ℚ) + 1) := by
    unfold weightedHarmPot mass
    rw [sum_div]
    refine sum_le_sum fun x hx => ?_
    have hle : (outWNat D T w s : ℚ) + 1 ≤ (outWNat D T w x : ℚ) + 1 := by
      have := hmin x hx
      exact_mod_cast Nat.add_le_add_right this 1
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hle
  have hle_div : ((q + 1 : ℕ) : ℚ) / 2 ≤
      mass T (fun x => (w x : ℚ)) / ((outWNat D T w s : ℚ) + 1) :=
    habcz.trans hsum_le
  have hmul : ((q + 1 : ℕ) : ℚ) * ((outWNat D T w s : ℚ) + 1) ≤
      2 * mass T (fun x => (w x : ℚ)) := by
    have h1 := mul_le_mul_of_nonneg_right hle_div hden_pos.le
    rw [div_mul_cancel₀ _ hden_pos.ne'] at h1
    linarith
  refine ⟨s, hsT, ?_⟩
  rw [fwdSet_eq_outN_of_outClosed hT hsT]
  have hcast : (outWNat D T w s : ℚ) = mass (outN D T s) (fun x => (w x : ℚ)) := by
    unfold outWNat mass; push_cast; rfl
  rwa [← hcast]

/-- **Optimal positive-rational terminal-cluster step (`(q + 1) * mass(fwdSet) < 2 * mass(T)`):**
clears denominators on `T` and applies `terminalCluster_abcz_nat_step`. -/
theorem terminalCluster_abcz_rat_step {q u : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {T : Finset ℕ} (hT : IsOutClosed D (outN D V u) T)
    (hsinkless : ∀ x ∈ T, (outN D T x).Nonempty)
    {w : ℕ → ℚ} (hwpos : ∀ x ∈ T, 0 < w x) :
    ∃ s ∈ T, ((q + 1 : ℕ) : ℚ) * mass (fwdSet D V u s) w < 2 * mass T w := by
  let Dden : ℕ := ∏ x ∈ T, (w x).den
  have hDpos : 0 < Dden := Finset.prod_pos fun x _ => (w x).pos
  have hDpos_q : (0 : ℚ) < (Dden : ℚ) := by exact_mod_cast hDpos
  let wNat : ℕ → ℕ := fun x =>
    if hx : x ∈ T then (w x).num.toNat * (Dden / (w x).den) else 1
  have hdiv : ∀ x ∈ T, (w x).den ∣ Dden := fun x hx => dvd_prod_of_mem _ hx
  have hcast : ∀ x ∈ T, (wNat x : ℚ) = (Dden : ℚ) * w x := by
    intro x hx
    simp only [wNat, hx, dite_true, Nat.cast_mul]
    have hnum_pos : 0 < (w x).num := Rat.num_pos.mpr (hwpos x hx)
    have htoNat : (((w x).num.toNat : ℕ) : ℚ) = ((w x).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
    have hmul_div : ((Dden / (w x).den : ℕ) : ℚ) * ((w x).den : ℚ) = (Dden : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdiv x hx)
    have hden_ne : ((w x).den : ℚ) ≠ 0 := by exact_mod_cast (w x).pos.ne'
    rw [htoNat]
    conv_rhs => rw [← Rat.num_div_den (w x)]
    field_simp [hden_ne]
    rw [← hmul_div]
  have hpos_nat : ∀ x ∈ T, 1 ≤ wNat x := by
    intro x hx
    have hq_pos : (0 : ℚ) < (wNat x : ℚ) := by
      rw [hcast x hx]; exact mul_pos hDpos_q (hwpos x hx)
    have hnat_pos : 0 < wNat x := by exact_mod_cast hq_pos
    omega
  obtain ⟨s, hsT, hstep⟩ := terminalCluster_abcz_nat_step hq free hT hsinkless hpos_nat
  have hmass_T : mass T (fun x => (wNat x : ℚ)) = (Dden : ℚ) * mass T w := by
    unfold mass; rw [mul_sum]; exact sum_congr rfl fun x hx => hcast x hx
  have hmass_fwd : mass (fwdSet D V u s) (fun x => (wNat x : ℚ)) =
      (Dden : ℚ) * mass (fwdSet D V u s) w := by
    unfold mass; rw [mul_sum]
    refine sum_congr rfl fun x hx => hcast x ?_
    rw [fwdSet_eq_outN_of_outClosed hT hsT] at hx
    exact (mem_outN.mp hx).1
  rw [hmass_T, hmass_fwd] at hstep
  have hq1_pos : (0 : ℚ) < ((q + 1 : ℕ) : ℚ) := by positivity
  have hstrict : (Dden : ℚ) * (((q + 1 : ℕ) : ℚ) * mass (fwdSet D V u s) w) <
      (Dden : ℚ) * (2 * mass T w) := by linarith
  exact ⟨s, hsT, lt_of_mul_lt_mul_left hstrict hDpos_q.le⟩

/-! ### Section 4: Upgraded Terminal-Cluster Walk Bridge on `ShortestCycleWeights.Model` -/

/-- At every vertex `u ∈ V` with nonempty `N⁺(u)` and positive integer weights `w`, there is an
optimal terminal-cluster step `s ∈ T ⊆ N⁺(u)` that is either a sink (`fwdSet = ∅`) or enters a
strongly connected cluster of order `≥ q + 1` satisfying the sharp `2/(q+1)` ABCZ bound. -/
theorem exists_optimal_terminal_nat_step {q u : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    (hne : (outN D V u).Nonempty) {w : ℕ → ℕ} (hpos : ∀ x ∈ V, 1 ≤ w x) :
    ∃ T, IsTerminalCluster D (outN D V u) T ∧ ∃ s ∈ T,
      (T = {s} ∧ fwdSet D V u s = ∅) ∨
      (q + 1 ≤ T.card ∧ (∀ x ∈ T, ∀ y ∈ T, ∃ k, Walk D T x y k) ∧
        ((q + 1 : ℕ) : ℚ) * (mass (fwdSet D V u s) (fun x => (w x : ℚ)) + 1) ≤
          2 * mass T (fun x => (w x : ℚ))) := by
  obtain ⟨T, hT⟩ := exists_terminalCluster D hne
  rcases terminalCluster_dichotomy free hT with ⟨s, hTeq, hfwd⟩ | ⟨hord, hsinkless, hsc⟩
  · refine ⟨T, hT, s, hTeq ▸ mem_singleton_self s, Or.inl ⟨hTeq, hfwd⟩⟩
  · have hposT : ∀ x ∈ T, 1 ≤ w x := fun x hx => hpos x (outN_subset (hT.1.1 hx))
    obtain ⟨s, hsT, hstep⟩ := terminalCluster_abcz_nat_step hq free hT.1 hsinkless hposT
    exact ⟨T, hT, s, hsT, Or.inr ⟨hord, hsc, hstep⟩⟩

/-- **Upgraded Terminal-Cluster Walk Bridge on `ShortestCycleWeights.Model`:**
in every normalized minimal countermodel `X : Model q budget` (`1 ≤ q`), starting from a
maximum-weight vertex `u₀`, there exists a `q`-vertex walk `u₀ → u₁ → … → u_{q-1}` and
terminal clusters `T_j ⊆ N⁺(u_j)` (`j < q - 1`) such that:
1. Every step `j < q - 1` is either a **sink step** (`T_j = {u_{j+1}}`, `fwdSet_j = ∅`) or enters
   a **strongly connected cyclic terminal cluster** `T_j` of order `≥ q + 1` obeying the sharp
   weighted ABCZ bound `(q + 1) * (mass(fwdSet_j) + 1) ≤ 2 * mass(T_j)`;
2. The full `OutForkDefect` bridge inequality holds along the walk;
3. Consequently, either some step hits a cyclic terminal cluster of size `≥ q + 1`, or *every*
   step has `fwdSet_j = ∅` and the entire walk excess is paid purely by `q² * ∑ mass(forkAsym_j)`. -/
theorem model_terminal_cluster_walk_bridge {q budget : ℕ} (hq : 1 ≤ q) (X : Model q budget) :
    let w : ℕ → ℚ := fun x => (X.weights x : ℚ)
    ∃ (u : ℕ → ℕ) (T : ℕ → Finset ℕ),
      IsOutWalk X.D X.V q u ∧
      (∀ x ∈ X.V, X.weights x ≤ X.weights (u 0)) ∧
      (∀ j < q - 1, IsTerminalCluster X.D (outN X.D X.V (u j)) (T j) ∧ u (j + 1) ∈ T j ∧
        ((T j = {u (j + 1)} ∧ fwdSet X.D X.V (u j) (u (j + 1)) = ∅) ∨
          (q + 1 ≤ (T j).card ∧ (∀ x ∈ T j, ∀ y ∈ T j, ∃ k, Walk X.D (T j) x y k) ∧
            ((q + 1 : ℕ) : ℚ) * (mass (fwdSet X.D X.V (u j) (u (j + 1))) w + 1) ≤
              2 * mass (T j) w))) ∧
      (∑ i ∈ range q, (row q X.D X.V w (u i) - mass X.V w) +
        (q : ℚ) * ∑ j ∈ (range (q - 1)).filter
          (fun j => (forkSet X.D X.V (u j) (u (j + 1))).Nonempty),
            (row q X.D X.V w (u (j + 1)) - mass X.V w) ≤
        (q : ℚ) * ∑ j ∈ range (q - 1), mass (fwdSet X.D X.V (u j) (u (j + 1))) w +
        (q : ℚ) * (q : ℚ) * ∑ j ∈ range (q - 1), mass (forkAsym X.D X.V (u j) (u (j + 1))) w) ∧
      ((∃ j < q - 1, q + 1 ≤ (T j).card ∧
          ((q + 1 : ℕ) : ℚ) * (mass (fwdSet X.D X.V (u j) (u (j + 1))) w + 1) ≤
            2 * mass (T j) w) ∨
        (∑ i ∈ range q, (row q X.D X.V w (u i) - mass X.V w) ≤
          (q : ℚ) * (q : ℚ) * ∑ j ∈ range (q - 1), mass (forkAsym X.D X.V (u j) (u (j + 1))) w)) := by
  classical
  dsimp only
  let w : ℕ → ℚ := fun x => (X.weights x : ℚ)
  have hne_out : ∀ x ∈ X.V, (outN X.D X.V x).Nonempty := by
    intro x hx
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have hlt := X.strict x hx
    simp only [row, outW_eq_mass, he, mass, sum_empty, mul_zero, add_zero] at hlt
    have hle : (X.weights x : ℚ) ≤ ∑ v ∈ X.V, (X.weights v : ℚ) :=
      single_le_sum (fun y _ => Nat.cast_nonneg _) hx
    linarith
  have hstep_ex : ∀ x ∈ X.V,
      ∃ T, IsTerminalCluster X.D (outN X.D X.V x) T ∧ ∃ s ∈ T,
        (T = {s} ∧ fwdSet X.D X.V x s = ∅) ∨
        (q + 1 ≤ T.card ∧ (∀ a ∈ T, ∀ b ∈ T, ∃ k, Walk X.D T a b k) ∧
          ((q + 1 : ℕ) : ℚ) * (mass (fwdSet X.D X.V x s) w + 1) ≤ 2 * mass T w) :=
    fun x hx => exists_optimal_terminal_nat_step hq X.free (hne_out x hx)
      (fun y hy => X.positive y hy)
  choose! cl hcl_term sk hsk_mem hsk_dich using hstep_ex
  obtain ⟨u0, hu0V, hmax⟩ := exists_max_image X.V X.weights X.live
  let u : ℕ → ℕ := fun i => sk^[i] u0
  let T : ℕ → Finset ℕ := fun j => cl (u j)
  have usucc : ∀ i, u (i + 1) = sk (u i) := fun i => Function.iterate_succ_apply' sk i u0
  have huV : ∀ i, u i ∈ X.V := by
    intro i
    induction i with
    | zero => exact hu0V
    | succ i ih =>
      rw [usucc]
      exact outN_subset ((hcl_term _ ih).1.1 (hsk_mem _ ih))
  have hwalk : IsOutWalk X.D X.V q u :=
    ⟨fun i _ => huV i, fun i _ => by
      rw [usucc]
      exact (hcl_term _ (huV i)).1.1 (hsk_mem _ (huV i))⟩
  have hsteps : ∀ j < q - 1, IsTerminalCluster X.D (outN X.D X.V (u j)) (T j) ∧ u (j + 1) ∈ T j ∧
      ((T j = {u (j + 1)} ∧ fwdSet X.D X.V (u j) (u (j + 1)) = ∅) ∨
        (q + 1 ≤ (T j).card ∧ (∀ x ∈ T j, ∀ y ∈ T j, ∃ k, Walk X.D (T j) x y k) ∧
          ((q + 1 : ℕ) : ℚ) * (mass (fwdSet X.D X.V (u j) (u (j + 1))) w + 1) ≤
            2 * mass (T j) w)) := by
    intro j _
    rw [usucc]
    exact ⟨hcl_term _ (huV j), hsk_mem _ (huV j), hsk_dich _ (huV j)⟩
  have hbr := model_outFork_asymmetry_bridge hq X hwalk hmax
  dsimp only at hbr
  refine ⟨u, T, hwalk, hmax, hsteps, hbr, ?_⟩
  by_cases hcyc : ∃ j < q - 1, q + 1 ≤ (T j).card ∧
      ((q + 1 : ℕ) : ℚ) * (mass (fwdSet X.D X.V (u j) (u (j + 1))) w + 1) ≤ 2 * mass (T j) w
  · exact Or.inl hcyc
  · right
    have hall_sink : ∀ j < q - 1, fwdSet X.D X.V (u j) (u (j + 1)) = ∅ := by
      intro j hj
      rcases (hsteps j hj).2.2 with ⟨_, hfwd⟩ | ⟨hord, _, habcz⟩
      · exact hfwd
      · exact absurd ⟨j, hj, hord, habcz⟩ hcyc
    have hfwd0 : ∑ j ∈ range (q - 1), mass (fwdSet X.D X.V (u j) (u (j + 1))) w = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [hall_sink j (mem_range.mp hj), mass, sum_empty]
    have hnn2 : 0 ≤ (q : ℚ) * ∑ j ∈ (range (q - 1)).filter
        (fun j => (forkSet X.D X.V (u j) (u (j + 1))).Nonempty),
          (row q X.D X.V w (u (j + 1)) - mass X.V w) :=
      mul_nonneg (Nat.cast_nonneg q)
        (sum_nonneg fun j _ => sub_nonneg.mpr (X.strict _ (huV _)).le)
    rw [hfwd0, mul_zero, zero_add] at hbr
    linarith

end LeanCH.BR.TerminalClusterDefect

/-- info: 'LeanCH.BR.TerminalClusterDefect.outN_four_way_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.outN_four_way_mass

/-- info: 'LeanCH.BR.TerminalClusterDefect.transitive_arc_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.transitive_arc_ceiling

/-- info: 'LeanCH.BR.TerminalClusterDefect.reverse_nbhd_excess_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.reverse_nbhd_excess_bound

/-- info: 'LeanCH.BR.TerminalClusterDefect.excess_degree_non_dominating_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.excess_degree_non_dominating_source

/-- info: 'LeanCH.BR.TerminalClusterDefect.source_fork_asymmetry_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.source_fork_asymmetry_bound

/-- info: 'LeanCH.BR.TerminalClusterDefect.model_terminal_bwd_or_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.model_terminal_bwd_or_fork

/-- info: 'LeanCH.BR.TerminalClusterDefect.terminalCluster_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.terminalCluster_dichotomy

/-- info: 'LeanCH.BR.TerminalClusterDefect.weighted_digon_free_fwd_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.weighted_digon_free_fwd_step

/-- info: 'LeanCH.BR.TerminalClusterDefect.weighted_abcz_harmonic_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.weighted_abcz_harmonic_bound

/-- info: 'LeanCH.BR.TerminalClusterDefect.terminalCluster_abcz_nat_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.terminalCluster_abcz_nat_step

/-- info: 'LeanCH.BR.TerminalClusterDefect.terminalCluster_abcz_rat_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.terminalCluster_abcz_rat_step

/-- info: 'LeanCH.BR.TerminalClusterDefect.model_terminal_cluster_walk_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.TerminalClusterDefect.model_terminal_cluster_walk_bridge
