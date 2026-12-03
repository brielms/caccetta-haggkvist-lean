import checkpoints.graph_classes_20261130.RecursiveClusterTower

/-!
# Phase 5: Subset-Refined Fork Contractions, Exact Quadratic `N⁺(u)` Identity, and Zero-Slack Cluster Non-Modularity

Refines `OutForkDefect.lean`, `TerminalClusterDefect.lean`, and `RecursiveClusterTower.lean`
with three generic, finite-`n`, all-`(q, r)` results (zero `sorry`, zero `native_decide`,
standard axioms only):

1. **Subset-refined & first-moment pairwise fork contractions (`subset_fork_asymmetry_charge`,
   `forkSet_weighted_first_moment_asymmetry`, `forkSet_first_moment_asymmetry`,
   `outN_mass_sq_identity`):**
   - Replaces the all-at-once `M = {s} ∪ forkSet` contraction with contraction over *any*
     nonempty sub-module `F' ⊆ forkSet D V u s`, isolating rogue non-twin vertices instead of
     charging every outlier miss by `q`.
   - Averages pairwise contractions `{s, y}` over `F ⊆ forkSet D V u s` under arbitrary
     nonnegative weights `μ : ℕ → ℚ`, yielding the exact first-moment miss bound
     `(row_q(s) - W) * mass F μ + ∑ y ∈ F, μ y * w y ≤ q * ∑ z ∈ N⁺(s), w z * mass {y ∈ F | ¬ D y z} μ`.
   - Proves the exact quadratic neighborhood identity on `N⁺(u)` (`2 ≤ q`):
     `(mass (outN D V u) w)^2 = ∑ s, (w s)^2 + 2 * ∑ s, w s * mass (fwdSet u s) w + ∑ s, w s * mass (forkSet u s) w`.
2. **Zero-slack cyclic cluster exterior non-modularity (`proper_cluster_exterior_asymmetry`,
   `cyclic_terminalCluster_exterior_asymmetry`, `terminalTower_every_cyclic_level_nonmodular`,
   `model_terminalTower_nonmodular`):**
   - Contracts an entire proper cluster `T ⊂ V` (`2 ≤ |T|`) via `CommonExitMargin.some_row_pays`
     under `SmallerSmallRow q V.card`, canceling *all* internal cluster arcs cleanly with zero
     slack on `Rec(C_{q+1})` and proving that some `x* ∈ T` pays its entire strict margin
     `row_q(x*) - W` strictly through exterior non-modular exits `clusterExtAsym D V T x*`.
   - For every cyclic terminal cluster `T_k` (`1 ≤ k < tow.depth`) of a `TerminalTower`,
     out-closure forces `clusterExtAsym D V T_k x*_k ⊆ V \ commonOutPrefix D V tow.vert k`
     (strictly outside `N⁺(x₀)` at `k = 1`) and `(clusterExtAsym D V T_k x*_k).Nonempty`.
3. **Self-dual `revDigraph D` cluster non-modularity & 2-parent reverse separation
   (`dual_proper_cluster_in_asymmetry`, `dual_initialCluster_in_asymmetry`,
   `two_parent_reverse_symmDiff_floor`):**
   - Instantiates the exact same zero-slack cluster non-modularity on `(revDigraph D, V, π)`
     for any column-supercritical weighting `π` (such as `nativeReverse` in `Capstone.lean`).
   - For any 2-parent vertex `inN D V b = {p, y}` with non-adjacent parents `{p, y}` under an
     equalized column weighting `col q D V π x = c > 1 = mass V π`, proves the quantitative
     in-neighborhood symmetric-difference floor
     `2 * (c - 1) + (c - π b) / q ≤ q * mass (inN p \ inN y ∪ inN y \ inN p) π`.
-/

namespace LeanCH.BR.ClusterNonModularity

open Finset BRq2 BRq3 BR45 BRsub WeightedSD OutFork CommonExitMargin
open OutForkDefect TerminalClusterDefect RecursiveClusterTower Closure.ShortestCycleWeights

variable {D : CH.Digraph} {V : Finset ℕ}

/-! ### Section 1: Subset-Refined Fork Contractions, First-Moment Bounds & Quadratic `N⁺(u)` Identity -/

/-- Out-neighbors of `s` in `V` missed by at least one vertex of a sub-module `F'`. -/
def subForkAsym (D : CH.Digraph) (V : Finset ℕ) (s : ℕ) (F' : Finset ℕ) : Finset ℕ :=
  (outN D V s).filter (fun z => ∃ y ∈ F', D y z = false)

lemma subForkAsym_mono {s : ℕ} {F₁ F₂ : Finset ℕ} (h : F₁ ⊆ F₂) :
    subForkAsym D V s F₁ ⊆ subForkAsym D V s F₂ := by
  intro z hz
  obtain ⟨hzo, y, hy1, hyz⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hzo, y, h hy1, hyz⟩

lemma subForkAsym_subset_forkAsym {u s : ℕ} {F' : Finset ℕ} (hF : F' ⊆ forkSet D V u s) :
    subForkAsym D V s F' ⊆ forkAsym D V u s :=
  subForkAsym_mono hF

lemma subForkAsym_singleton {s y : ℕ} :
    subForkAsym D V s {y} = outN D V s \ outN D V y := by
  ext z
  simp only [subForkAsym, mem_filter, mem_singleton, exists_eq_left, mem_sdiff, mem_outN]
  constructor
  · rintro ⟨⟨hzV, hsz⟩, hyz⟩
    exact ⟨⟨hzV, hsz⟩, fun ⟨_, hyz'⟩ => Bool.noConfusion (hyz'.symm.trans hyz)⟩
  · rintro ⟨⟨hzV, hsz⟩, hnot⟩
    refine ⟨⟨hzV, hsz⟩, Bool.eq_false_iff.mpr (fun hyz => hnot ⟨hzV, hyz⟩)⟩

/-- **Subset-refined fork asymmetry contraction (`M = insert s F'`):**
for *any* nonempty sub-module `F' ⊆ forkSet D V u s`, contracting `{s} ∪ F'` under
`HasCommonExitCeiling` isolates `F'` from rogue outliers outside `F'`, charging only
`subForkAsym D V s F'` instead of the full `forkAsym D V u s`. -/
theorem subset_fork_asymmetry_charge {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hs : s ∈ outN D V u) {F' : Finset ℕ}
    (hF : F' ⊆ forkSet D V u s) (hne : F'.Nonempty) :
    (row q D V w s - mass V w) + mass F' w ≤
      (q : ℚ) * mass (subForkAsym D V s F') w := by
  classical
  let M : Finset ℕ := insert s F'
  let P : Finset ℕ := (outN D V s).filter (fun z => ∀ y ∈ F', D y z = true)
  have hsV : s ∈ V := outN_subset hs
  have hFV : F' ⊆ V := hF.trans ((filter_subset _ _).trans outN_subset)
  have hMV : M ⊆ V := insert_subset hsV hFV
  have hs_notF : s ∉ F' := fun hsF => (mem_filter.mp (hF hsF)).2.1 rfl
  have hM2 : 2 ≤ M.card := by
    change 2 ≤ (insert s F').card
    rw [card_insert_of_notMem hs_notF]
    have hpos : 0 < F'.card := card_pos.mpr hne
    omega
  have hPout : P ⊆ V \ M := by
    intro z hz
    obtain ⟨hzo, _⟩ := mem_filter.mp hz
    obtain ⟨hzV, hsz⟩ := mem_outN.mp hzo
    refine mem_sdiff.mpr ⟨hzV, ?_⟩
    intro hzM
    rcases mem_insert.mp hzM with rfl | hzF
    · exact loopfree free hq hsV hsz
    · exact Bool.noConfusion (hsz.symm.trans (mem_filter.mp (hF hzF)).2.2.1)
  have hcommon : ∀ m ∈ M, ∀ z ∈ P, D m z = true := by
    intro m hm z hz
    obtain ⟨hzo, hall⟩ := mem_filter.mp hz
    rcases mem_insert.mp hm with rfl | hmF
    · exact (mem_outN.mp hzo).2
    · exact hall m hmF
  have hcap := hceil M hMV hM2 P hPout hcommon
  have hmassM : mass M w = w s + mass F' w := by
    unfold mass; exact sum_insert hs_notF
  have hsplit : mass (outN D V s) w = mass P w + mass (subForkAsym D V s F') w := by
    have hunion : outN D V s = P ∪ subForkAsym D V s F' := by
      ext z
      simp only [P, subForkAsym, mem_union, mem_filter]
      constructor
      · intro hzo
        by_cases hall : ∀ y ∈ F', D y z = true
        · exact Or.inl ⟨hzo, hall⟩
        · push Not at hall
          obtain ⟨y, hyF, hyz⟩ := hall
          exact Or.inr ⟨hzo, y, hyF, Bool.eq_false_iff.mpr hyz⟩
      · rintro (⟨hzo, _⟩ | ⟨hzo, _⟩) <;> exact hzo
    have hdisj : Disjoint P (subForkAsym D V s F') := by
      rw [disjoint_left]
      intro z hzP hzA
      obtain ⟨_, hall⟩ := mem_filter.mp hzP
      obtain ⟨_, y, hyF, hyz⟩ := mem_filter.mp hzA
      exact Bool.noConfusion ((hall y hyF).symm.trans hyz)
    unfold mass
    rw [hunion, sum_union hdisj]
  have hrow : row q D V w s = w s + (q : ℚ) * mass (outN D V s) w := by
    rw [row, outW_eq_mass]
  rw [hmassM] at hcap
  rw [hrow, hsplit]
  linarith

/-- Pairwise specialization (`F' = {y}`) of `subset_fork_asymmetry_charge`. -/
lemma single_fork_pair_charge {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s y : ℕ} (hs : s ∈ outN D V u) (hy : y ∈ forkSet D V u s) :
    (row q D V w s - mass V w) + w y ≤ (q : ℚ) * mass (outN D V s \ outN D V y) w := by
  have h := subset_fork_asymmetry_charge hq free hceil hs
    (singleton_subset_iff.mpr hy) (singleton_nonempty y)
  simpa only [subForkAsym_singleton, mass, sum_singleton] using h

/-- **Weighted first-moment pairwise fork asymmetry bound:**
averaging `{s, y}` contractions over any `F ⊆ forkSet D V u s` with arbitrary nonnegative
weights `μ` replaces worst-case union misses (`subForkAsym`) by the exact expected miss weight
`∑ z ∈ N⁺(s), w z * mass {y ∈ F | D y z = false} μ`. -/
theorem forkSet_weighted_first_moment_asymmetry {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hs : s ∈ outN D V u) {F : Finset ℕ} (hF : F ⊆ forkSet D V u s)
    (μ : ℕ → ℚ) (hμ : ∀ y ∈ F, 0 ≤ μ y) :
    (row q D V w s - mass V w) * mass F μ + ∑ y ∈ F, μ y * w y ≤
      (q : ℚ) * ∑ z ∈ outN D V s, w z * mass (F.filter (fun y => D y z = false)) μ := by
  have hterm : ∀ y ∈ F,
      μ y * ((row q D V w s - mass V w) + w y) ≤
        (q : ℚ) * (μ y * mass (outN D V s \ outN D V y) w) := by
    intro y hy
    have hpair := single_fork_pair_charge hq free hceil hs (hF hy)
    have hmul := mul_le_mul_of_nonneg_left hpair (hμ y hy)
    linarith
  have hsum := sum_le_sum hterm
  have hlhs :
      ∑ y ∈ F, μ y * ((row q D V w s - mass V w) + w y) =
        (row q D V w s - mass V w) * mass F μ + ∑ y ∈ F, μ y * w y := by
    calc ∑ y ∈ F, μ y * ((row q D V w s - mass V w) + w y)
        = ∑ y ∈ F, ((row q D V w s - mass V w) * μ y + μ y * w y) :=
          sum_congr rfl fun y _ => by ring
      _ = (∑ y ∈ F, (row q D V w s - mass V w) * μ y) + ∑ y ∈ F, μ y * w y := sum_add_distrib
      _ = (row q D V w s - mass V w) * mass F μ + ∑ y ∈ F, μ y * w y := by
          rw [← mul_sum]; rfl
  have hrhs :
      ∑ y ∈ F, (q : ℚ) * (μ y * mass (outN D V s \ outN D V y) w) =
        (q : ℚ) * ∑ z ∈ outN D V s, w z * mass (F.filter (fun y => D y z = false)) μ := by
    rw [← mul_sum]
    congr 1
    have hinner : ∀ y ∈ F,
        μ y * mass (outN D V s \ outN D V y) w =
          ∑ z ∈ outN D V s, if D y z = false then μ y * w z else 0 := by
      intro y _
      have heq : outN D V s \ outN D V y = (outN D V s).filter (fun z => D y z = false) := by
        rw [← subForkAsym_singleton]
        ext z; simp [subForkAsym]
      rw [heq, mass, mul_sum, sum_filter]
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [mass, mul_sum, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  linarith

/-- **Unweighted first-moment pairwise fork asymmetry bound (`μ ≡ 1`):**
`(row_q(s) - W) * |F| + mass F w ≤ q * ∑ z ∈ N⁺(s), w z * |{y ∈ F | D y z = false}|`. -/
theorem forkSet_first_moment_asymmetry {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w)
    {u s : ℕ} (hs : s ∈ outN D V u) {F : Finset ℕ} (hF : F ⊆ forkSet D V u s) :
    (row q D V w s - mass V w) * (F.card : ℚ) + mass F w ≤
      (q : ℚ) * ∑ z ∈ outN D V s, w z * ((F.filter (fun y => D y z = false)).card : ℚ) := by
  have h := forkSet_weighted_first_moment_asymmetry hq free hceil hs hF
    (fun _ => (1 : ℚ)) (fun _ _ => zero_le_one)
  have hF1 : mass F (fun _ => (1 : ℚ)) = (F.card : ℚ) := by simp [mass]
  have hFw : (∑ y ∈ F, (1 : ℚ) * w y) = mass F w := by simp [mass]
  have hfilt : ∀ z ∈ outN D V s,
      w z * mass (F.filter (fun y => D y z = false)) (fun _ => (1 : ℚ)) =
        w z * ((F.filter (fun y => D y z = false)).card : ℚ) := by
    intro z _; simp [mass]
  rw [hF1, hFw, sum_congr rfl hfilt] at h
  exact h

/-- **Exact quadratic out-neighborhood identity (`2 ≤ q`):**
under digon-freeness on `N⁺(u)`, `(mass (outN D V u) w)^2` splits exactly into the diagonal
squares, twice the transitive pairs (`fwdSet`), and the out-fork pairs (`forkSet`). -/
theorem outN_mass_sq_identity {q : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    (w : ℕ → ℚ) (u : ℕ) :
    (mass (outN D V u) w) ^ 2 =
      (∑ s ∈ outN D V u, (w s) ^ 2) +
      2 * (∑ s ∈ outN D V u, w s * mass (fwdSet D V u s) w) +
      (∑ s ∈ outN D V u, w s * mass (forkSet D V u s) w) := by
  have hsq : (mass (outN D V u) w) ^ 2 = ∑ s ∈ outN D V u, w s * mass (outN D V u) w := by
    rw [sq, ← sum_mul]; rfl
  have hsplit : ∑ s ∈ outN D V u, w s * mass (outN D V u) w =
      (∑ s ∈ outN D V u, (w s) ^ 2) +
      (∑ s ∈ outN D V u, w s * mass (fwdSet D V u s) w) +
      (∑ s ∈ outN D V u, w s * mass (bwdSet D V u s) w) +
      (∑ s ∈ outN D V u, w s * mass (forkSet D V u s) w) := by
    have hterm : ∀ s ∈ outN D V u,
        w s * mass (outN D V u) w =
          (w s) ^ 2 + w s * mass (fwdSet D V u s) w +
            w s * mass (bwdSet D V u s) w + w s * mass (forkSet D V u s) w := by
      intro s hs
      rw [outN_four_way_mass hq free w hs]
      ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have hbwd_eq_fwd :
      ∑ s ∈ outN D V u, w s * mass (bwdSet D V u s) w =
        ∑ s ∈ outN D V u, w s * mass (fwdSet D V u s) w := by
    have h1 : ∀ s ∈ outN D V u,
        w s * mass (bwdSet D V u s) w =
          ∑ y ∈ outN D V u, if D y s = true then w s * w y else 0 := by
      intro s _
      rw [bwdSet, mass, mul_sum, sum_filter]
    have h2 : ∀ y ∈ outN D V u,
        w y * mass (fwdSet D V u y) w =
          ∑ s ∈ outN D V u, if D y s = true then w s * w y else 0 := by
      intro y _
      rw [fwdSet, mass, mul_sum, sum_filter]
      refine sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl h1, sum_comm, ← sum_congr rfl h2]
  rw [hsq, hsplit, hbwd_eq_fwd]
  ring

/-! ### Section 2: Zero-Slack Cyclic Cluster Exterior Non-Modularity (`SmallerSmallRow`) -/

/-- Strictly exterior out-neighbors of `x` outside cluster `T` that are missed by at least one
other vertex `y ∈ T` (empty iff `x`'s exterior out-neighborhood is contained in the common
exterior neighborhood of `T`). -/
def clusterExtAsym (D : CH.Digraph) (V T : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (outN D V x \ T).filter (fun z => ∃ y ∈ T, D y z = false)

/-- **Zero-slack exterior non-modularity for any proper cluster `T ⊂ V` (`2 ≤ |T|`):**
contracting `M = T` via `CommonExitMargin.some_row_pays` cancels *every* internal cluster arc
with zero slack on `Rec(C_{q+1})`, proving that some `x* ∈ T` pays its entire strict margin
`row_q(x*) - W` strictly from exterior non-modular exits `clusterExtAsym D V T x*`. -/
theorem proper_cluster_exterior_asymmetry {q : ℕ} (small : SmallerSmallRow q V.card)
    (free : QFree D V q) {T : Finset ℕ} (hTV : T ⊆ V) (hT2 : 2 ≤ T.card) (hproper : T ≠ V)
    {w : ℕ → ℚ} (hnn : ∀ x ∈ V, 0 ≤ w x) (hstrict : ∀ x ∈ V \ T, mass V w < row q D V w x) :
    ∃ x ∈ T, row q D V w x - mass V w ≤ (q : ℚ) * mass (clusterExtAsym D V T x) w := by
  classical
  let P : Finset ℕ := (V \ T).filter (fun z => ∀ y ∈ T, D y z = true)
  have hPout : P ⊆ V \ T := filter_subset _ _
  have hcommon : ∀ x ∈ T, ∀ z ∈ P, D x z = true := fun x hx z hz => (mem_filter.mp hz).2 x hx
  obtain ⟨x, hxT, hpay⟩ :=
    CommonExitMargin.some_row_pays small free hTV hT2 hproper hPout hcommon hnn hstrict
  have hsplit : outW D (V \ T) w x = mass P w + mass (clusterExtAsym D V T x) w := by
    rw [outW_eq_mass]
    have hEq : outN D (V \ T) x = P ∪ clusterExtAsym D V T x := by
      ext z
      simp only [P, clusterExtAsym, mem_union, mem_filter, mem_sdiff, mem_outN]
      constructor
      · rintro ⟨⟨hzV, hzT⟩, hxz⟩
        by_cases hall : ∀ y ∈ T, D y z = true
        · exact Or.inl ⟨⟨hzV, hzT⟩, hall⟩
        · push Not at hall
          obtain ⟨y, hyT, hyz⟩ := hall
          exact Or.inr ⟨⟨⟨hzV, hxz⟩, hzT⟩, y, hyT, Bool.eq_false_iff.mpr hyz⟩
      · rintro (⟨⟨hzV, hzT⟩, hall⟩ | ⟨⟨⟨hzV, hxz⟩, hzT⟩, _⟩)
        · exact ⟨⟨hzV, hzT⟩, hall x hxT⟩
        · exact ⟨⟨hzV, hzT⟩, hxz⟩
    have hdisj : Disjoint P (clusterExtAsym D V T x) := by
      rw [disjoint_left]
      intro z hzP hzA
      obtain ⟨_, hall⟩ := mem_filter.mp hzP
      obtain ⟨_, y, hyT, hyz⟩ := mem_filter.mp hzA
      exact Bool.noConfusion ((hall y hyT).symm.trans hyz)
    rw [hEq]
    unfold mass
    exact sum_union hdisj
  refine ⟨x, hxT, ?_⟩
  rw [hsplit] at hpay
  linarith

/-- Out-closure of `T` inside `A` forces every exterior non-modular exit of `x ∈ T` to lie
strictly outside `A` (not just outside `T`). -/
lemma clusterExtAsym_subset_sdiff_ambient {A T : Finset ℕ} (hcl : IsOutClosed D A T)
    {x : ℕ} (hx : x ∈ T) :
    clusterExtAsym D V T x ⊆ V \ A := by
  intro z hz
  obtain ⟨hzs, _⟩ := mem_filter.mp hz
  obtain ⟨hzo, hzT⟩ := mem_sdiff.mp hzs
  obtain ⟨hzV, hxz⟩ := mem_outN.mp hzo
  exact mem_sdiff.mpr ⟨hzV, fun hzA => hzT (hcl.2.2 x hx z hzA hxz)⟩

/-- **Zero-slack non-modularity for any cyclic `IsTerminalCluster` inside `N⁺(u)`:**
every cyclic terminal cluster `T ⊆ N⁺(u)` (`2 ≤ |T|`) has a vertex `x* ∈ T` whose strictly
exterior non-modular exits outside `N⁺(u)` pay the entire strict margin `row_q(x*) - W > 0`
(so no cyclic terminal cluster can be an out-module!). -/
theorem cyclic_terminalCluster_exterior_asymmetry {q u : ℕ} (hq : 1 ≤ q)
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    (hu : u ∈ V) {T : Finset ℕ} (hT : IsTerminalCluster D (outN D V u) T) (hT2 : 2 ≤ T.card)
    {w : ℕ → ℚ} (hnn : ∀ x ∈ V, 0 ≤ w x) (hstrict : ∀ x ∈ V, mass V w < row q D V w x) :
    ∃ x ∈ T,
      clusterExtAsym D V T x ⊆ V \ outN D V u ∧
      (clusterExtAsym D V T x).Nonempty ∧
      row q D V w x - mass V w ≤ (q : ℚ) * mass (clusterExtAsym D V T x) w := by
  have hTV : T ⊆ V := hT.1.1.trans outN_subset
  have hu_notT : u ∉ T := fun huT => loopfree free hq hu (mem_outN.mp (hT.1.1 huT)).2
  have hproper : T ≠ V := fun hEq => hu_notT (hEq.symm ▸ hu)
  obtain ⟨x, hxT, hbound⟩ := proper_cluster_exterior_asymmetry small free hTV hT2 hproper hnn
    (fun z hz => hstrict z (mem_sdiff.mp hz).1)
  have hsub := clusterExtAsym_subset_sdiff_ambient (V := V) hT.1 hxT
  have hne : (clusterExtAsym D V T x).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty] at hbound
    have hm0 : mass ∅ w = 0 := by simp [mass]
    rw [hm0, mul_zero] at hbound
    linarith [hstrict x (hTV hxT)]
  exact ⟨x, hxT, hsub, hne, hbound⟩

/-- **Every cyclic level `1 ≤ k < tow.depth` of a `TerminalTower` is strictly non-modular:**
at every cyclic level `k`, some `x*_k ∈ tow.cluster k` pays its entire strict margin
`row_q(x*_k) - W` from exterior non-modular exits lying strictly outside `commonOutPrefix k`
(for `k = 1`, strictly outside `N⁺(x₀)`). -/
theorem terminalTower_every_cyclic_level_nonmodular {q : ℕ} (hq : 1 ≤ q)
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    {w_nat : ℕ → ℕ} {x0 : ℕ} (tow : TerminalTower q D V w_nat x0)
    {w : ℕ → ℚ} (hnn : ∀ x ∈ V, 0 ≤ w x) (hstrict : ∀ x ∈ V, mass V w < row q D V w x)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < tow.depth) :
    ∃ x ∈ tow.cluster k,
      clusterExtAsym D V (tow.cluster k) x ⊆ V \ commonOutPrefix D V tow.vert k ∧
      (clusterExtAsym D V (tow.cluster k) x).Nonempty ∧
      row q D V w x - mass V w ≤ (q : ℚ) * mass (clusterExtAsym D V (tow.cluster k) x) w := by
  have hTk := tow.cluster_term k hk1 (by omega)
  have hAV : commonOutPrefix D V tow.vert k ⊆ V := filter_subset _ _
  have hTkV : tow.cluster k ⊆ V := hTk.1.1.trans hAV
  have hTk2 : 2 ≤ (tow.cluster k).card := by
    have := tow.level_card k hk1 hkd
    omega
  have hx0_mem : tow.vert 0 ∈ V := tow.vert_mem 0 (by omega)
  have hx0_notT : tow.vert 0 ∉ tow.cluster k := by
    intro h0T
    have h0A := hTk.1.1 h0T
    exact loopfree free hq hx0_mem ((mem_filter.mp h0A).2 0 (by omega))
  have hproper : tow.cluster k ≠ V := fun hEq => hx0_notT (hEq.symm ▸ hx0_mem)
  obtain ⟨x, hxT, hbound⟩ := proper_cluster_exterior_asymmetry small free hTkV hTk2 hproper hnn
    (fun z hz => hstrict z (mem_sdiff.mp hz).1)
  have hsub := clusterExtAsym_subset_sdiff_ambient (V := V) hTk.1 hxT
  have hne : (clusterExtAsym D V (tow.cluster k) x).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty] at hbound
    have hm0 : mass ∅ w = 0 := by simp [mass]
    rw [hm0, mul_zero] at hbound
    linarith [hstrict x (hTkV hxT)]
  exact ⟨x, hxT, hsub, hne, hbound⟩

/-- **Direct `ShortestCycleWeights.Model` + `SmallerSmallRow` instantiation (e.g. `dualSource` +
`seedW` across all 16 open `Capstone.lean` contexts):**
every vertex `x0 ∈ X.V` unwinds into a `TerminalTower` whose every cyclic level `1 ≤ k < depth`
simultaneously obeys the multi-clique ceiling, forced out-forks, weighted ABCZ contraction, AND
zero-slack exterior non-modularity under any strict nonnegative weighting `w` (e.g. `seedW` or
`X.weights`). -/
theorem model_terminalTower_nonmodular {q budget : ℕ} (hq : 1 ≤ q) (X : Model q budget)
    (small : SmallerSmallRow q X.V.card)
    {w : ℕ → ℚ} (hnn : ∀ x ∈ X.V, 0 ≤ w x) (hstrict : ∀ x ∈ X.V, mass X.V w < row q X.D X.V w x)
    {x0 : ℕ} (hx0 : x0 ∈ X.V) :
    ∃ tow : TerminalTower q X.D X.V X.weights x0,
      ∀ k, 1 ≤ k → k < tow.depth →
        ∃ x ∈ tow.cluster k,
          clusterExtAsym X.D X.V (tow.cluster k) x ⊆ X.V \ commonOutPrefix X.D X.V tow.vert k ∧
          (clusterExtAsym X.D X.V (tow.cluster k) x).Nonempty ∧
          row q X.D X.V w x - mass X.V w ≤
            (q : ℚ) * mass (clusterExtAsym X.D X.V (tow.cluster k) x) w := by
  obtain ⟨tow, _⟩ := model_exists_terminalTower hq X hx0
  exact ⟨tow, fun k hk1 hkd =>
    terminalTower_every_cyclic_level_nonmodular hq small X.free tow hnn hstrict hk1 hkd⟩

/-! ### Section 3: Self-Dual `revDigraph D` Cluster Non-Modularity & Two-Parent Reverse Separation -/

/-- Strictly exterior in-neighbors of `x` outside cluster `T` that fail to beat at least one
other vertex `y ∈ T` (exact reverse dual of `clusterExtAsym`). -/
def clusterInExtAsym (D : CH.Digraph) (V T : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (inN D V x \ T).filter (fun z => ∃ y ∈ T, D z y = false)

private lemma outN_rev_eq_inN (x : ℕ) : outN (revDigraph D) V x = inN D V x := by
  ext z; simp [mem_outN, mem_inN, revDigraph]

private lemma row_rev_eq_col (q : ℕ) (π : ℕ → ℚ) (x : ℕ) :
    row q (revDigraph D) V π x = col q D V π x := by
  unfold row col outW inW revDigraph
  rfl

private lemma clusterExtAsym_rev_eq (T : Finset ℕ) (x : ℕ) :
    clusterExtAsym (revDigraph D) V T x = clusterInExtAsym D V T x := by
  ext z
  simp [clusterExtAsym, clusterInExtAsym, outN_rev_eq_inN, revDigraph]

/-- **Self-dual zero-slack non-modularity for column-supercritical weightings (e.g. `nativeReverse`):**
in any `SmallerSmallRow q V.card` digraph with strict columns `mass V π < col q D V π x`, every
proper cluster `T ⊂ V` (`2 ≤ |T|`) has a vertex `x* ∈ T` paying its full column margin
`col_q(x*) - mass V π` strictly through exterior in-neighbor non-modularity `clusterInExtAsym`. -/
theorem dual_proper_cluster_in_asymmetry {q : ℕ} (small : SmallerSmallRow q V.card)
    (free : QFree D V q) {T : Finset ℕ} (hTV : T ⊆ V) (hT2 : 2 ≤ T.card) (hproper : T ≠ V)
    {π : ℕ → ℚ} (hnn : ∀ x ∈ V, 0 ≤ π x) (hstrict : ∀ x ∈ V \ T, mass V π < col q D V π x) :
    ∃ x ∈ T, col q D V π x - mass V π ≤ (q : ℚ) * mass (clusterInExtAsym D V T x) π := by
  have hrev := proper_cluster_exterior_asymmetry (D := revDigraph D) small (qfree_rev free)
    hTV hT2 hproper hnn (fun x hx => by rw [row_rev_eq_col]; exact hstrict x hx)
  obtain ⟨x, hxT, hbound⟩ := hrev
  rw [row_rev_eq_col, clusterExtAsym_rev_eq] at hbound
  exact ⟨x, hxT, hbound⟩

/-- **Zero-slack in-neighborhood non-modularity for cyclic terminal clusters inside `N⁻(u)`:**
every cyclic terminal cluster `I` of `revDigraph D` inside `inN D V u` (`2 ≤ |I|`) has a vertex
`x* ∈ I` whose exterior in-neighbor non-modular set lies strictly outside `inN D V u` and pays
the full column margin `col_q(x*) - mass V π > 0`. -/
theorem dual_inCluster_exterior_asymmetry {q u : ℕ} (hq : 1 ≤ q)
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    (hu : u ∈ V) {I : Finset ℕ} (hI : IsTerminalCluster (revDigraph D) (inN D V u) I)
    (hI2 : 2 ≤ I.card)
    {π : ℕ → ℚ} (hnn : ∀ x ∈ V, 0 ≤ π x) (hstrict : ∀ x ∈ V, mass V π < col q D V π x) :
    ∃ x ∈ I,
      clusterInExtAsym D V I x ⊆ V \ inN D V u ∧
      (clusterInExtAsym D V I x).Nonempty ∧
      col q D V π x - mass V π ≤ (q : ℚ) * mass (clusterInExtAsym D V I x) π := by
  have hI' : IsTerminalCluster (revDigraph D) (outN (revDigraph D) V u) I := by
    rwa [outN_rev_eq_inN]
  obtain ⟨x, hxI, hsub, hne, hbound⟩ :=
    cyclic_terminalCluster_exterior_asymmetry (D := revDigraph D) hq small (qfree_rev free)
      hu hI' hI2 hnn (fun z hz => by rw [row_rev_eq_col]; exact hstrict z hz)
  rw [outN_rev_eq_inN] at hsub
  rw [clusterExtAsym_rev_eq] at hsub hne hbound
  rw [row_rev_eq_col] at hbound
  exact ⟨x, hxI, hsub, hne, hbound⟩

/-- **Quantitative two-parent reverse symmetric-difference floor (for `nativeReverse` at an exact
2-parent root `inN D V b = {p, y}`):**
when `b ∈ V` has exact in-neighborhood `{p, y}` (`p ≠ y`) with `p, y` non-adjacent under an
equalized column weighting `col q D V π x = c > 1 = mass V π` and `SmallerSmallRow q V.card`,
`p` and `y` must have large symmetric-difference in-neighborhood mass:
`2 * (c - 1) + (c - π b) / q ≤ q * mass ((inN p \ inN y) ∪ (inN y \ inN p)) π`. -/
theorem two_parent_reverse_symmDiff_floor {q b p y : ℕ} (hq : 1 ≤ q)
    (small : SmallerSmallRow q V.card) (free : QFree D V q)
    (hb : b ∈ V) (parents : inN D V b = {p, y}) (hne : p ≠ y)
    (hpy : D p y = false) (hyp : D y p = false)
    {π : ℕ → ℚ} {c : ℚ} (hnn : ∀ x ∈ V, 0 ≤ π x) (hmass : mass V π = 1)
    (hhigh : 1 < c) (hcols : ∀ x ∈ V, col q D V π x = c) :
    2 * (c - 1) + (c - π b) / (q : ℚ) ≤
      (q : ℚ) * mass ((inN D V p \ inN D V y) ∪ (inN D V y \ inN D V p)) π := by
  have hpV : p ∈ V := (mem_inN.mp (parents ▸ mem_insert_self p {y})).1
  have hyV : y ∈ V := (mem_inN.mp (parents ▸ mem_insert_of_mem (mem_singleton_self y))).1
  have hrevFree : QFree (revDigraph D) V q := qfree_rev free
  have hrevCeil : HasCommonExitCeiling q (revDigraph D) V π :=
    fun M hMV hM2 P hPout hcom =>
      CommonExitMargin.common_exit_ceiling small hrevFree hMV hM2 hPout hcom hnn
        (fun x hx => by rw [row_rev_eq_col, hcols x (mem_sdiff.mp hx).1, hmass]; exact hhigh)
  have hsym := independent_pair_symmDiff_floor (D := revDigraph D) hq hrevFree hrevCeil
    hpV hyV hne (by simpa [revDigraph] using hyp) (by simpa [revDigraph] using hpy)
  rw [row_rev_eq_col, row_rev_eq_col, hcols p hpV, hcols y hyV, hmass,
    outN_rev_eq_inN, outN_rev_eq_inN] at hsym
  have hcol_b : π b + (q : ℚ) * (π p + π y) = c := by
    have hcb := hcols b hb
    have hEq : col q D V π b = π b + (q : ℚ) * mass (inN D V b) π := by
      simp only [col, inW, mass, inN, sum_filter]
    rw [hEq, parents] at hcb
    simpa only [mass, sum_pair hne] using hcb
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
  have hqne : (q : ℚ) ≠ 0 := ne_of_gt hqpos
  have hsum_py : π p + π y = (c - π b) / (q : ℚ) := by
    rw [eq_div_iff hqne]
    linarith
  linarith

end LeanCH.BR.ClusterNonModularity

/-- info: 'LeanCH.BR.ClusterNonModularity.subset_fork_asymmetry_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.subset_fork_asymmetry_charge

/-- info: 'LeanCH.BR.ClusterNonModularity.forkSet_weighted_first_moment_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.forkSet_weighted_first_moment_asymmetry

/-- info: 'LeanCH.BR.ClusterNonModularity.forkSet_first_moment_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.forkSet_first_moment_asymmetry

/-- info: 'LeanCH.BR.ClusterNonModularity.outN_mass_sq_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.outN_mass_sq_identity

/-- info: 'LeanCH.BR.ClusterNonModularity.proper_cluster_exterior_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.proper_cluster_exterior_asymmetry

/-- info: 'LeanCH.BR.ClusterNonModularity.cyclic_terminalCluster_exterior_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.cyclic_terminalCluster_exterior_asymmetry

/-- info: 'LeanCH.BR.ClusterNonModularity.terminalTower_every_cyclic_level_nonmodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.terminalTower_every_cyclic_level_nonmodular

/-- info: 'LeanCH.BR.ClusterNonModularity.model_terminalTower_nonmodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.model_terminalTower_nonmodular

/-- info: 'LeanCH.BR.ClusterNonModularity.dual_proper_cluster_in_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.dual_proper_cluster_in_asymmetry

/-- info: 'LeanCH.BR.ClusterNonModularity.dual_inCluster_exterior_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.dual_inCluster_exterior_asymmetry

/-- info: 'LeanCH.BR.ClusterNonModularity.two_parent_reverse_symmDiff_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.ClusterNonModularity.two_parent_reverse_symmDiff_floor
