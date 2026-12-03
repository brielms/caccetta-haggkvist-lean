import checkpoints.graph_classes_20261130.TerminalClusterDefect

/-!
# Phase 3: Forced Out-Forks in Cyclic Clusters, Recursive Tower Descent, and Dual Initial Clusters

Builds directly on `OutForkDefect.lean` and `TerminalClusterDefect.lean` with three generic,
finite-`n`, all-`(q, r)` theorems (zero `sorry`, zero `native_decide`, standard axioms only):

1. **Forced out-forks inside every strongly connected / cyclic terminal cluster (`3 ≤ q`):**
   - `strongly_connected_nonadj_card`: for *any* strongly connected `q`-free cluster `T` with
     `2 ≤ T.card` and *any* `s ∈ T`, taking a shortest positive closed walk `s = v₀ → … → v_L = s`
     in `D[T]` gives `q + 1 ≤ L`, pairwise distinct vertices `v₂, …, v_{q-1} ∈ T` non-adjacent to
     `s` in both directions (`q - 2 ≤ |{y ∈ T | y ≠ s ∧ ¬ D s y ∧ ¬ D y s}|`), and a predecessor
     `v_{L-1} ∈ T` with `D (v_{L-1}) s = true`.
   - `cyclic_terminalCluster_forkSet_card` & `cyclic_terminalCluster_bwdSet_nonempty`: every `s ∈ T`
     in a cyclic terminal cluster `T ⊆ N⁺(u)` satisfies `q - 2 ≤ (forkSet D V u s ∩ T).card`
     (hence `(forkSet D V u s).Nonempty` whenever `3 ≤ q`) and `(bwdSet D V u s ∩ T).Nonempty`.
   - `model_terminal_cluster_walk_bridge_forced_fork`: upgrades `model_terminal_cluster_walk_bridge`
     (`3 ≤ q`) so that *every* cyclic terminal step unconditionally activates the
     `+ q * (row_q(u_{j+1}) - W)` LHS bonus in `outFork_asymmetry_bridge`.
2. **Exact finite unwinding of `Rec(C_{q+1})` (`TerminalTower`, `exists_terminalTower`,
   `terminalTower_clique_ceiling`):**
   - Iteratively peels minimal out-closed terminal clusters `T_k ⊆ A_k` via
     `terminalCluster_abcz_nat_step`, maintaining the **exact set equality**
     `A_{k+1} = ⋂_{i ≤ k} N⁺(x_i)` and strict geometric ABCZ contraction
     `(q + 1) * (mass(A_{k+1}) + 1) ≤ 2 * mass(T_k) ≤ 2 * mass(A_k)`, terminating at a finite
     depth `d ≥ 1` with a transitive tournament `x₀ → … → x_d` having **zero** common
     out-neighbors (`⋂_{i ≤ d} N⁺(x_i) = ∅`), simultaneous multi-ancestor forced out-forks
     `q - 2 ≤ (forkSet D V (x i) (x k) ∩ T k).card` for all `i < k < d`, and the multi-clique
     `HasCommonExitCeiling` bound `∑_{i ≤ k} w(x_i) + q * mass(A_{k+1}) ≤ W` at every level.
3. **Zero-cost dual initial cluster (`revDigraph D`) dichotomy:**
   - Instantiates `IsTerminalCluster`, `terminalCluster_abcz_nat_step`, and forced out-forks on
     `revDigraph D := fun x y => D y x`, giving minimal in-closed initial clusters `I ⊆ N⁺(u)`
     that are either singleton sources (`bwdSet u s = ∅`) or cyclic clusters of order `≥ q + 1`
     with `q - 2 ≤ (forkSet u s ∩ I).card` and `(q + 1) * (mass(bwdSet u s) + 1) ≤ 2 * mass I`,
     plugging directly into `source_fork_asymmetry_bound`.
-/

namespace LeanCH.BR.RecursiveClusterTower
open Finset BRq2 BRq3 BR45 BRsub WeightedSD OutFork CommonExitMargin
open OutForkDefect TerminalClusterDefect Closure.ShortestCycleWeights

variable {D : CH.Digraph} {V : Finset ℕ}

/-! ### Section 1: Shortest Closed Walks & Forced Out-Forks Inside Strongly Connected Clusters -/

/-- Extract a vertex sequence `v : ℕ → ℕ` along any `Walk D T a b L` (pure `Prop` recursion). -/
private lemma exists_walk_seq {T : Finset ℕ} {a b L : ℕ} (p : Walk D T a b L) :
    ∃ v : ℕ → ℕ, v 0 = a ∧ v L = b ∧
      (∀ k, 1 ≤ k → k ≤ L → v k ∈ T) ∧
      (∀ k < L, D (v k) (v (k + 1)) = true) := by
  induction p with
  | refl =>
    exact ⟨fun _ => _, rfl, rfl, fun k hk1 hk0 => by omega, fun k hk => by omega⟩
  | @step x y z k hy hxy rest ih =>
    obtain ⟨v', hv0, hvk, hvmem, hvstep⟩ := ih
    refine ⟨fun n => match n with | 0 => x | m + 1 => v' m, rfl, hvk, ?_, ?_⟩
    · intro n hn1 hnk
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => simpa [hv0] using hy
        | succ m' => exact hvmem (m' + 1) (by omega) (by omega)
    · intro n hnk
      cases n with
      | zero => simpa [hv0] using hxy
      | succ m => exact hvstep m (by omega)

/-- Reconstruct a sub-walk of length `d` starting at index `i` from a vertex sequence `v`. -/
private lemma walk_of_seq {T : Finset ℕ} {v : ℕ → ℕ} (i d : ℕ)
    (hmem : ∀ m, 1 ≤ m → m ≤ d → v (i + m) ∈ T)
    (hstep : ∀ m < d, D (v (i + m)) (v (i + m + 1)) = true) :
    Walk D T (v i) (v (i + d)) d := by
  induction d generalizing i with
  | zero => exact .refl (v i)
  | succ d ih =>
    have hrest : Walk D T (v (i + 1)) (v (i + 1 + d)) d :=
      ih (i + 1)
        (fun m hm1 hmd => by
          have := hmem (m + 1) (by omega) (by omega)
          rwa [show i + (m + 1) = i + 1 + m by omega] at this)
        (fun m hmd => by
          have := hstep (m + 1) (by omega)
          rwa [show i + (m + 1) = i + 1 + m by omega] at this)
    have h1 := hmem 1 (by omega) (by omega)
    have hs : D (v i) (v (i + 1)) = true := by simpa using hstep 0 (by omega)
    have heq : i + 1 + d = i + (d + 1) := by omega
    rw [heq] at hrest
    exact Walk.step h1 hs hrest

/-- **Core shortest-closed-walk theorem (general `q : ℕ`, zero cluster overhead):**
in any strongly connected `q`-free digraph `D[T]` with `2 ≤ T.card` and any `s ∈ T`,
there are at least `q - 2` vertices in `T` non-adjacent to `s` in both directions, and at least
one in-neighbor of `s` in `T`. -/
theorem strongly_connected_nonadj_card {q : ℕ} {T : Finset ℕ}
    (free : QFree D T q) (hT2 : 2 ≤ T.card)
    (hsc : ∀ x ∈ T, ∀ y ∈ T, ∃ k, Walk D T x y k) {s : ℕ} (hs : s ∈ T) :
    q - 2 ≤ (T.filter (fun y => y ≠ s ∧ D s y = false ∧ D y s = false)).card ∧
      (T.filter (fun y => D y s = true)).Nonempty := by
  classical
  have hex_pos : ∃ L, 0 < L ∧ Nonempty (Walk D T s s L) := by
    obtain ⟨z, hzT, hzs⟩ := exists_mem_ne (by omega : 1 < T.card) s
    obtain ⟨k1, p1⟩ := hsc s hs z hzT
    obtain ⟨k2, p2⟩ := hsc z hzT s hs
    have hk1 : 0 < k1 := by
      cases p1 with
      | refl => exact absurd rfl hzs.symm
      | step _ _ _ => omega
    exact ⟨k1 + k2, by omega, ⟨p1.append p2⟩⟩
  let L := Nat.find hex_pos
  have hL_spec := Nat.find_spec hex_pos
  have hL_pos : 0 < L := hL_spec.1
  obtain ⟨p⟩ := hL_spec.2
  have hL_min : ∀ m, 0 < m → Nonempty (Walk D T s s m) → L ≤ m :=
    fun m hm hp => Nat.find_min' hex_pos ⟨hm, hp⟩
  have hL_gt_q : q + 1 ≤ L := by
    by_contra hlt
    exact free s L hL_pos (by omega) p
  obtain ⟨v, hv0, hvL, hv_mem', hv_step⟩ := exists_walk_seq p
  have hv_mem : ∀ k ≤ L, v k ∈ T := by
    intro k hk
    cases k with
    | zero => simpa [hv0] using hs
    | succ m => exact hv_mem' (m + 1) (by omega) hk
  have hv_pref : ∀ k ≤ L, Walk D T s (v k) k := by
    intro k hk
    have hw := walk_of_seq (D := D) (T := T) (v := v) 0 k
      (fun m hm1 hmk => hv_mem (0 + m) (by omega))
      (fun m hmk => hv_step (0 + m) (by omega))
    simpa [hv0] using hw
  have hv_suf : ∀ k ≤ L, Walk D T (v k) s (L - k) := by
    intro k hk
    have hw := walk_of_seq (D := D) (T := T) (v := v) k (L - k)
      (fun m hm1 hmk => hv_mem (k + m) (by omega))
      (fun m hmk => hv_step (k + m) (by omega))
    have hkl : k + (L - k) = L := by omega
    rwa [hkl, hvL] at hw
  -- Last vertex v (L - 1) points directly to s!
  have hbwd : (T.filter (fun y => D y s = true)).Nonempty := by
    refine ⟨v (L - 1), mem_filter.mpr ⟨hv_mem (L - 1) (by omega), ?_⟩⟩
    have hst := hv_step (L - 1) (by omega)
    rwa [show L - 1 + 1 = L by omega, hvL] at hst
  -- Injectivity of v on {0, ..., L - 1} by minimality of L
  have hv_inj : ∀ i < L, ∀ j < L, v i = v j → i = j := by
    intro i hi j hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    have hpref : Walk D T s (v i) i := hv_pref i (by omega)
    have hsuf : Walk D T (v j) s (L - j) := hv_suf j (by omega)
    rw [← heq] at hsuf
    by_cases hi0 : i = 0
    · subst hi0
      have hshort : Walk D T s s j := by
        have := hv_pref j (by omega)
        rwa [← heq, hv0] at this
      have := hL_min j (by omega) ⟨hshort⟩
      omega
    · have hshort : Walk D T s s (i + (L - j)) := hpref.append hsuf
      have := hL_min (i + (L - j)) (by omega) ⟨hshort⟩
      omega
  -- No forward chord s -> v k for 2 ≤ k < L (by minimality of L)
  have hno_fwd : ∀ k, 2 ≤ k → k < L → D s (v k) = false := by
    intro k hk2 hkL
    rw [Bool.eq_false_iff]
    intro hsv
    have hsuf : Walk D T (v k) s (L - k) := hv_suf k (by omega)
    have hshort : Walk D T s s (L - k + 1) := .step (hv_mem k (by omega)) hsv hsuf
    have := hL_min (L - k + 1) (by omega) ⟨hshort⟩
    omega
  -- No backward chord v k -> s for 1 ≤ k ≤ q - 1 (by QFree D T q)
  have hno_bwd : ∀ k, 1 ≤ k → k ≤ q - 1 → D (v k) s = false := by
    intro k hk1 hkq
    rw [Bool.eq_false_iff]
    intro hvs
    have hpref : Walk D T s (v k) k := hv_pref k (by omega)
    have hcyc : Walk D T s s (k + 1) := hpref.snoc hs hvs
    exact free s (k + 1) (by omega) (by omega) hcyc
  -- Image of Icc 2 (q - 1) under v gives q - 2 distinct non-adjacent vertices in T!
  let idx := Icc 2 (q - 1)
  have himg_sub : idx.image v ⊆ T.filter (fun y => y ≠ s ∧ D s y = false ∧ D y s = false) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    obtain ⟨hk2, hkq⟩ := mem_Icc.mp hk
    have hkL : k < L := by omega
    refine mem_filter.mpr ⟨hv_mem k (by omega), ?_, hno_fwd k hk2 hkL, hno_bwd k (by omega) hkq⟩
    intro hvs
    have := hv_inj k hkL 0 hL_pos (hvs.trans hv0.symm)
    omega
  have himg_card : (idx.image v).card = q - 2 := by
    rw [card_image_of_injOn]
    · simp only [idx, Nat.card_Icc]
      omega
    · intro i hi j hj heq
      obtain ⟨_, hiq⟩ := mem_Icc.mp hi
      obtain ⟨_, hjq⟩ := mem_Icc.mp hj
      exact hv_inj i (by omega) j (by omega) heq
  exact ⟨himg_card ▸ card_le_card himg_sub, hbwd⟩

/-- **Forced out-forks inside every cyclic terminal cluster (`T ⊆ N⁺(u)`):**
for every `s ∈ T` in a cyclic `IsTerminalCluster` (`2 ≤ T.card`), at least `q - 2` vertices of
`T` lie in `forkSet D V u s ∩ T` (and `bwdSet D V u s ∩ T` is nonempty). -/
theorem cyclic_terminalCluster_forkSet_card {q u : ℕ} (free : QFree D V q)
    {T : Finset ℕ} (hT : IsTerminalCluster D (outN D V u) T) (hT2 : 2 ≤ T.card)
    {s : ℕ} (hs : s ∈ T) :
    q - 2 ≤ (forkSet D V u s ∩ T).card ∧ (bwdSet D V u s ∩ T).Nonempty := by
  have hfreeT : QFree D T q := free.mono_set (hT.1.1.trans outN_subset)
  have hsc : ∀ x ∈ T, ∀ y ∈ T, ∃ k, Walk D T x y k := by
    rcases terminalCluster_dichotomy free hT with ⟨a, hTeq, _⟩ | ⟨_, _, hsc⟩
    · rw [hTeq] at hT2; simp at hT2
    · exact hsc
  obtain ⟨hfk, hbw⟩ := strongly_connected_nonadj_card hfreeT hT2 hsc hs
  have hfk_eq : T.filter (fun y => y ≠ s ∧ D s y = false ∧ D y s = false) =
      forkSet D V u s ∩ T := by
    ext y
    simp only [forkSet, mem_inter, mem_filter]
    exact ⟨fun ⟨hyT, hrest⟩ => ⟨⟨hT.1.1 hyT, hrest⟩, hyT⟩,
      fun ⟨⟨_, hrest⟩, hyT⟩ => ⟨hyT, hrest⟩⟩
  have hbw_eq : T.filter (fun y => D y s = true) = bwdSet D V u s ∩ T := by
    ext y
    simp only [bwdSet, mem_inter, mem_filter]
    exact ⟨fun ⟨hyT, hys⟩ => ⟨⟨hT.1.1 hyT, hys⟩, hyT⟩,
      fun ⟨⟨_, hys⟩, hyT⟩ => ⟨hyT, hys⟩⟩
  rw [hfk_eq] at hfk
  rw [hbw_eq] at hbw
  exact ⟨hfk, hbw⟩

/-- Every cyclic terminal cluster (`2 ≤ T.card`, `3 ≤ q`) unconditionally forces
`(forkSet D V u s).Nonempty` for every `s ∈ T`. -/
theorem cyclic_terminalCluster_forkSet_nonempty {q u : ℕ} (hq : 3 ≤ q) (free : QFree D V q)
    {T : Finset ℕ} (hT : IsTerminalCluster D (outN D V u) T) (hT2 : 2 ≤ T.card)
    {s : ℕ} (hs : s ∈ T) :
    (forkSet D V u s).Nonempty := by
  have hcard := (cyclic_terminalCluster_forkSet_card free hT hT2 hs).1
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (forkSet D V u s ∩ T).card)
  exact ⟨y, (mem_inter.mp hy).1⟩

/-- **Upgraded `Model q budget` walk bridge with automatic cyclic-step LHS activation (`3 ≤ q`):**
along the terminal-cluster walk `u₀ → … → u_{q-1}`, *every* cyclic step `j` (`q + 1 ≤ (T j).card`)
automatically satisfies `q - 2 ≤ (forkSet_j ∩ T j).card` and hence unconditionally activates
`+ q * (row_q(u_{j+1}) - W)` on the LHS of `outFork_asymmetry_bridge`! -/
theorem model_terminal_cluster_walk_bridge_forced_fork {q budget : ℕ} (hq : 3 ≤ q)
    (X : Model q budget) :
    let w : ℕ → ℚ := fun x => (X.weights x : ℚ)
    ∃ (u : ℕ → ℕ) (T : ℕ → Finset ℕ),
      IsOutWalk X.D X.V q u ∧
      (∀ x ∈ X.V, X.weights x ≤ X.weights (u 0)) ∧
      (∀ j < q - 1, IsTerminalCluster X.D (outN X.D X.V (u j)) (T j) ∧ u (j + 1) ∈ T j ∧
        ((T j = {u (j + 1)} ∧ fwdSet X.D X.V (u j) (u (j + 1)) = ∅) ∨
          (q + 1 ≤ (T j).card ∧
            q - 2 ≤ (forkSet X.D X.V (u j) (u (j + 1)) ∩ T j).card ∧
            (bwdSet X.D X.V (u j) (u (j + 1)) ∩ T j).Nonempty ∧
            ((q + 1 : ℕ) : ℚ) * (mass (fwdSet X.D X.V (u j) (u (j + 1))) w + 1) ≤
              2 * mass (T j) w))) ∧
      (∑ i ∈ range q, (row q X.D X.V w (u i) - mass X.V w) +
        (q : ℚ) * ∑ j ∈ (range (q - 1)).filter (fun j => q + 1 ≤ (T j).card),
          (row q X.D X.V w (u (j + 1)) - mass X.V w) ≤
        (q : ℚ) * ∑ j ∈ range (q - 1), mass (fwdSet X.D X.V (u j) (u (j + 1))) w +
        (q : ℚ) * (q : ℚ) * ∑ j ∈ range (q - 1), mass (forkAsym X.D X.V (u j) (u (j + 1))) w) := by
  classical
  dsimp only
  let w : ℕ → ℚ := fun x => (X.weights x : ℚ)
  obtain ⟨u, T, hwalk, hmax, hsteps, hbr, _⟩ := model_terminal_cluster_walk_bridge (by omega : 1 ≤ q) X
  refine ⟨u, T, hwalk, hmax, ?_, ?_⟩
  · intro j hj
    obtain ⟨hTj, hu_mem, hdich⟩ := hsteps j hj
    refine ⟨hTj, hu_mem, ?_⟩
    rcases hdich with hsink | ⟨hord, _, habcz⟩
    · exact Or.inl hsink
    · have h2 : 2 ≤ (T j).card := by omega
      obtain ⟨hfk, hbw⟩ := cyclic_terminalCluster_forkSet_card X.free hTj h2 hu_mem
      exact Or.inr ⟨hord, hfk, hbw, habcz⟩
  · have hsub : (range (q - 1)).filter (fun j => q + 1 ≤ (T j).card) ⊆
        (range (q - 1)).filter (fun j => (forkSet X.D X.V (u j) (u (j + 1))).Nonempty) := by
      intro j hj
      obtain ⟨hjr, hord⟩ := mem_filter.mp hj
      obtain ⟨hTj, hu_mem, _⟩ := hsteps j (mem_range.mp hjr)
      exact mem_filter.mpr ⟨hjr,
        cyclic_terminalCluster_forkSet_nonempty hq X.free hTj (by omega) hu_mem⟩
    have hle_sum : ∑ j ∈ (range (q - 1)).filter (fun j => q + 1 ≤ (T j).card),
          (row q X.D X.V w (u (j + 1)) - mass X.V w) ≤
        ∑ j ∈ (range (q - 1)).filter (fun j => (forkSet X.D X.V (u j) (u (j + 1))).Nonempty),
          (row q X.D X.V w (u (j + 1)) - mass X.V w) := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_
      have hjq : j + 1 < q := by have := mem_range.mp (mem_filter.mp hj).1; omega
      exact sub_nonneg.mpr (X.strict _ (hwalk.1 _ hjq)).le
    have hmul := mul_le_mul_of_nonneg_left hle_sum (Nat.cast_nonneg q : (0 : ℚ) ≤ q)
    linarith

/-! ### Section 2: Exact Finite Unwinding of `Rec(C_{q+1})` (`TerminalTower`) -/

/-- Exact common out-neighborhood in `V` of the first `k` vertices `x 0, …, x (k - 1)`. -/
def commonOutPrefix (D : CH.Digraph) (V : Finset ℕ) (x : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  V.filter (fun y => ∀ i < k, D (x i) y = true)

lemma commonOutPrefix_one (D : CH.Digraph) (V : Finset ℕ) (x : ℕ → ℕ) :
    commonOutPrefix D V x 1 = outN D V (x 0) := by
  ext y
  simp only [commonOutPrefix, mem_filter, mem_outN]
  exact ⟨fun ⟨hyV, h⟩ => ⟨hyV, h 0 (by omega)⟩,
    fun ⟨hyV, h⟩ => ⟨hyV, fun i hi => by rw [show i = 0 by omega]; exact h⟩⟩

lemma commonOutPrefix_succ (D : CH.Digraph) (V : Finset ℕ) (x : ℕ → ℕ) (k : ℕ) :
    commonOutPrefix D V x (k + 1) = outN D (commonOutPrefix D V x k) (x k) := by
  ext y
  simp only [commonOutPrefix, mem_filter, mem_outN]
  constructor
  · rintro ⟨hyV, hall⟩
    exact ⟨⟨hyV, fun i hi => hall i (by omega)⟩, hall k (by omega)⟩
  · rintro ⟨⟨hyV, hall⟩, hky⟩
    refine ⟨hyV, fun i hi => ?_⟩
    by_cases hik : i = k
    · subst hik; exact hky
    · exact hall i (by omega)

/-- A finite recursive terminal-cluster tower unwinding `N⁺(x₀)` to a singleton sink at depth `d ≥ 1`. -/
structure TerminalTower (q : ℕ) (D : CH.Digraph) (V : Finset ℕ) (w : ℕ → ℕ) (x0 : ℕ) where
  depth : ℕ
  depth_pos : 1 ≤ depth
  vert : ℕ → ℕ
  root_eq : vert 0 = x0
  cluster : ℕ → Finset ℕ
  vert_mem : ∀ i ≤ depth, vert i ∈ V
  clique : ∀ i j, i < j → j ≤ depth → D (vert i) (vert j) = true
  cluster_term : ∀ k, 1 ≤ k → k ≤ depth →
    IsTerminalCluster D (commonOutPrefix D V vert k) (cluster k)
  vert_in_cluster : ∀ k, 1 ≤ k → k ≤ depth → vert k ∈ cluster k
  /-- Exact out-closed intersection equality `outN D (cluster k) (vert k) = commonOutPrefix (k+1)`. -/
  step_exact : ∀ k, 1 ≤ k → k ≤ depth →
    outN D (cluster k) (vert k) = commonOutPrefix D V vert (k + 1)
  /-- Zero common out-neighbors at termination (`k = depth`). -/
  term_sink : cluster depth = {vert depth}
  term_empty : commonOutPrefix D V vert (depth + 1) = ∅
  /-- Intermediate cyclic levels (`1 ≤ k < depth`): order `≥ q + 1`, strong connectivity,
  sharp weighted ABCZ `2/(q+1)` contraction, and simultaneous forced out-forks under every
  ancestor `i < k`! -/
  level_card : ∀ k, 1 ≤ k → k < depth → q + 1 ≤ (cluster k).card
  level_sc : ∀ k, 1 ≤ k → k < depth →
    ∀ a ∈ cluster k, ∀ b ∈ cluster k, ∃ m, Walk D (cluster k) a b m
  level_abcz : ∀ k, 1 ≤ k → k < depth →
    ((q + 1 : ℕ) : ℚ) *
        (mass (commonOutPrefix D V vert (k + 1)) (fun z => (w z : ℚ)) + 1) ≤
      2 * mass (cluster k) (fun z => (w z : ℚ))
  level_fork : ∀ k, 1 ≤ k → k < depth → ∀ i < k,
    q - 2 ≤ (forkSet D V (vert i) (vert k) ∩ cluster k).card

private lemma sc_of_terminalCluster {A T : Finset ℕ} (hT : IsTerminalCluster D A T) :
    ∀ x ∈ T, ∀ y ∈ T, ∃ k, Walk D T x y k := by
  classical
  intro x hx
  let R := T.filter (fun z => ∃ k, Walk D T x z k)
  have hRsub : R ⊆ T := filter_subset _ _
  have hRcl : IsOutClosed D A R := by
    refine ⟨hRsub.trans hT.1.1, ⟨x, mem_filter.mpr ⟨hx, 0, .refl x⟩⟩, fun a ha b hb hab => ?_⟩
    obtain ⟨haT, k, hxa⟩ := mem_filter.mp ha
    have hbT : b ∈ T := hT.1.2.2 a haT b hb hab
    exact mem_filter.mpr ⟨hbT, k + 1, hxa.snoc hbT hab⟩
  have hReq : R = T := eq_of_subset_of_card_le hRsub (hT.2 R hRcl)
  intro y hy; rw [← hReq] at hy; exact (mem_filter.mp hy).2

private lemma card_ge_succ_of_sinkless {q : ℕ} (hq : 1 ≤ q) {T : Finset ℕ}
    (free : QFree D T q) (hne : T.Nonempty) (hsinkless : ∀ x ∈ T, (outN D T x).Nonempty) :
    q + 1 ≤ T.card := by
  have hpot := weighted_abcz_harmonic_bound hq free hne (fun _ _ => le_rfl) hsinkless
  have hsum_le : weightedHarmPot D T (fun _ => 1) ≤ (T.card : ℚ) / 2 := by
    unfold weightedHarmPot
    calc ∑ x ∈ T, (1 : ℚ) / ((∑ y ∈ outN D T x, (1 : ℕ) : ℕ) + 1 : ℚ)
        ≤ ∑ _x ∈ T, (1 : ℚ) / 2 := by
          refine sum_le_sum fun x hx => ?_
          have h1 : 1 ≤ (outN D T x).card := card_pos.mpr (hsinkless x hx)
          have h1q : (1 : ℚ) ≤ ((∑ _y ∈ outN D T x, (1 : ℕ) : ℕ) : ℚ) := by
            simp only [sum_const, smul_eq_mul, mul_one]; exact_mod_cast h1
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = (T.card : ℚ) / 2 := by simp [div_eq_mul_inv]
  have hq_le : ((q + 1 : ℕ) : ℚ) ≤ (T.card : ℚ) := by linarith
  exact_mod_cast hq_le

/-- Auxiliary lemma: `IsOutClosed D (commonOutPrefix D V x k) T` implies
`outN D T s = commonOutPrefix D V x (k + 1)` when `x k = s ∈ T`. -/
private lemma outN_cluster_eq_commonOutPrefix_succ {x : ℕ → ℕ} {k : ℕ} {T : Finset ℕ}
    (hT : IsOutClosed D (commonOutPrefix D V x k) T) (hs : x k ∈ T) :
    outN D T (x k) = commonOutPrefix D V x (k + 1) := by
  rw [commonOutPrefix_succ]
  ext y
  simp only [mem_outN]
  constructor
  · rintro ⟨hyT, hxy⟩; exact ⟨hT.1 hyT, hxy⟩
  · rintro ⟨hyA, hxy⟩; exact ⟨hT.2.2 (x k) hs y hyA hxy, hxy⟩

private lemma commonOutPrefix_congr {x y : ℕ → ℕ} {k : ℕ}
    (h : ∀ i < k, x i = y i) : commonOutPrefix D V x k = commonOutPrefix D V y k := by
  ext z
  simp only [commonOutPrefix, mem_filter]
  exact ⟨fun ⟨hz, hall⟩ => ⟨hz, fun i hi => h i hi ▸ hall i hi⟩,
    fun ⟨hz, hall⟩ => ⟨hz, fun i hi => (h i hi).symm ▸ hall i hi⟩⟩

/-- **Existence of the exact finite recursive unwinding tower (`exists_terminalTower`):**
from any `x0 ∈ V` with nonempty `N⁺(x0)` in a `q`-free digraph (`1 ≤ q`) with positive integer
weights `w`, finite-`n` guarantees a `TerminalTower` peeling nested cyclic terminal clusters at
geometric ABCZ rate `2/(q+1)` down to a singleton sink with zero common out-neighbors! -/
theorem exists_terminalTower {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℕ} (hpos : ∀ x ∈ V, 1 ≤ w x) {x0 : ℕ} (hx0 : x0 ∈ V)
    (hne0 : (outN D V x0).Nonempty) :
    Nonempty (TerminalTower q D V w x0) := by
  classical
  -- Strong induction on the cardinality `m` of the current common out-neighborhood `A = commonOutPrefix k`
  have aux : ∀ m (k : ℕ) (x : ℕ → ℕ),
      1 ≤ k →
      (∀ i < k, x i ∈ V) →
      (∀ i j, i < j → j < k → D (x i) (x j) = true) →
      (commonOutPrefix D V x k).Nonempty →
      (commonOutPrefix D V x k).card = m →
      ∃ (d : ℕ) (y : ℕ → ℕ) (T : ℕ → Finset ℕ),
        k ≤ d ∧
        (∀ i < k, y i = x i) ∧
        (∀ i, k ≤ i → i ≤ d → y i ∈ V) ∧
        (∀ i j, i < j → j ≤ d → D (y i) (y j) = true) ∧
        (∀ r, k ≤ r → r ≤ d → IsTerminalCluster D (commonOutPrefix D V y r) (T r)) ∧
        (∀ r, k ≤ r → r ≤ d → y r ∈ T r) ∧
        (∀ r, k ≤ r → r ≤ d → outN D (T r) (y r) = commonOutPrefix D V y (r + 1)) ∧
        T d = {y d} ∧
        commonOutPrefix D V y (d + 1) = ∅ ∧
        (∀ r, k ≤ r → r < d → q + 1 ≤ (T r).card) ∧
        (∀ r, k ≤ r → r < d → ∀ a ∈ T r, ∀ b ∈ T r, ∃ l, Walk D (T r) a b l) ∧
        (∀ r, k ≤ r → r < d →
          ((q + 1 : ℕ) : ℚ) *
              (mass (commonOutPrefix D V y (r + 1)) (fun z => (w z : ℚ)) + 1) ≤
            2 * mass (T r) (fun z => (w z : ℚ))) ∧
        (∀ r, k ≤ r → r < d → ∀ i < r,
          q - 2 ≤ (forkSet D V (y i) (y r) ∩ T r).card) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k x hk1 hxV hxcl hAne hAcard
      let A := commonOutPrefix D V x k
      obtain ⟨Tk, hTk⟩ := exists_terminalCluster D hAne
      have hAV : A ⊆ V := filter_subset _ _
      have hTkV : Tk ⊆ V := hTk.1.1.trans hAV
      have hfreeTk : QFree D Tk q := free.mono_set hTkV
      by_cases hsink : ∃ s ∈ Tk, ¬ (outN D Tk s).Nonempty
      · obtain ⟨s, hsTk, hns⟩ := hsink
        have hempty_out : outN D Tk s = ∅ := not_nonempty_iff_eq_empty.mp hns
        have hsing_closed : IsOutClosed D A {s} := by
          refine ⟨singleton_subset_iff.mpr (hTk.1.1 hsTk), singleton_nonempty s, fun a ha b hb hab => ?_⟩
          rw [mem_singleton.mp ha] at hab
          have hbTk : b ∈ Tk := hTk.1.2.2 s hsTk b hb hab
          have : b ∈ outN D Tk s := mem_outN.mpr ⟨hbTk, hab⟩
          rw [hempty_out] at this
          exact absurd this (notMem_empty b)
        have hTkeq : Tk = {s} := by
          have hle1 : Tk.card ≤ 1 := by simpa using hTk.2 {s} hsing_closed
          exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsTk) (by simpa using hle1)).symm
        let y : ℕ → ℕ := fun i => if i = k then s else x i
        let T : ℕ → Finset ℕ := fun _ => Tk
        have hy_pref : ∀ i < k, y i = x i := fun i hi => by simp [y, Nat.ne_of_lt hi]
        have hyk : y k = s := by simp [y]
        have hA_eq : commonOutPrefix D V y k = A := commonOutPrefix_congr hy_pref
        have hsA : s ∈ A := hTk.1.1 hsTk
        have hsV : s ∈ V := hAV hsA
        have hstep_eq : outN D Tk (y k) = commonOutPrefix D V y (k + 1) := by
          have hTk' : IsOutClosed D (commonOutPrefix D V y k) Tk := hA_eq ▸ hTk.1
          exact outN_cluster_eq_commonOutPrefix_succ hTk' (hyk ▸ hsTk)
        refine ⟨k, y, T, le_rfl, hy_pref, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          fun r hr1 hr2 => by omega, fun r hr1 hr2 => by omega,
          fun r hr1 hr2 => by omega, fun r hr1 hr2 => by omega⟩
        · intro i hi1 hi2
          have hik : i = k := by omega
          subst hik; simpa [y] using hsV
        · intro i j hij hjk
          by_cases hjeq : j = k
          · subst hjeq
            rw [hy_pref i hij, hyk]
            exact (mem_filter.mp hsA).2 i hij
          · have hjlt : j < k := by omega
            rw [hy_pref i (by omega), hy_pref j hjlt]
            exact hxcl i j hij hjlt
        · intro r hr1 hr2
          have hrk : r = k := by omega
          subst hrk; simpa [T, hA_eq] using hTk
        · intro r hr1 hr2
          have hrk : r = k := by omega
          subst hrk; simpa [T, hyk] using hsTk
        · intro r hr1 hr2
          have hrk : r = k := by omega
          subst hrk; exact hstep_eq
        · simpa [T, hyk] using hTkeq
        · rw [← hstep_eq, hyk, hempty_out]
      · push Not at hsink
        have hord : q + 1 ≤ Tk.card := card_ge_succ_of_sinkless hq hfreeTk hTk.1.2.1 hsink
        have hsc : ∀ a ∈ Tk, ∀ b ∈ Tk, ∃ l, Walk D Tk a b l :=
          sc_of_terminalCluster hTk
        -- Pick optimal s ∈ Tk via weighted ABCZ on Tk
        have hposTk : ∀ z ∈ Tk, 1 ≤ w z := fun z hz => hpos z (hTkV hz)
        obtain ⟨s, hsTk, hmin_s⟩ := exists_min_image Tk (fun z => ∑ z' ∈ outN D Tk z, w z') hTk.1.2.1
        have habcz_s : ((q + 1 : ℕ) : ℚ) *
            (mass (outN D Tk s) (fun z => (w z : ℚ)) + 1) ≤
            2 * mass Tk (fun z => (w z : ℚ)) := by
          have habcz := weighted_abcz_harmonic_bound hq hfreeTk hTk.1.2.1 hposTk hsink
          let dmin : ℕ := ∑ z' ∈ outN D Tk s, w z'
          have hden_pos : (0 : ℚ) < (dmin : ℚ) + 1 := by positivity
          have hsum_le : weightedHarmPot D Tk w ≤
              mass Tk (fun z => (w z : ℚ)) / ((dmin : ℚ) + 1) := by
            unfold weightedHarmPot mass
            rw [sum_div]
            refine sum_le_sum fun z hz => ?_
            have hle : (dmin : ℚ) + 1 ≤ ((∑ z' ∈ outN D Tk z, w z' : ℕ) : ℚ) + 1 := by
              have := hmin_s z hz
              exact_mod_cast Nat.add_le_add_right this 1
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hle
          have hmul := mul_le_mul_of_nonneg_right (habcz.trans hsum_le) hden_pos.le
          rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
          have hcast : (dmin : ℚ) = mass (outN D Tk s) (fun z => (w z : ℚ)) := by
            simp only [dmin, mass]; push_cast; rfl
          rw [hcast] at hmul
          linarith
        -- Set x' extending x by x' k = s, and A' = commonOutPrefix (k+1) = outN D Tk s
        let x' : ℕ → ℕ := fun i => if i = k then s else x i
        have hx'_pref : ∀ i < k, x' i = x i := fun i hi => by simp [x', Nat.ne_of_lt hi]
        have hx'k : x' k = s := by simp [x']
        have hA_eq' : commonOutPrefix D V x' k = A := commonOutPrefix_congr hx'_pref
        have hA'_eq : outN D Tk s = commonOutPrefix D V x' (k + 1) := by
          have hTk' : IsOutClosed D (commonOutPrefix D V x' k) Tk := hA_eq' ▸ hTk.1
          simpa [hx'k] using outN_cluster_eq_commonOutPrefix_succ hTk' (hx'k ▸ hsTk)
        have hA'_ne : (commonOutPrefix D V x' (k + 1)).Nonempty := hA'_eq ▸ hsink s hsTk
        have hA'_lt : (commonOutPrefix D V x' (k + 1)).card < m := by
          rw [← hA'_eq]
          have hsub_er : outN D Tk s ⊆ Tk.erase s := by
            intro z hz
            obtain ⟨hzTk, hsz⟩ := mem_outN.mp hz
            refine mem_erase.mpr ⟨?_, hzTk⟩
            rintro rfl; exact loopfree free hq (hTkV hsTk) hsz
          have h1 : (outN D Tk s).card ≤ (Tk.erase s).card := card_le_card hsub_er
          have h2 : (Tk.erase s).card < Tk.card := card_erase_lt_of_mem hsTk
          have h3 : Tk.card ≤ A.card := card_le_card hTk.1.1
          have hAm : A.card = m := hAcard
          omega
        have hsA : s ∈ A := hTk.1.1 hsTk
        have hx'V : ∀ i < k + 1, x' i ∈ V := by
          intro i hi
          by_cases hik : i = k
          · subst hik; simpa [x'] using hAV hsA
          · rw [hx'_pref i (by omega)]; exact hxV i (by omega)
        have hx'cl : ∀ i j, i < j → j < k + 1 → D (x' i) (x' j) = true := by
          intro i j hij hj
          by_cases hjk : j = k
          · subst hjk
            rw [hx'_pref i hij, hx'k]
            exact (mem_filter.mp hsA).2 i hij
          · rw [hx'_pref i (by omega), hx'_pref j (by omega)]
            exact hxcl i j hij (by omega)
        obtain ⟨d, y, T', hkd, hy_pref', hyV', hycl', hT'term, hy_in_T', hT'step,
          hT'sink, hT'empty, hT'card, hT'sc, hT'abcz, hT'fork⟩ :=
          ih (commonOutPrefix D V x' (k + 1)).card hA'_lt (k + 1) x' (by omega) hx'V hx'cl hA'_ne rfl
        let T : ℕ → Finset ℕ := fun r => if r = k then Tk else T' r
        have hy_pref : ∀ i < k, y i = x i := fun i hi =>
          (hy_pref' i (by omega)).trans (hx'_pref i hi)
        have hyk : y k = s := (hy_pref' k (by omega)).trans hx'k
        have hAy_k : commonOutPrefix D V y k = A := commonOutPrefix_congr hy_pref
        have hAy_k1 : commonOutPrefix D V y (k + 1) = commonOutPrefix D V x' (k + 1) :=
          commonOutPrefix_congr hy_pref'
        have hd_ne_k : d ≠ k := by omega
        -- Forced out-forks at level k under EVERY ancestor i < k!
        have hfk_k : ∀ i < k, q - 2 ≤ (forkSet D V (y i) (y k) ∩ Tk).card := by
          intro i hi
          have h2 : 2 ≤ Tk.card := by omega
          have hnonadj := (strongly_connected_nonadj_card hfreeTk h2 hsc hsTk).1
          have hsub_fk : Tk.filter (fun z => z ≠ s ∧ D s z = false ∧ D z s = false) ⊆
              forkSet D V (y i) (y k) ∩ Tk := by
            intro z hz
            obtain ⟨hzTk, hne, hsz, hzs⟩ := mem_filter.mp hz
            have hzA : z ∈ A := hTk.1.1 hzTk
            have hiz : D (y i) z = true := by
              rw [hy_pref i hi]; exact (mem_filter.mp hzA).2 i hi
            rw [hyk]
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_outN.mpr ⟨hTkV hzTk, hiz⟩, hne, hsz, hzs⟩, hzTk⟩
          exact hnonadj.trans (card_le_card hsub_fk)
        refine ⟨d, y, T, by omega, hy_pref, ?_, hycl', ?_, ?_, ?_, ?_, hT'empty, ?_, ?_, ?_, ?_⟩
        · intro i hi1 hi2
          by_cases hik : i = k
          · subst hik; rw [hyk]; exact hAV hsA
          · exact hyV' i (by omega) hi2
        · intro r hr1 hr2
          by_cases hrk : r = k
          · subst hrk; simpa [T, hAy_k] using hTk
          · simp only [T, hrk, ite_false]; exact hT'term r (by omega) hr2
        · intro r hr1 hr2
          by_cases hrk : r = k
          · subst hrk; simpa [T, hyk] using hsTk
          · simp only [T, hrk, ite_false]; exact hy_in_T' r (by omega) hr2
        · intro r hr1 hr2
          by_cases hrk : r = k
          · subst hrk; simp only [T, ite_true, hyk, hAy_k1]; exact hA'_eq
          · simp only [T, hrk, ite_false]; exact hT'step r (by omega) hr2
        · simp only [T, hd_ne_k, ite_false]; exact hT'sink
        · intro r hr1 hr2
          by_cases hrk : r = k
          · subst hrk; simpa [T] using hord
          · simp only [T, hrk, ite_false]; exact hT'card r (by omega) hr2
        · intro r hr1 hr2
          by_cases hrk : r = k
          · subst hrk; simpa [T] using hsc
          · simp only [T, hrk, ite_false]; exact hT'sc r (by omega) hr2
        · intro r hr1 hr2
          by_cases hrk : r = k
          · subst hrk
            simp only [T, ite_true, hAy_k1, ← hA'_eq]
            exact habcz_s
          · simp only [T, hrk, ite_false]; exact hT'abcz r (by omega) hr2
        · intro r hr1 hr2 i hi
          by_cases hrk : r = k
          · subst hrk; simp only [T, ite_true]; exact hfk_k i hi
          · simp only [T, hrk, ite_false]; exact hT'fork r (by omega) hr2 i hi
  let xinit : ℕ → ℕ := fun _ => x0
  have hA1_ne : (commonOutPrefix D V xinit 1).Nonempty := by
    rwa [commonOutPrefix_one]
  obtain ⟨d, y, T, hd1, hy0, hyV, hycl, hTterm, hyinT, hTstep, hTsink, hTempty,
    hTcard, hTsc, hTabcz, hTfork⟩ :=
    aux (commonOutPrefix D V xinit 1).card 1 xinit le_rfl
      (fun i hi => by rw [show i = 0 by omega]; exact hx0)
      (fun i j hij hj => by omega) hA1_ne rfl
  refine ⟨⟨d, hd1, y, hy0 0 (by omega), T, ?_, hycl, hTterm, hyinT, hTstep,
    hTsink, hTempty, hTcard, hTsc, hTabcz, hTfork⟩⟩
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0; rw [hy0 0 (by omega)]; exact hx0
  · exact hyV i (by omega) hi

/-- **Multi-clique `HasCommonExitCeiling` at every level `1 ≤ k ≤ tower.depth`:**
generalizes `transitive_arc_ceiling` from 2-arcs to the entire recursive transitive tower,
proving `(∑ i ∈ range (k + 1), w (tower.vert i)) + q * mass (commonOutPrefix (k + 1)) w ≤ W`. -/
theorem terminalTower_clique_ceiling {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℕ} {x0 : ℕ} (tow : TerminalTower q D V w x0)
    (hceil : HasCommonExitCeiling q D V (fun z => (w z : ℚ)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ tow.depth) :
    (∑ i ∈ range (k + 1), (w (tow.vert i) : ℚ)) +
      (q : ℚ) * mass (commonOutPrefix D V tow.vert (k + 1)) (fun z => (w z : ℚ)) ≤
      mass V (fun z => (w z : ℚ)) := by
  classical
  let wq : ℕ → ℚ := fun z => (w z : ℚ)
  let M : Finset ℕ := (range (k + 1)).image tow.vert
  let P : Finset ℕ := commonOutPrefix D V tow.vert (k + 1)
  have hinj : Set.InjOn tow.vert (↑(range (k + 1))) := by
    intro i hi j hj heq
    have hi' : i ≤ k := by have := mem_range.mp hi; omega
    have hj' : j ≤ k := by have := mem_range.mp hj; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have harc := tow.clique i j hij (by omega)
      rw [heq] at harc
      exact loopfree free hq (tow.vert_mem j (by omega)) harc
    · have harc := tow.clique j i hji (by omega)
      rw [heq] at harc
      exact loopfree free hq (tow.vert_mem j (by omega)) harc
  have hMV : M ⊆ V := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact tow.vert_mem i (by have := mem_range.mp hi; omega)
  have hM2 : 2 ≤ M.card := by
    rw [card_image_of_injOn hinj, card_range]
    omega
  have hPout : P ⊆ V \ M := by
    intro y hy
    obtain ⟨hyV, hall⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨hyV, fun hyM => ?_⟩
    obtain ⟨i, hi, heq⟩ := mem_image.mp hyM
    have harc := hall i (mem_range.mp hi)
    rw [heq] at harc
    exact loopfree free hq hyV harc
  have hcom : ∀ a ∈ M, ∀ y ∈ P, D a y = true := by
    intro a ha y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hy).2 i (mem_range.mp hi)
  have hc := hceil M hMV hM2 P hPout hcom
  have hmassM : mass M wq = ∑ i ∈ range (k + 1), wq (tow.vert i) := by
    unfold mass; exact sum_image hinj
  rwa [hmassM] at hc

/-- Direct instantiation of `exists_terminalTower` + `terminalTower_clique_ceiling` on
`ShortestCycleWeights.Model`: every vertex `x0 ∈ X.V` unwinds into a `TerminalTower` satisfying
the multi-clique ceiling at every level `1 ≤ k ≤ depth`. -/
theorem model_exists_terminalTower {q budget : ℕ} (hq : 1 ≤ q) (X : Model q budget)
    {x0 : ℕ} (hx0 : x0 ∈ X.V) :
    ∃ tow : TerminalTower q X.D X.V X.weights x0,
      ∀ k, 1 ≤ k → k ≤ tow.depth →
        (∑ i ∈ range (k + 1), (X.weights (tow.vert i) : ℚ)) +
          (q : ℚ) * mass (commonOutPrefix X.D X.V tow.vert (k + 1)) (fun z => (X.weights z : ℚ)) ≤
          mass X.V (fun z => (X.weights z : ℚ)) := by
  have hne0 : (outN X.D X.V x0).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have hlt := X.strict x0 hx0
    simp only [row, outW_eq_mass, he, mass, sum_empty, mul_zero, add_zero] at hlt
    have hle : (X.weights x0 : ℚ) ≤ ∑ v ∈ X.V, (X.weights v : ℚ) :=
      single_le_sum (fun y _ => Nat.cast_nonneg _) hx0
    linarith
  obtain ⟨tow⟩ := exists_terminalTower hq X.free (fun y hy => X.positive y hy) hx0 hne0
  exact ⟨tow, fun k hk1 hkd =>
    terminalTower_clique_ceiling hq X.free tow (model_common_exit_ceiling X) hk1 hkd⟩

/-! ### Section 3: Zero-Cost Dual Initial Clusters via `revDigraph` (`flip D`) -/

/-- Reversed digraph `x →_rev y ↔ y →_D x`. -/
def revDigraph (D : CH.Digraph) : CH.Digraph :=
  fun x y => D y x

/-- Minimal nonempty in-closed subset of `A` (dual of `IsTerminalCluster`). -/
def IsInitialCluster (D : CH.Digraph) (A I : Finset ℕ) : Prop :=
  IsTerminalCluster (revDigraph D) A I

lemma walk_rev {T : Finset ℕ} {a b L : ℕ} (ha : a ∈ T) (p : Walk (revDigraph D) T a b L) :
    Walk D T b a L := by
  induction p with
  | refl => exact .refl _
  | step hv hab _ ih => exact (ih hv).snoc ha hab

lemma qfree_rev {q : ℕ} (free : QFree D V q) : QFree (revDigraph D) V q := by
  intro a L hL hLq p
  have ha : a ∈ V := by
    cases p with
    | refl => omega
    | step hv _ rest => exact rest.end_mem_or.elim (fun h => h.symm ▸ hv) id
  exact free a L hL hLq (walk_rev ha p)

lemma bwdSet_eq_rev_outN_of_initial {u s : ℕ} {I : Finset ℕ}
    (hI : IsInitialCluster D (outN D V u) I) (hs : s ∈ I) :
    bwdSet D V u s = outN (revDigraph D) I s := by
  ext y
  simp only [bwdSet, mem_filter, mem_outN, revDigraph]
  constructor
  · rintro ⟨hyu, hys⟩; exact ⟨hI.1.2.2 s hs y (mem_outN.mpr hyu) hys, hys⟩
  · rintro ⟨hyI, hys⟩; exact ⟨mem_outN.mp (hI.1.1 hyI), hys⟩

/-- **Zero-cost dual initial-cluster step selection (`revDigraph D`):**
every nonempty `N⁺(u)` contains a minimal in-closed initial cluster `I ⊆ N⁺(u)` and `s ∈ I`
that is either an exact source (`I = {s}`, `bwdSet u s = ∅`), or a strongly connected cyclic
initial cluster of order `≥ q + 1` with `bwdSet u s ⊆ I.erase s`, `q - 2 ≤ (forkSet u s ∩ I).card`,
and the dual ABCZ bound `(q + 1) * (mass(bwdSet u s) + 1) ≤ 2 * mass I`. -/
theorem exists_optimal_initial_nat_step {q u : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    (hne : (outN D V u).Nonempty) {w : ℕ → ℕ} (hpos : ∀ x ∈ V, 1 ≤ w x) :
    ∃ I, IsInitialCluster D (outN D V u) I ∧ ∃ s ∈ I,
      (I = {s} ∧ bwdSet D V u s = ∅) ∨
      (q + 1 ≤ I.card ∧
        bwdSet D V u s ⊆ I.erase s ∧
        q - 2 ≤ (forkSet D V u s ∩ I).card ∧
        (∀ x ∈ I, ∀ y ∈ I, ∃ k, Walk D I x y k) ∧
        ((q + 1 : ℕ) : ℚ) * (mass (bwdSet D V u s) (fun x => (w x : ℚ)) + 1) ≤
          2 * mass I (fun x => (w x : ℚ))) := by
  have hfree_rev : QFree (revDigraph D) V q := qfree_rev free
  obtain ⟨I, hI⟩ := exists_terminalCluster (revDigraph D) hne
  have hIV : I ⊆ V := hI.1.1.trans outN_subset
  have hfreeI_rev : QFree (revDigraph D) I q := hfree_rev.mono_set hIV
  have hfreeI : QFree D I q := free.mono_set hIV
  by_cases hsrc : ∃ s ∈ I, ¬ (outN (revDigraph D) I s).Nonempty
  · obtain ⟨s, hsI, hns⟩ := hsrc
    have hempty : outN (revDigraph D) I s = ∅ := not_nonempty_iff_eq_empty.mp hns
    have hsing_closed : IsOutClosed (revDigraph D) (outN D V u) {s} := by
      refine ⟨singleton_subset_iff.mpr (hI.1.1 hsI), singleton_nonempty s, fun a ha b hb hab => ?_⟩
      rw [mem_singleton.mp ha] at hab
      have hbI : b ∈ I := hI.1.2.2 s hsI b hb hab
      have : b ∈ outN (revDigraph D) I s := mem_outN.mpr ⟨hbI, hab⟩
      rw [hempty] at this
      exact absurd this (notMem_empty b)
    have hIeq : I = {s} := by
      have hle1 : I.card ≤ 1 := by simpa using hI.2 {s} hsing_closed
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsI) (by simpa using hle1)).symm
    refine ⟨I, hI, s, hsI, Or.inl ⟨hIeq, ?_⟩⟩
    rw [bwdSet_eq_rev_outN_of_initial hI hsI, hempty]
  · push Not at hsrc
    have hord : q + 1 ≤ I.card := card_ge_succ_of_sinkless hq hfreeI_rev hI.1.2.1 hsrc
    have hsc_rev : ∀ x ∈ I, ∀ y ∈ I, ∃ k, Walk (revDigraph D) I x y k := sc_of_terminalCluster hI
    have hsc : ∀ x ∈ I, ∀ y ∈ I, ∃ k, Walk D I x y k := fun x hx y hy => by
      obtain ⟨k, p⟩ := hsc_rev y hy x hx
      exact ⟨k, walk_rev hy p⟩
    -- Pick s ∈ I minimizing ∑ y ∈ outN (revDigraph D) I s, w y via weighted_abcz_harmonic_bound
    have hposI : ∀ x ∈ I, 1 ≤ w x := fun x hx => hpos x (hIV hx)
    obtain ⟨s, hsI, hmin_s⟩ := exists_min_image I (fun x => ∑ y ∈ outN (revDigraph D) I x, w y) hI.1.2.1
    have habcz_s : ((q + 1 : ℕ) : ℚ) *
        (mass (bwdSet D V u s) (fun x => (w x : ℚ)) + 1) ≤
        2 * mass I (fun x => (w x : ℚ)) := by
      have habcz := weighted_abcz_harmonic_bound hq hfreeI_rev hI.1.2.1 hposI hsrc
      let dmin : ℕ := ∑ y ∈ outN (revDigraph D) I s, w y
      have hden_pos : (0 : ℚ) < (dmin : ℚ) + 1 := by positivity
      have hsum_le : weightedHarmPot (revDigraph D) I w ≤
          mass I (fun x => (w x : ℚ)) / ((dmin : ℚ) + 1) := by
        unfold weightedHarmPot mass
        rw [sum_div]
        refine sum_le_sum fun x hx => ?_
        have hle : (dmin : ℚ) + 1 ≤ ((∑ y ∈ outN (revDigraph D) I x, w y : ℕ) : ℚ) + 1 := by
          have := hmin_s x hx
          exact_mod_cast Nat.add_le_add_right this 1
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hle
      have hmul := mul_le_mul_of_nonneg_right (habcz.trans hsum_le) hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
      rw [bwdSet_eq_rev_outN_of_initial hI hsI]
      have hcast : (dmin : ℚ) = mass (outN (revDigraph D) I s) (fun x => (w x : ℚ)) := by
        simp only [dmin, mass]; push_cast; rfl
      rw [hcast] at hmul
      linarith
    have hbwd_sub : bwdSet D V u s ⊆ I.erase s := by
      rw [bwdSet_eq_rev_outN_of_initial hI hsI]
      intro y hy
      obtain ⟨hyI, hys⟩ := mem_outN.mp hy
      refine mem_erase.mpr ⟨?_, hyI⟩
      rintro rfl; exact loopfree free hq (hIV hsI) hys
    have hfk_card : q - 2 ≤ (forkSet D V u s ∩ I).card := by
      have hnonadj := (strongly_connected_nonadj_card hfreeI (by omega) hsc hsI).1
      have heq : I.filter (fun y => y ≠ s ∧ D s y = false ∧ D y s = false) =
          forkSet D V u s ∩ I := by
        ext y; simp only [forkSet, mem_inter, mem_filter]
        exact ⟨fun ⟨hyI, hr⟩ => ⟨⟨hI.1.1 hyI, hr⟩, hyI⟩, fun ⟨⟨_, hr⟩, hyI⟩ => ⟨hyI, hr⟩⟩
      rwa [← heq]
    exact ⟨I, hI, s, hsI, Or.inr ⟨hord, hbwd_sub, hfk_card, hsc, habcz_s⟩⟩

/-- **Direct hook into `source_fork_asymmetry_bound` (`3 ≤ q`):**
for any vertex `u ∈ V` with nonempty `N⁺(u)` under `HasCommonExitCeiling`, there is an initial
cluster `I ⊆ N⁺(u)` and `s ∈ I` that is *either* a source (`bwdSet u s = ∅`, giving
`row_q u - W ≤ (q - 1) w s + q * mass(forkSet u s)`), *or* a cyclic cluster of order `≥ q + 1`
where BOTH `source_fork_asymmetry_bound` (forced `forkSet ≠ ∅`!) AND the dual ABCZ bound
`(q + 1) * (mass(bwdSet u s) + 1) ≤ 2 * mass I` hold simultaneously! -/
theorem initialCluster_source_or_asymmetry_bound {q u : ℕ} (hq : 3 ≤ q) (free : QFree D V q)
    {w : ℕ → ℕ} (hpos : ∀ x ∈ V, 1 ≤ w x)
    (hceil : HasCommonExitCeiling q D V (fun x => (w x : ℚ)))
    (hu : u ∈ V) (hne : (outN D V u).Nonempty) :
    let wq : ℕ → ℚ := fun x => (w x : ℚ)
    ∃ I, IsInitialCluster D (outN D V u) I ∧ ∃ s ∈ I,
      (I = {s} ∧ bwdSet D V u s = ∅ ∧
        row q D V wq u - mass V wq ≤ ((q : ℚ) - 1) * wq s + (q : ℚ) * mass (forkSet D V u s) wq) ∨
      (q + 1 ≤ I.card ∧
        ((q + 1 : ℕ) : ℚ) * (mass (bwdSet D V u s) wq + 1) ≤ 2 * mass I wq ∧
        (row q D V wq u - mass V wq) + (q : ℚ) * (row q D V wq s - mass V wq) ≤
          ((q : ℚ) - 1) * wq s + (q : ℚ) * mass (bwdSet D V u s) wq +
            (q : ℚ) * (q : ℚ) * mass (forkAsym D V u s) wq) := by
  dsimp only
  let wq : ℕ → ℚ := fun x => (w x : ℚ)
  obtain ⟨I, hI, s, hsI, hdich⟩ := exists_optimal_initial_nat_step (by omega : 1 ≤ q) free hne hpos
  have hs_out : s ∈ outN D V u := hI.1.1 hsI
  refine ⟨I, hI, s, hsI, ?_⟩
  rcases hdich with ⟨hIeq, hbwd0⟩ | ⟨hord, _, hfk_card, _, habcz⟩
  · left
    have hrev := reverse_nbhd_excess_bound (by omega : 2 ≤ q) free hceil hu hs_out
    rw [hbwd0] at hrev
    have hm0 : mass ∅ wq = 0 := by simp [mass]
    rw [hm0, mul_zero, add_zero] at hrev
    exact ⟨hIeq, hbwd0, hrev⟩
  · right
    have hfk_ne : (forkSet D V u s).Nonempty := by
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (forkSet D V u s ∩ I).card)
      exact ⟨y, (mem_inter.mp hy).1⟩
    exact ⟨hord, habcz, source_fork_asymmetry_bound (by omega : 2 ≤ q) free hceil hu hs_out hfk_ne⟩

/-! ### Section 4: Telescoped `TerminalTower` Partition & Multi-Level Asymmetry Charge -/

/-- Level-`k` backward set inside `A_k = commonOutPrefix D V x k` relative to `x k`. -/
def towerBwd (D : CH.Digraph) (V : Finset ℕ) (x : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (commonOutPrefix D V x k).filter (fun y => D y (x k) = true)

/-- Level-`k` multi-ancestor fork set inside `A_k = commonOutPrefix D V x k` relative to `x k`. -/
def towerFork (D : CH.Digraph) (V : Finset ℕ) (x : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (commonOutPrefix D V x k).filter (fun y => y ≠ x k ∧ D (x k) y = false ∧ D y (x k) = false)

/-- Out-neighbors of `x k` in `V` missed by at least one level-`k` tower fork partner. -/
def towerForkAsym (D : CH.Digraph) (V : Finset ℕ) (x : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (outN D V (x k)).filter (fun z => ∃ y ∈ towerFork D V x k, D y z = false)

lemma towerBwd_subset_bwdSet {x : ℕ → ℕ} {k i : ℕ} (hi : i < k) :
    towerBwd D V x k ⊆ bwdSet D V (x i) (x k) := by
  intro y hy
  obtain ⟨hyA, hyx⟩ := mem_filter.mp hy
  obtain ⟨hyV, hall⟩ := mem_filter.mp hyA
  exact mem_filter.mpr ⟨mem_outN.mpr ⟨hyV, hall i hi⟩, hyx⟩

lemma towerFork_subset_forkSet {x : ℕ → ℕ} {k i : ℕ} (hi : i < k) :
    towerFork D V x k ⊆ forkSet D V (x i) (x k) := by
  intro y hy
  obtain ⟨hyA, hrest⟩ := mem_filter.mp hy
  obtain ⟨hyV, hall⟩ := mem_filter.mp hyA
  exact mem_filter.mpr ⟨mem_outN.mpr ⟨hyV, hall i hi⟩, hrest⟩

lemma towerForkAsym_subset_forkAsym {x : ℕ → ℕ} {k i : ℕ} (hi : i < k) :
    towerForkAsym D V x k ⊆ forkAsym D V (x i) (x k) := by
  intro z hz
  obtain ⟨hzo, y, hyf, hyz⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hzo, y, towerFork_subset_forkSet hi hyf, hyz⟩

/-- Every cyclic level `1 ≤ k < tow.depth` carries at least `q - 2` tower fork partners inside
`tow.cluster k` (so `towerFork` is unconditionally nonempty for `3 ≤ q`). -/
lemma terminalTower_level_fork_card {q : ℕ} {w : ℕ → ℕ} {x0 : ℕ}
    (tow : TerminalTower q D V w x0) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < tow.depth) :
    q - 2 ≤ (towerFork D V tow.vert k ∩ tow.cluster k).card := by
  have hfk := tow.level_fork k hk1 hkd 0 (by omega)
  have hsub : forkSet D V (tow.vert 0) (tow.vert k) ∩ tow.cluster k ⊆
      towerFork D V tow.vert k ∩ tow.cluster k := by
    intro y hy
    obtain ⟨hyf, hyT⟩ := mem_inter.mp hy
    obtain ⟨_, hrest⟩ := mem_filter.mp hyf
    have hyA : y ∈ commonOutPrefix D V tow.vert k :=
      (tow.cluster_term k hk1 (by omega)).1.1 hyT
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hyA, hrest⟩, hyT⟩
  exact hfk.trans (card_le_card hsub)

lemma terminalTower_level_fork_nonempty {q : ℕ} (hq : 3 ≤ q) {w : ℕ → ℕ} {x0 : ℕ}
    (tow : TerminalTower q D V w x0) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k < tow.depth) :
    (towerFork D V tow.vert k).Nonempty := by
  have hcard := terminalTower_level_fork_card tow hk1 hkd
  obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (towerFork D V tow.vert k ∩ tow.cluster k).card)
  exact ⟨y, (mem_inter.mp hy).1⟩

/-- **Exact 4-way disjoint level decomposition inside `A_k = commonOutPrefix D V tow.vert k` (`2 ≤ q`):**
`mass A_k w' = w' (x k) + mass A_{k+1} w' + mass (towerBwd k) w' + mass (towerFork k) w'`. -/
theorem terminalTower_level_mass {q : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    {w : ℕ → ℕ} {x0 : ℕ} (tow : TerminalTower q D V w x0) (w' : ℕ → ℚ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ tow.depth) :
    mass (commonOutPrefix D V tow.vert k) w' =
      w' (tow.vert k) + mass (commonOutPrefix D V tow.vert (k + 1)) w' +
        mass (towerBwd D V tow.vert k) w' + mass (towerFork D V tow.vert k) w' := by
  let A := commonOutPrefix D V tow.vert k
  let s := tow.vert k
  have hsT : s ∈ tow.cluster k := tow.vert_in_cluster k hk1 hkd
  have hsA : s ∈ A := (tow.cluster_term k hk1 hkd).1.1 hsT
  have hsV : s ∈ V := tow.vert_mem k hkd
  have hno_loop : ¬ D s s = true := loopfree free (by omega) hsV
  have hA1 : commonOutPrefix D V tow.vert (k + 1) = outN D A s :=
    commonOutPrefix_succ D V tow.vert k
  have hpart : A = insert s (outN D A s ∪ (towerBwd D V tow.vert k ∪ towerFork D V tow.vert k)) := by
    ext y
    simp only [mem_insert, mem_union, mem_outN, towerBwd, towerFork, mem_filter]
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
    · rintro (rfl | ⟨hy, _⟩ | ⟨hy, _⟩ | ⟨hy, _⟩)
      · exact hsA
      · exact hy
      · exact hy
      · exact hy
  have hs_not : s ∉ outN D A s ∪ (towerBwd D V tow.vert k ∪ towerFork D V tow.vert k) := by
    simp only [mem_union, mem_outN, towerBwd, towerFork, mem_filter, not_or]
    exact ⟨fun h => hno_loop h.2, fun h => hno_loop h.2, fun h => h.2.1 rfl⟩
  have hd_fb : Disjoint (outN D A s) (towerBwd D V tow.vert k) := by
    rw [disjoint_left]
    intro y hf hb
    have hyV : y ∈ V := (mem_filter.mp (mem_outN.mp hf).1).1
    exact digonfree free hq hsV hyV (mem_outN.mp hf).2 (mem_filter.mp hb).2
  have hd_ff : Disjoint (outN D A s) (towerFork D V tow.vert k) := by
    rw [disjoint_left]
    intro y hf hk_f
    exact Bool.noConfusion ((mem_outN.mp hf).2.symm.trans (mem_filter.mp hk_f).2.2.1)
  have hd_bf : Disjoint (towerBwd D V tow.vert k) (towerFork D V tow.vert k) := by
    rw [disjoint_left]
    intro y hb hf
    exact Bool.noConfusion ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hf).2.2.2)
  have hd_f_bf : Disjoint (outN D A s) (towerBwd D V tow.vert k ∪ towerFork D V tow.vert k) :=
    disjoint_union_right.mpr ⟨hd_fb, hd_ff⟩
  rw [hA1]
  change ∑ y ∈ A, w' y =
    w' s + (∑ y ∈ outN D A s, w' y) + (∑ y ∈ towerBwd D V tow.vert k, w' y) +
      (∑ y ∈ towerFork D V tow.vert k, w' y)
  conv_lhs => rw [hpart]
  rw [sum_insert hs_not, sum_union hd_f_bf, sum_union hd_bf]
  ring

/-- **Exact telescoped partition of `N⁺(x0)` across the entire `TerminalTower` (`2 ≤ q`):**
summing `terminalTower_level_mass` from `k = 1` to `tow.depth` cancels every intermediate
`A_{k+1}` (`fwdSet`) term cleanly against `A_{d+1} = ∅`, leaving:
`mass (outN D V x0) w' = ∑_{k=1..d} w' (x k) + ∑_{k=1..d} mass (towerBwd k) w' + ∑_{k=1..d} mass (towerFork k) w'`. -/
theorem terminalTower_outN_partition {q : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    {w : ℕ → ℕ} {x0 : ℕ} (tow : TerminalTower q D V w x0) (w' : ℕ → ℚ) :
    mass (outN D V x0) w' =
      (∑ k ∈ Icc 1 tow.depth, w' (tow.vert k)) +
      (∑ k ∈ Icc 1 tow.depth, mass (towerBwd D V tow.vert k) w') +
      (∑ k ∈ Icc 1 tow.depth, mass (towerFork D V tow.vert k) w') := by
  have htel : ∀ m ≤ tow.depth,
      mass (commonOutPrefix D V tow.vert 1) w' =
        mass (commonOutPrefix D V tow.vert (m + 1)) w' +
          (∑ k ∈ Icc 1 m, w' (tow.vert k)) +
          (∑ k ∈ Icc 1 m, mass (towerBwd D V tow.vert k) w') +
          (∑ k ∈ Icc 1 m, mass (towerFork D V tow.vert k) w') := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hih := ih (by omega)
      have hstep := terminalTower_level_mass hq free tow w' (k := m + 1) (by omega) hm
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      have hnot : m + 1 ∉ Icc 1 m := by simp
      rw [hIcc, sum_insert hnot, sum_insert hnot, sum_insert hnot]
      linarith
  have hfull := htel tow.depth le_rfl
  have h1 : commonOutPrefix D V tow.vert 1 = outN D V x0 := by
    rw [commonOutPrefix_one, tow.root_eq]
  have hempty : mass (commonOutPrefix D V tow.vert (tow.depth + 1)) w' = 0 := by
    rw [tow.term_empty]; simp [mass]
  rw [h1, hempty] at hfull
  linarith

/-- **Level-`k` tower fork asymmetry charge:**
at any level `1 ≤ k ≤ tow.depth` with nonempty `towerFork`, contracting `{x k} ∪ towerFork k`
under `HasCommonExitCeiling` eliminates `towerFork` in favor of `towerForkAsym` minus the row
excess `row_q (x k) - W`. -/
theorem terminalTower_level_asymmetry_charge {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q)
    {w : ℕ → ℕ} {x0 : ℕ} (tow : TerminalTower q D V w x0)
    {w' : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w')
    {k : ℕ} (hkd : k ≤ tow.depth)
    (hne : (towerFork D V tow.vert k).Nonempty) :
    (row q D V w' (tow.vert k) - mass V w') + mass (towerFork D V tow.vert k) w' ≤
      (q : ℚ) * mass (towerForkAsym D V tow.vert k) w' := by
  classical
  let s := tow.vert k
  let F := towerFork D V tow.vert k
  let M : Finset ℕ := insert s F
  let P : Finset ℕ := (outN D V s).filter (fun z => ∀ y ∈ F, D y z = true)
  have hsV : s ∈ V := tow.vert_mem k hkd
  have hFV : F ⊆ V := (filter_subset _ _).trans (filter_subset _ _)
  have hMV : M ⊆ V := insert_subset hsV hFV
  have hs_notF : s ∉ F := by
    intro hsF; exact (mem_filter.mp hsF).2.1 rfl
  have hM2 : 2 ≤ M.card := by
    change 2 ≤ (insert s F).card
    rw [card_insert_of_notMem hs_notF]
    have hFpos : 0 < F.card := card_pos.mpr hne
    omega
  have hPout : P ⊆ V \ M := by
    intro z hz
    obtain ⟨hzo, _⟩ := mem_filter.mp hz
    obtain ⟨hzV, hsz⟩ := mem_outN.mp hzo
    refine mem_sdiff.mpr ⟨hzV, ?_⟩
    intro hzM
    rcases mem_insert.mp hzM with rfl | hzF
    · exact loopfree free hq hsV hsz
    · exact Bool.noConfusion (hsz.symm.trans (mem_filter.mp hzF).2.2.1)
  have hcommon : ∀ m ∈ M, ∀ z ∈ P, D m z = true := by
    intro m hm z hz
    obtain ⟨hzo, hall⟩ := mem_filter.mp hz
    rcases mem_insert.mp hm with rfl | hmF
    · exact (mem_outN.mp hzo).2
    · exact hall m hmF
  have hcap := hceil M hMV hM2 P hPout hcommon
  have hmassM : mass M w' = w' s + mass F w' := by
    unfold mass; exact sum_insert hs_notF
  have hsplit : mass (outN D V s) w' = mass P w' + mass (towerForkAsym D V tow.vert k) w' := by
    have hunion : outN D V s = P ∪ towerForkAsym D V tow.vert k := by
      ext z
      simp only [P, towerForkAsym, mem_union, mem_filter]
      constructor
      · intro hzo
        by_cases hall : ∀ y ∈ F, D y z = true
        · exact Or.inl ⟨hzo, hall⟩
        · push Not at hall
          obtain ⟨y, hyF, hyz⟩ := hall
          exact Or.inr ⟨hzo, y, hyF, Bool.eq_false_iff.mpr hyz⟩
      · rintro (⟨hzo, _⟩ | ⟨hzo, _⟩) <;> exact hzo
    have hdisj : Disjoint P (towerForkAsym D V tow.vert k) := by
      rw [disjoint_left]
      intro z hzP hzA
      obtain ⟨_, hall⟩ := mem_filter.mp hzP
      obtain ⟨_, y, hyF, hyz⟩ := mem_filter.mp hzA
      exact Bool.noConfusion ((hall y hyF).symm.trans hyz)
    unfold mass
    rw [hunion, sum_union hdisj]
  have hrow : row q D V w' s = w' s + (q : ℚ) * mass (outN D V s) w' := by
    rw [row, outW_eq_mass]
  rw [hmassM] at hcap
  rw [hrow, hsplit]
  linarith

/-- **Full telescoped `TerminalTower` asymmetry inequality (`2 ≤ q`):**
combines `terminalTower_outN_partition` (zero `fwdSet`!) with `terminalTower_level_asymmetry_charge`
at every level `k ∈ Icc 1 tow.depth` where `towerFork k` is nonempty (guaranteed for every cyclic
level `1 ≤ k < tow.depth` whenever `3 ≤ q`). -/
theorem terminalTower_total_asymmetry_bound {q : ℕ} (hq : 2 ≤ q) (free : QFree D V q)
    {w : ℕ → ℕ} {x0 : ℕ} (tow : TerminalTower q D V w x0)
    {w' : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w') :
    let Kne := (Icc 1 tow.depth).filter (fun k => (towerFork D V tow.vert k).Nonempty)
    (row q D V w' x0 - mass V w') +
      (q : ℚ) * (∑ k ∈ Kne, (row q D V w' (tow.vert k) - mass V w')) + mass V w' ≤
      w' x0 +
      (q : ℚ) * (∑ k ∈ Icc 1 tow.depth, w' (tow.vert k)) +
      (q : ℚ) * (∑ k ∈ Icc 1 tow.depth, mass (towerBwd D V tow.vert k) w') +
      (q : ℚ) * (q : ℚ) * (∑ k ∈ Icc 1 tow.depth, mass (towerForkAsym D V tow.vert k) w') := by
  classical
  dsimp only
  let Kne := (Icc 1 tow.depth).filter (fun k => (towerFork D V tow.vert k).Nonempty)
  have hpart := terminalTower_outN_partition hq free tow w'
  have hrow0 : row q D V w' x0 = w' x0 + (q : ℚ) * mass (outN D V x0) w' := by
    rw [row, outW_eq_mass]
  have hsum_F :
      ∑ k ∈ Icc 1 tow.depth, mass (towerFork D V tow.vert k) w' =
        ∑ k ∈ Kne, mass (towerFork D V tow.vert k) w' := by
    symm
    refine sum_subset (filter_subset _ _) (fun k hk hkn => ?_)
    have hnot : ¬ (towerFork D V tow.vert k).Nonempty := fun hne =>
      hkn (mem_filter.mpr ⟨hk, hne⟩)
    rw [not_nonempty_iff_eq_empty.mp hnot]
    simp [mass]
  have hsum_A :
      ∑ k ∈ Kne, mass (towerForkAsym D V tow.vert k) w' =
        ∑ k ∈ Icc 1 tow.depth, mass (towerForkAsym D V tow.vert k) w' := by
    refine sum_subset (filter_subset _ _) (fun k hk hkn => ?_)
    have hnot : ¬ (towerFork D V tow.vert k).Nonempty := fun hne =>
      hkn (mem_filter.mpr ⟨hk, hne⟩)
    have hfe : towerFork D V tow.vert k = ∅ := not_nonempty_iff_eq_empty.mp hnot
    have hae : towerForkAsym D V tow.vert k = ∅ := by
      ext z; simp [towerForkAsym, hfe]
    rw [hae]; simp [mass]
  have hsum_charge :
      (∑ k ∈ Kne, (row q D V w' (tow.vert k) - mass V w')) +
        (∑ k ∈ Kne, mass (towerFork D V tow.vert k) w') ≤
      (q : ℚ) * (∑ k ∈ Kne, mass (towerForkAsym D V tow.vert k) w') := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum (fun k hk => ?_)
    obtain ⟨hkI, hne⟩ := mem_filter.mp hk
    obtain ⟨_, hkd⟩ := mem_Icc.mp hkI
    exact terminalTower_level_asymmetry_charge (by omega : 1 ≤ q) free tow hceil hkd hne
  have hqnn : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
  have hqmul :
      (q : ℚ) * ((∑ k ∈ Kne, (row q D V w' (tow.vert k) - mass V w')) +
          (∑ k ∈ Kne, mass (towerFork D V tow.vert k) w')) ≤
      (q : ℚ) * ((q : ℚ) * (∑ k ∈ Kne, mass (towerForkAsym D V tow.vert k) w')) :=
    mul_le_mul_of_nonneg_left hsum_charge hqnn
  rw [hsum_A] at hqmul
  rw [hsum_F] at hpart
  rw [hrow0, hpart]
  linarith

/-- **Unconditional cyclic-level corollary (`3 ≤ q`):**
when every tower vertex satisfies `mass V w' ≤ row_q (x k)` (as in any `ShortestCycleWeights.Model`
or any equalized weighting in `Capstone.lean`), the LHS excess bonus explicitly covers every cyclic
level `k ∈ Icc 1 (tow.depth - 1)`. -/
theorem terminalTower_total_asymmetry_bound_cyclic {q : ℕ} (hq : 3 ≤ q) (free : QFree D V q)
    {w : ℕ → ℕ} {x0 : ℕ} (tow : TerminalTower q D V w x0)
    {w' : ℕ → ℚ} (hceil : HasCommonExitCeiling q D V w')
    (hex : ∀ k ∈ Icc 1 tow.depth, mass V w' ≤ row q D V w' (tow.vert k)) :
    (row q D V w' x0 - mass V w') +
      (q : ℚ) * (∑ k ∈ Icc 1 (tow.depth - 1), (row q D V w' (tow.vert k) - mass V w')) + mass V w' ≤
      w' x0 +
      (q : ℚ) * (∑ k ∈ Icc 1 tow.depth, w' (tow.vert k)) +
      (q : ℚ) * (∑ k ∈ Icc 1 tow.depth, mass (towerBwd D V tow.vert k) w') +
      (q : ℚ) * (q : ℚ) * (∑ k ∈ Icc 1 tow.depth, mass (towerForkAsym D V tow.vert k) w') := by
  classical
  have hbase := terminalTower_total_asymmetry_bound (by omega : 2 ≤ q) free tow hceil
  dsimp only at hbase
  let Kne := (Icc 1 tow.depth).filter (fun k => (towerFork D V tow.vert k).Nonempty)
  have hsub : Icc 1 (tow.depth - 1) ⊆ Kne := by
    intro k hk
    obtain ⟨hk1, hkd⟩ := mem_Icc.mp hk
    have hlt : k < tow.depth := by have := tow.depth_pos; omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, by omega⟩,
      terminalTower_level_fork_nonempty hq tow hk1 hlt⟩
  have hsum_le :
      ∑ k ∈ Icc 1 (tow.depth - 1), (row q D V w' (tow.vert k) - mass V w') ≤
        ∑ k ∈ Kne, (row q D V w' (tow.vert k) - mass V w') :=
    sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => by
      have hge := hex k (mem_filter.mp hk).1
      linarith)
  have hqmul :
      (q : ℚ) * (∑ k ∈ Icc 1 (tow.depth - 1), (row q D V w' (tow.vert k) - mass V w')) ≤
        (q : ℚ) * (∑ k ∈ Kne, (row q D V w' (tow.vert k) - mass V w')) :=
    mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg q)
  linarith

end LeanCH.BR.RecursiveClusterTower

/-- info: 'LeanCH.BR.RecursiveClusterTower.strongly_connected_nonadj_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.strongly_connected_nonadj_card

/-- info: 'LeanCH.BR.RecursiveClusterTower.cyclic_terminalCluster_forkSet_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.cyclic_terminalCluster_forkSet_card

/-- info: 'LeanCH.BR.RecursiveClusterTower.cyclic_terminalCluster_forkSet_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.cyclic_terminalCluster_forkSet_nonempty

/-- info: 'LeanCH.BR.RecursiveClusterTower.model_terminal_cluster_walk_bridge_forced_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.model_terminal_cluster_walk_bridge_forced_fork

/-- info: 'LeanCH.BR.RecursiveClusterTower.exists_terminalTower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.exists_terminalTower

/-- info: 'LeanCH.BR.RecursiveClusterTower.terminalTower_clique_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.terminalTower_clique_ceiling

/-- info: 'LeanCH.BR.RecursiveClusterTower.model_exists_terminalTower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.model_exists_terminalTower

/-- info: 'LeanCH.BR.RecursiveClusterTower.exists_optimal_initial_nat_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.exists_optimal_initial_nat_step

/-- info: 'LeanCH.BR.RecursiveClusterTower.initialCluster_source_or_asymmetry_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.initialCluster_source_or_asymmetry_bound

/-- info: 'LeanCH.BR.RecursiveClusterTower.terminalTower_outN_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.terminalTower_outN_partition

/-- info: 'LeanCH.BR.RecursiveClusterTower.terminalTower_level_asymmetry_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.terminalTower_level_asymmetry_charge

/-- info: 'LeanCH.BR.RecursiveClusterTower.terminalTower_total_asymmetry_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.terminalTower_total_asymmetry_bound

/-- info: 'LeanCH.BR.RecursiveClusterTower.terminalTower_total_asymmetry_bound_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RecursiveClusterTower.terminalTower_total_asymmetry_bound_cyclic
