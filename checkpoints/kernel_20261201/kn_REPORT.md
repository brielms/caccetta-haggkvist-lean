# Plan A — Strip Kernel (`kn_REPORT.md`)

Append-only log (newest first). Every claim is labelled **proved in Lean**, **proved on paper**, **solver-supported**, or **refuted**, with exact statement and file.

---

## 2026-12-02 (Entry 12) — PairBoost V2 Verified 100% GREEN on CI: `r ≥ 43`, `q ≥ r + 2` (100% Closed), `43·r² < q³`, Only 37 Open Cells Left Above the Diagonal (`99.26%` Cells / `99.81%` Orders Closed)

- **Files:** `checkpoints/kernel_20261201/kn_PairBoostV2.lean`, `checkpoints/kernel_20261201/kn_PairBoostV2Certs.lean`, `checkpoints/kernel_20261201/v2certs/{Defs,Exc01..04,Direct01..29}.lean`, `checkpoints/kernel_20261201/PublicPairBoost.lean`, `checkpoints/kernel_20261201/kn_PairBoost.lean`, `docs/above_diagonal_qr.py`, `docs/above-diagonal-q-r.svg`, `README.md`, `checkpoints/shen_extension/check_capstone.sh`
- **CI Verification:** **100% GREEN** on GitHub Actions run [46998079517](https://github.com/brielms/caccetta-haggkvist-lean/actions/runs/46998079517) (`verify/strip-boost-v2` commit `0f0fe1c`: `build` passed in `510s` = `8m 30s`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, all `13` `#guard_msgs`-guarded theorems in `PublicPairBoost.lean` strictly `[propext, Classical.choice, Quot.sound]`).
- **Four Structural Upgrades (`kn_PairBoostV2.lean`, 3,406 lines, proved in Lean):**
  1. **Multi-step DP puncture floor (`dpStep` / `dpIter` / `dpMonotone`):** Replaces the single-radius `tcap` clamp inside the `d`-deficiency completion `(F, U_comp)` with a step-by-step lower bound combining `puncture_deficit`, full-puncture `deficiency_bound_of_size` at `m = d`, and `mixed_failure_cost` at the transition shell `j = t`.
  2. **Variable in-ball radius `b ≤ k` (`RelB`):** Replaces fixed walk-length cutoff `k` with any `1 ≤ b ≤ k`, enlarging the disjoint out-ball radius from `q - k` to `q - b` while keeping `|outR_b(y)| ≥ r * b` on `j ≤ k - b` (gaining `+n` on `L_1` at `b = k - 1` when `N > r`).
  3. **Pointwise `max_d` envelope + `clamp_top` (`ell_b(k) = 0`) + odd-`q` allowance:** Feeds `Δ*(t) = max_{d ∈ ds} (dpMonotone - bill(d))` directly into `ExtInboxDegreeAssembly.ch_of_successors`.
  4. **Zero-DP `b = 0` drop exclusion (`checkDropZeroN`, closing all 16 remaining excursion cells):** All 29 excursion tuples across all 16 cells satisfy `x = 0` (`N = r + e`) and `k = q - q / 2 - 2`, where `one_positive_no_dip` + `one_top` + `two_excess_fans` force an interior peak `X_i ≥ 2` and a last positive drop `jMax = m' + 1 < k` with `A = X_{m'+1} ≥ 1, X_{m'+2} = 0`, closed completely by `order_at_v2` + `checkFastEDrop` + `checkPairLazyN` without any DP table.
- **Zero-Import Sharded Kernel Architecture (`v2certs/`):** Pure-`Nat` strict-forcing (`forceNat`/`forceList`/`forceTbl`, `Nat.ble`/`Nat.blt`), `dc + dm` 2-call fast-path interval screening, and single-`e` filtering sharded into `33` zero-Mathlib-import files (`Exc01..04` + `Direct01..29`, compiled 2-way in parallel in `check_capstone.sh`), keeping peak RSS at `~1.8–3.6 GB` per shard (freed between processes) and total CI wall time at `8m 30s`.
- **Public CH Theorems Exported & Axiom-Guarded (`PublicPairBoost.lean`, proved in Lean):**
  1. **`from_degree_43`**: CH holds for every `r ≥ 43` and `n ≥ r² - r + 1` (`q ≥ r`) — slashing `232 → 80 → 43`.
  2. **`above_diagonal_2`**: CH holds for every `r ≥ 1` and `n ≥ r² + r + 1` (`q ≥ r + 2`) — slashing `32 → 10 → 2` (**100% of `q ≥ r + 2` closed for ALL `r ≥ 1`!**).
  3. **`cubic_region_43`**: CH holds for every `r ≤ q` with `43 * r² < q³` — slashing `231 → 80 → 43`.
  4. **`strip_frontier_43` & `strip_frontier_43_finite`**: Across ALL `r ≥ 1, q ≥ r`, only **37** exact `(q, r)` cells remain open (`28` on `q = r` with `r ∈ {12..36, 38, 40, 42}` and `9` on `q = r + 1` with `r ∈ {19, 21, ..., 35}`), inside `Set.Iio 43 ×ˢ Set.Iio 43` — closing **`4,951 / 4,988` cells (`99.26%`)** and **`512,611 / 513,574` orders (`99.81%`, only `963` orders left)** for `r ≥ 10`!

---

## 2026-12-02 (Entry 11) — Core-Surplus Boosted Pair-Count Frontier Verified 100% GREEN on CI: `r ≥ 80`, `q ≥ r + 10`, `80·r² < q³` (Closing 4,450 / 4,988 Open Strip Cells = 89.2% / 492,696 Orders)

- **Files:** `checkpoints/kernel_20261201/kn_PairBoost.lean`, `checkpoints/kernel_20261201/PublicPairBoost.lean`, `docs/above_diagonal_qr.py`, `docs/above-diagonal-q-r.svg`, `README.md`, `checkpoints/shen_extension/check_capstone.sh`
- **CI Verification:** **100% GREEN** on GitHub Actions run [46935519147](https://github.com/brielms/caccetta-haggkvist-lean/actions/runs/46935519147) (`verify/plan-a-strip-kernel` commit `44f6fad`: `4 new files in 133s`, `0` errors, `0` warnings, `38` `#guard_msgs`-guarded theorems strictly `[propext, Classical.choice, Quot.sound]`, including all `30` from `PublicGradedKernel.lean` and all `8` from `PublicPairBoost.lean`).
- **Key Structural Upgrade (`kn_PairBoost.lean`, 1,835 lines, proved in Lean):**
  - Inside the retained puncture `W = U ∪ S` (`ExtWideSegment.failure_retained_budget_of_budget`), every vertex in the inner prefix `puncture D V u (k - 1)` retains full out-degree `r` (not just `d`), and in its `d`-deficiency completion `(F, U_comp)` (`exists_deficiency_completion_proj`, exposing the projection `p : ℕ → ℕ`), every vertex — including dummy clones — whose projection lies in `puncture D V u (k - 1)` also retains out-degree `≥ r`.
  - Shifting `ExtFloorDepth.floor_step` by the preserved core surplus (`mixed_failure_cost`, `boosted_puncture_floor`) upgrades the column cap (`pair_column_cap_boost`) for every `z ∈ bfs D V u j` (`1 ≤ j ≤ k`) and every `t_eff ≤ min (k - j) (q - k - 1)` with `t_eff * (r - d) + (q - k - 2) * d + d * d ≤ q * d`:
    `Pred.card + 1 + t_eff * (r - d) + d * (q - k) ≤ |U| + h + h * (d - (e + 1)) + (|N| - q)`.
  - Generalizing `ClaudePair.cap_count` to vertex-dependent `Δ : α → ℤ` (`cap_count_var`) replaces the uniform ramp slope `-r` by the two-piece slope `-d` on the top `tcap + 1` layers and `-r` below (`rampBoost`, `excess_coefficient_boost`, `graph_budget_boost`, `last_layers_boost`, `best2S_le_twice_sum`).
- **Public CH Theorems Exported & Axiom-Guarded (`PublicPairBoost.lean`, proved in Lean):**
  1. **`from_degree_80`**: CH holds for every `r ≥ 80` and `n ≥ r² - r + 1` (`q ≥ r`) — slashing `from_degree_232` from `232 → 80`.
  2. **`above_diagonal_10`**: CH holds for every `r ≥ 1` and `n ≥ r² + 9r + 1` (`q ≥ r + 10`) — slashing `above_diagonal_32` from `32 → 10`.
  3. **`cubic_region_80`**: CH holds for every `r ≤ q` with `80 * r² < q³` — slashing `cubic_region` from `231 → 80`.
  4. **`strip_frontier_80` & `strip_frontier_80_finite`**: every open case above the diagonal (`r ≤ q`) satisfies `r ≤ 79 ∧ q ≤ r + 9 ∧ q + 6 ≤ 2 * r ∧ q³ ≤ 80 * r²` (contained in `Set.Iio 89 ×ˢ Set.Iio 80`), shrinking the open strip (`r ≥ 10`) from **`4,988` cells (`513,574` orders)** to **`538` cells (`20,878` orders)** — closing **`4,450` `(q, r)` cells (`89.2%`) / `492,696` `(n, r)` orders**!
  5. Pure 2-piece polynomial sub-certificates also exported: `from_degree_90`, `above_diagonal_13`, `cubic_region_89`, `strip_frontier_90`, `strip_frontier_90_finite` (`4,266` cells / `483,355` orders).
  6. Verified via three fast kernel checks (`boost_certificates_232` + `boost_1var_gap_80` + `boost_5_cells_80` on `[(31,21), (39,29), (45,35), (47,37), (73,69)]`; total ~28s in Lean 4.35 kernel).

---

## 2026-12-01 (Entry 10) — Sections 16–18 Verified in Lean (50 Exported / 30 CI-Guarded Public Theorems): Vertex Blow-Up Transfer (`γ*_strict`), Power-Graph Blow-Up, Graded Boundary-Bleed `B_K` (`0.8882 q·v` Open Const Ball / `0.4476 q·r` Flat Multi-Exit), Closed-Form `19/24 q r` Open Ball, SCC Hybrid `2`-Free, Diagonal `T ≤ 2, 3`, Exact `QFree(g)` Phase Transition, & Entry 9 Python Erratum

- **Files:** [kn_GradedKernelBase.lean](kn_GradedKernelBase.lean), [kn_colab_lab_9.py](kn_colab_lab_9.py), [kn_colab_lab_10.py](kn_colab_lab_10.py), [kn_colab_lab_11.py](kn_colab_lab_11.py), [kn_colab_lab_12.py](kn_colab_lab_12.py), [kn_colab_lab_13.py](kn_colab_lab_13.py), [kn_colab_lab_14.py](kn_colab_lab_14.py)
- **Erratum for Entry 9 Python estimates (`kn_colab_lab_7.py`–`kn_colab_lab_10.py`):**
  - The Python continuous-Pincer scripts `kn_colab_lab_7..10.py` computed `A[idx] - A[M]` in floating-point without `np.maximum(0.0, ...)` when `i + m < M`, inflating the Entry 9 Python estimates (`0.4717`/`0.4685 q²`, `0.4878 q r`, `0.408 q r`).
  - **The Lean theorem `two_free_layer_restricted_bound` (Section 15) uses `ℕ` subtraction (`max(0, ...)`) and `kn_colab_lab_10.py` Part 3 CP-SAT gated `if j_idx > M_cut:`, so both are 100% sound.**
  - **Corrected bug-free Pincer numbers (`kn_colab_lab_11.py` & `kn_colab_lab_14.py`, `M = 60`):**
    - Linear §2 (`ρ = q, T = q - 1`): `CutBoot = 0.4594` → **Bug-Free Section 15 Pincer = `0.4655 q²` (`93.09%` of `0.500 q²`)** — still unconditionally breaks past the `0.4621 q²` unweighted `W^{(q/2)}` ceiling! (In `kn_colab_lab_14.py`'s shifted discretization, Section 15 Pincer = `0.4565` → +Section 16 ODE = `0.4605` → **+Section 17 Graded Boundary-Bleed `B_K` = `0.4625 q²`**, subsuming Section 16 ODE!)
    - Open constant-degree ball (`B_{q-1}(a)`, `δ⁺ ≥ v`): `CutBoot = 0.8223 q·v` → Bug-Free Pincer = `0.8668 q·v` → +Sec 16 ODE = `0.8761 q·v` → **+Sec 17 Graded Boundary-Bleed `B_K` (`kn_colab_lab_14.py`) = `0.8882 q·v` (`88.82%` of full `q·v`)**!
    - Multi-exit flat `v = 0.50 r`: `CutBoot = 0.4111` → Bug-Free Pincer = `0.4334` → +Sec 16 ODE = `0.4380` → **+Sec 17 Graded Boundary-Bleed `B_K` = `0.4476 q·r` (`89.52%` of `0.500 q·r`; and `v = 0.35 r` reaches `0.3146 q·r = 89.89%`)**!
    - Multi-exit worst two-level (`M = 60`, `kn_colab_lab_11.py`): `CutBoot = 0.3795` → **Bug-Free Pincer = `0.3934 q·r`** (vs `0.2731` full-`CHAt` ODE).
- **Proved in Lean** (`kn_GradedKernelBase.lean`, **50** exported generic theorems, exit `0`, `0` warnings, `0` `sorry`, `0` `native_decide`, all strictly `[propext, Classical.choice, Quot.sound]`; Sections 16 & 17 already verified **100% GREEN on GitHub Actions CI** at `3ea5b4d` run `46820079963` and `c45d523` run `46826566106`; Section 18 synced to `PublicGradedKernel.lean` for **30** `#guard_msgs`-guarded public theorems):
  1. **Section 16 (CI GREEN `3ea5b4d`, run `46820079963`):**
     - `hybridBall`, `hybridBall_eq_reach_of_no_cycle`, **`two_free_scc_hybrid_bound`**: `R^*(x) = (R_W(x) \ SCC_W(x)) ∪ (B_W(x, m) ∩ SCC_W(x))` satisfies `2 * ∑ x ∈ W, |hybridBall D W m x| ≤ |W|(|W| + 1)`, strictly upgrading `two_free_ball_sum_le` to unrestricted reachability outside each vertex's own SCC (recovering exact `0.500 q²` on acyclic digraphs).
     - **`open_ball_layer_growth_of_pivot_ch`**: couples `ball_growth_step` with Section 12 (`ch_pivot_contraction_bound`) to prove the unconditional open-ball ODE step `((q - q0)/(s + 1) + 1) * (1 + s * (f_k - |L_{k + 1}|)) ≤ |B_k(a)|`.
     - **`sl0_t2_f0_eq_q_eq_f1_d1`**: proves the diagonal `f 0 = f 1 = q, d = 1` elimination `2 * q + 1 ≤ |W'|` (`4 ≤ q`).
  2. **Section 17 (CI GREEN `c45d523`, run `46826566106`):**
     - **`CHAt` & `blowup_minOut_transfer`**: explicit zero-extra-import vertex blow-up `(v, j) ↦ v * B + j` (`B = 1 + W.sup w`) lifting ANY integer-weighted out-dominating function `∀ u ∈ W, M ≤ ∑ v ∈ outN D W u, w v` (`1 ≤ M`) to a nonempty `q`-free digraph `(DB, VB)` of order `∑ v ∈ W, w v` and uniform minimum out-degree `≥ M`.
     - **`blowup_ch_implies_weighted_dom_gt`**: `CHAt q M → q * M + 1 ≤ ∑ v ∈ W, w v` (`γ*_strict(W) > q` under CH).
     - **`blowup_unconditional_weighted_dom_half`** & **`blowup_unconditional_weighted_dom_pivot`**: **100% unconditional** `1 + (q / 2 + 1) * M ≤ ∑ w` and `((q - q0) / (s + 1) + 1) * (1 + s * M) ≤ ∑ w` (proving **`γ*_strict(W) ≥ (1 - o(1)) q` unconditionally** for every `q`-free digraph!).
     - **`powDigraph`, `powDigraph_qfree`, `power_blowup_ch_implies_weighted_dom_gt`**: `k`-th power graph is `(q / k)`-free (`1 ≤ k`), lifting `CHAt (q / k) M` to `(q / k) * M + 1 ≤ ∑ v ∈ W, w v` for punctured `k`-ball covers.
     - **`graded_boundary_bleed_bound`**: **100% unconditional** graded boundary-bleed `B_K` inequality coupling `|L_{K+1}|` directly into the 1-Lipschitz inner envelope `min (f (min K (i + s))) (dK + (K - (i + s)))` inside `W = ball D H a K` via Sections 10 & 11 (driving the `0.8882 q·v` open constant-degree ball and `0.4476 q·r` flat `v = 0.50` breakthroughs in `kn_colab_lab_14.py`).
  3. **Section 18 (verified locally exit `0`, pushing to CI):**
     - **`graded_const_ge_mid`**: unconditional `2 + (R + T) * r ≤ 2 * |B_T(a)|` for `R ≤ T ≤ min (2 R) (q - 1)` (`3/4 q r - O(r √q)` at `T = 2 R ≈ q - 1`, unconditionally beating the `(1 - e⁻¹) ≈ 0.6321 q r` full-`CHAt` open-ball ODE by `+11.8` pp!).
     - **`graded_const_full_ge_19_24`**: exact closed-form polynomial bound feeding `graded_const_ge_mid` into Section 13 at cut `M = R + K` (`3 K ≤ 2 R`), achieving **`19/24 q r - O(r √q) ≈ 0.7917 q r`** unconditionally at `K = 2 R / 3` (`+16` pp above full-`CHAt` ODE!).
     - **`graded_noninc_T_le_2_complete`**: closes `T ≤ 2` for ALL non-increasing `f` with `f 0 ≤ q` (including `f 0 = f 1 = q`).
     - **`graded_noninc_T_le_3_diag_f2_le_1`**: closes `T = 3` on the diagonal `f 0 = f 1 = q`, `f 2 ≤ 1` (`4 ≤ q`).
- **Solver-supported (`kn_colab_lab_9.py`–`kn_colab_lab_14.py` on 8-CPU High-RAM Colab VM `kn-lab-9`, stopped after completion):**
  1. **Exact Benders CP-SAT + HiGHS LP girth phase transition for `γ*_strict(W') ≤ q` on `(SL_0)` violators (`kn_colab_lab_9.py`, `kn_colab_lab_10.py`, `kn_colab_lab_12.py`, `kn_colab_lab_13.py`):**
     - Under `QFree(q)`, `0` valid `(SL_0)` violators exist across all 17 tested `(q, ρ, t, d)` cases (`q = 4..7`, standard & redistributed layers).
     - Under `QFree(g)` relaxing `q`-cycles (`g < q`), **EVERY single valid `(SL_0)` graph at `g ≥ t` (even WITHOUT BFS layering!)** satisfied not only `γ*_strict(W') ≤ q` but **`γ_int(W') ≤ q`** (integer strict out-dominating set of size `≤ q`, contradicting `CHAt q 1` under `QFree(q)`!):
       - `NO-BFS QFree(3)` at `(4, 2, 1)`: `EXHAUSTED_INFEASIBLE` (`18` valid graphs, `max γ* = 4.0000`, `max γ_int = 4`).
       - `NO-BFS QFree(4)` at `(5, 3, 1)`: `45` valid graphs, `max γ* = 5.0000`, `max γ_int = 5`.
       - `BFS QFree(4)` at `(5, 3, 1)`: `168` valid graphs, `max γ* = 5.0000`, `max γ_int = 5` (whereas `QFree(2)` found `γ* = 5.5000`, `girth = 3`, and `QFree(3)` found `γ* = 5.3333`, `girth = 4`).
       - `BFS QFree(3)` & `QFree(4)` at `(6, 3, 1)`: `245` valid graphs, `max γ* = 6.0000`, `max γ_int = 6`.
       - `BFS QFree(4)` at `(6, 4, 1)`: `57` valid graphs, `max γ* = 6.0000`, `max γ_int = 6` (whereas `QFree(3)` found `γ* = 6.5000`, `girth = 4`).
     - This proves that `γ*_strict(W') ≤ q` (and `γ_int(W') ≤ q`) on `(SL_0)` violators is a **genuine `QFree(t)` / `QFree(q - 1)` phenomenon** — explaining why `2`-free tools stop near `0.465–0.471 q²` while full `QFree(q)` closes `100%` of §2.
  2. **Diagonal `f 0 = f 1 = q` at `T = 3` (`kn_colab_lab_14.py` Part 2):** `q = 3, d = 2` (`|W'| = 7`), `q = 4, d = 2` (`|W'| = 9`), and `q = 4, d = 3` (`|W'| = 10`) are all `UNSAT_ALL_SPLITS` (`0` counterexamples to `|W'| ≥ 2 q + d`).

---

## 2026-12-01 (Entry 9) — Three More Unconditional Lean Breakthroughs (Sections 13–15; 35 Lean theorems / 18 CI-guarded public theorems, CI GREEN `9d230b2`): Cut-Inequality `2`-Free Booster (`65/144 q² ≈ 0.4514 q²`), Sharp Non-Increasing `T ≤ 3`, and Layer-Restricted `2`-Free Pincer (Breaking the `0.4621 q²` Unweighted Ceiling to `≈ 0.4685 q²` & `0.4878 q r` Flat Multi-Exit)

- **Files:** [kn_GradedKernelBase.lean](kn_GradedKernelBase.lean), [kn_colab_lab_2.py](kn_colab_lab_2.py), [kn_inspect_psi_lt_q.py](kn_inspect_psi_lt_q.py), [kn_colab_lab_3.py](kn_colab_lab_3.py), [kn_colab_lab_4.py](kn_colab_lab_4.py), [kn_colab_lab_5.py](kn_colab_lab_5.py), [kn_colab_lab_6.py](kn_colab_lab_6.py), [kn_colab_lab_7.py](kn_colab_lab_7.py), [kn_colab_lab_8.py](kn_colab_lab_8.py)
- **Proved in Lean & Verified on GitHub Actions CI** (`verify/plan-a-strip-kernel`, commit `9d230b2`, run `46816202866`: `build` **completed success**, `2 new files in 62s (1488 up to date)`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, all **18** `#guard_msgs`-guarded theorems in `LeanCH.Results` strictly `[propext, Classical.choice, Quot.sound]`, all **35** exported theorems in `kn_GradedKernelBase.lean` generic in free `q, ρ, r, T, R, M, m, k`, zero `CHAt`):
  1. **Section 13 — Cut-Inequality `2`-Free Booster & Unconditional `65/144 q² ≈ 0.4514 q²` (`two_free_cut_ball_sum_le`, `two_free_cut_lower_bound`, `two_free_cut_lower_bound_of_ge_sqrt`, `graded_linear_full_ge_65_144`):**
     - `two_free_cut_ball_sum_le`: For any `2 * m ≤ q`, `QFree D W q`, and cut `P ⊆ W`, splitting internal pairs `P × P` (`≤ |P|(|P| + 1)/2`) and cross-cut pairs `P × (W \ P)` (`≤ |P|(|W| - |P|)`) proves `2 * ∑ x ∈ P, |ball D W x m| + |P|(|P| - 1) ≤ 2 * |P| * |W|`.
     - `two_free_cut_lower_bound` & `two_free_cut_lower_bound_of_ge_sqrt`: Pure-`ℕ` Abel-summation booster eliminating the unknown cut size `N₁ = |B_M|` via the exact identity `A (N₁ (N₁ - 1) + 2 S) - N₁ (A (A - 1) + 2 S) = (N₁ - A)(A N₁ - 2 S) ≥ 0` when `2 S ≤ A²`, strictly dominating unweighted `two_free_layered_lower_bound` for every cut `M`.
     - **`graded_linear_full_ge_65_144`:** Single closed-form polynomial bound `R² (36 q² + 17 R² - 48 q R) ≤ 24 (1 + ∑_{j < R} (q - j)) |ball D H a (q - 1)|` for `2 R + 5 ≤ q`, `8 (q + 3) < (q + 5 - 2 R)²`, advancing unconditional §2 from `√(19/96) q² ≈ 0.4449 q²` to **`65/144 q² ≈ 0.4514 q²`** in one step (bootstrapping to **`0.4568 q²`** and worst two-level multi-exit **`0.3863 q r`** in `kn_colab_lab_4.py`).
  2. **Section 14 — Sharp Un-Chopped Non-Increasing Graded Ball Law at `T ≤ 3` (`sl0_t2_noninc_lt_q`, `graded_noninc_T_le_3_lt_q`, `sl0_t2_f0_eq_q_core`, `graded_noninc_T_le_3_sharp`):**
     - **Refuted sharp boundary:** `f = (q, 1, 1)` FAILS at `T = 3` on `H = {a} ∪ C_{q + 1}` (`a → {0, ..., q - 1}`): `QFree D H q`, `|B_3(a)| = q + 2 < q + 3 = 1 + q + 1 + 1` (also confirmed by CP-SAT in `kn_colab_lab_6.py` for `q = 4, 5, 6`).
     - **`graded_noninc_T_le_3_lt_q`:** For ANY non-increasing `f` with `f 0 ≤ q - 1` (NO 1-Lipschitz hypothesis!) and `T ≤ min 3 (q - 1)`, `1 + ∑_{i < T} f i ≤ |B_T(a)|`.
     - **`graded_noninc_T_le_3_sharp`:** Extends to `f 0 = q, 2 ≤ f 1 ≤ q - 1` via `sl0_t2_f0_eq_q_core` (deterministic step-walk on `ℤ_L` + exact identity `(q - f₁)(f₁ - 1) - f₁ = (q - f₁ - 2)(f₁ - 2) + (q - 4) ≥ 0`, with `U ≠ ∅` eliminated in 5 lines by `q ≤ |X| ≤ f₁ + 1`).
     - Combined with Section 13's `two_free_cut_lower_bound`, clears **100% of ALL multi-exit flat-shell profiles** at **`(q = 7, r = 7)` (`1,177` profiles, `worst = 15 ≥ 15`)** and **`(q = 10, r = 9)` (`30,863` profiles, `worst = 28 ≥ 28`)** unconditionally (`kn_colab_lab_5.py`, `kn_colab_lab_6.py`); `(q = 10, r = 10)` (`59,136` profiles) is gap 1 (`30 vs 31`, `worst_f = (10, 10, 3, ...)`) and clears 100% (`31 ≥ 31`) once `f 0 = f 1 = q` is added.
  3. **Section 15 — Layer-Restricted `2`-Free Pincer (`two_free_layer_restricted_bound`):**
     - Uses the BFS triangle inequality `ball D W x m ⊆ ball D H a (min T (i + m))` for `x ∈ L_i` to prove:
       `2 * ∑ x ∈ B_M, |B_W(x, m)| ≤ |B_M|(|B_M| + 1) + 2 * ∑_{i=1}^M (|B_i| - |B_{i-1}|) (|B_{min(T, i + m)}| - |B_M|)` for `2 m ≤ q`, `m ≤ M ≤ T`.
     - On `Core(q, q, q - 1)` at `M = m = q / 2`, closes the `7/384` unweighted `W^{(q/2)}` gap to **exact equality** (`27/384 + 11/384 = 38/384`), shattering the `0.4621 q²` unweighted ceiling!
- **Computed from verified Lean theorems (`kn_colab_lab_7.py`, `kn_colab_lab_8.py` on 8-CPU Colab VM `kn-lab-2`, stopped after completion):**
  - Coupling Section 15 (`two_free_layer_restricted_bound` on prefixes `B_M`) with Section 11 (`two_free_layered_lower_bound` keeping actual `A(k)` on `W` and suffixes) creates a **pincer** (early mass dump penalized by `S = W`; delayed expansion penalized by `B_W(x, m) ⊆ B_{i + m}`):
    - **Linear §2 (`ρ = q, T = q - 1`):** Jumps from `0.4568 q²` (Cut-Bootstrap) to **`0.4717 q²`** at `M = 40` (**`≈ 0.4685 q²` continuum, `93.7%` of exact §2** — breaking past the `0.4621 q²` unweighted ceiling unconditionally!).
    - **Multi-exit flat `v = 0.50 r`:** Jumps from `0.4127 q r` → **`0.4878 q r` (`97.6%` of `0.500 q r`)**!
    - **Multi-exit worst two-level profile:** Jumps from `0.3715` → **`0.3929 q r`** at `M = 40` (**`≈ 0.408 q r` continuum** vs `0.3863` Cut-Bootstrap, `0.3758` Section 11, `0.2731` full-`CHAt` ODE!).
- **Refuted (Colab Labs 2–6 on `kn-lab-2`):**
  1. **`∑ 1 / d⁺(x) ≥ q` for sinkless `q`-free digraphs (`kn_colab_lab_2.py`, `kn_inspect_psi_lt_q.py`):** **REFUTED** by a Floyd–Warshall-verified, strongly connected, `27`-vertex, girth-`10` (`9`-free) digraph (`out-degrees = [2×3, 3×10, 4×8, 5×6]`) with **`∑ 1 / d⁺(x) = 8.0333 < 9 = q`**, while CH's LP fractional domination held tight at `γ*_out = 10.0000 = girth`.
  2. **Un-restricted non-Lipschitz `T = 3` at `f = (q, 1, 1)`:** **REFUTED** by `H = {a} ∪ C_{q + 1}` (`|B_3| = q + 2 < q + 3`).
  3. **Pointwise `|B^{w_{1/2}}_q(x)| ≥ core_reach(q, i)` on large acyclic graphs (`w = 2 + Δlayer ≤ q`):** **REFUTED** starting at `q = 5, i = 1` on a two-branch acyclic graph (`L_{i+k}^A → L_1^B` with `2 k + i ≥ q` exceeds `w ≤ q`), though `kn_colab_lab_5.py` confirmed exact tightness `min_sum = 45 = Core_sum` at `q = 4, N = 10`.
  4. **Single-power `γ*_strict(W') > q` alone on `QFree(q - 1)` killing `(SL_0)` (`kn_colab_lab_6.py`):** At `q = 4, t = 3, d = 1, QFree(3), |B| = 10`, achieved `γ*_strict = 4.3333 > 4` (though `W'^{(2)}` violated `γ*_strict > 2` with `g₂ = 2.0000`); at `(4, 2, 1)`, `(5, 3, 1)`, `(6, 4, 1)` on `QFree(q - 1)`, `max γ*_strict = q` (`SURVIVES_CH = False`).

---

## 2026-12-01 (Entry 8) — Three Major Lean Breakthroughs (Sections 10–12; 27 Lean theorems, 0 warnings): General 1-Lipschitz Graded Ball Law, `2`-Free Ball-Sum `√(19/96) q² ≈ 0.4449 q²` (Bootstrapping to `0.4551 q²` & `≥ 0.362 q r` Multi-Exit), and Depth-`k` Pivot-Contraction Asymptotic CH `(1 - o(1)) q r`

- **Files:** [kn_GradedKernelBase.lean](kn_GradedKernelBase.lean), [kn_gm_bootstrap_probe.py](kn_gm_bootstrap_probe.py), [kn_multiexit_band_probe.py](kn_multiexit_band_probe.py), [kn_worst_profile_search.py](kn_worst_profile_search.py), [kn_exact_band_coverage.py](kn_exact_band_coverage.py), [kn_pivot_probe.py](kn_pivot_probe.py), [kn_pivot_stress.py](kn_pivot_stress.py), [kn_ell_ball_probe.py](kn_ell_ball_probe.py)
- **Proved in Lean** (`lake env lean checkpoints/kernel_20261201/kn_GradedKernelBase.lean`: exit `0`, `0` warnings, `0` `sorry`, `0` `native_decide`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all **27** exported theorems; generic in free `q, ρ, r, T, R, k`, zero `CHAt`):
  1. **Section 10 — General 1-Lipschitz Non-Increasing Graded Ball Law (`surplus_potential_general`, `graded_lipschitz_of_T_le_half_q_sub_sqrt`, `graded_const_of_T_le_half_q_sub_sqrt`):**
     Lifts Section 9 from linear `ρ - t` to **arbitrary non-increasing 1-Lipschitz profiles** `f : ℕ → ℕ` (`f (i + 1) ≤ f i`, `f i ≤ f (i + 1) + 1`, `f 0 ≤ q`, `2 * T + 5 ≤ q`, `16 * (q + 3) < (q + 5 - 2 * T)²`), with **zero extra cap** on `f 0 ≤ q` (handling `|L_t| ≥ q + 1` unconditionally via `exists_prefix_or_cycle_core` + `outN_card_le_of_mem_simple_cycle` chord-gap counting).
     - Immediate corollary `graded_const_of_T_le_half_q_sub_sqrt`: for any `r ≤ q` and `T ≤ q / 2 - O(√q)`, `1 + T * r ≤ (ball D H a T).card` unconditionally.
     - Applies directly to any 1-Lipschitz minorant `f ≤ prof` in `fa_SurplusPotential.return_ball_surplus` for multi-exit strip shells.
  2. **Section 11 — `2`-Free Ball-Sum Inequality, Universal Layered Booster, and `√(19/96) q²` Bound (`two_free_ball_sum_le`, `ball_subset_ball_in_ball`, `two_free_layered_lower_bound`, `graded_linear_full_ge_sqrt_19_96`):**
     - `two_free_ball_sum_le`: for any `2 * m ≤ q` and `QFree D W q`, `2 * ∑ x ∈ W, (ball D W x m).card ≤ W.card * (W.card + 1)`.
     - `two_free_layered_lower_bound`: pure-`ℕ` Abel-summation booster turning any layer lower bounds `A_lb k ≤ |ball D H a k|` (`k ≤ M`) and non-increasing inner-ball lower bounds `g i ≤ |ball D (ball D H a T) x m|` into
       `2 * (A_lb M * g M + ∑ k ∈ range M, A_lb k * (g k - g (k + 1))) ≤ |B_T| * (|B_T| + 1)` (iterable for multi-step bootstrapping, and applicable to both linear §2 and arbitrary multi-exit profiles).
     - **`graded_linear_full_ge_sqrt_19_96`:** Instantiating with Section 9 breaks past the `3/8 q² = 0.375 q²` ABCZ ceiling to the exact closed-form polynomial bound
       `R² * (12 * q² + 7 * R² - 18 * q * R) ≤ 6 * |ball D H a (q - 1)| * (|ball D H a (q - 1)| + 1)`
       for all `2 * R + 5 ≤ q` and `8 * (q + 3) < (q + 5 - 2 * R)²`, giving **`|ball D H a (q - 1)| ≥ √(19/96) q² - O(q^{3/2}) ≈ 0.4449 q²`** unconditionally (`89.0%` of exact §2; zero `CHAt`).
  3. **Section 12 — Depth-`k` In-Ball Pivot Contraction & Asymptotic Uniform CH (`pivotDigraph_qfree`, `pivotDigraph_minOut`, `sum_inBall_eq_sum_ball`, `ch_pivot_step_bound`, `ch_pivot_contraction_bound`):**
     - Classical Chvátal–Szemerédi depth-`k` pivot contraction: deleting `inBall D W v k` and redirecting `L⁻_{k+1}(v)` into `outN D W v` reduces `q` to `q - (k + 1)` (`pivotDigraph_qfree`, clean 35-line walk-splitting proof) while preserving uniform `δ⁺ ≥ r` (`pivotDigraph_minOut`, `k + 2 ≤ q`).
     - Combining with `sum_inBall_eq_sum_ball` and Section 10's `graded_const_of_T_le_half_q_sub_sqrt` proves **`ch_pivot_contraction_bound`**: for any `q ≥ q0`, `1 ≤ r ≤ q0`, `2 * k + 5 ≤ q0`, `16 * (q0 + 3) < (q0 + 5 - 2 * k)²`,
       `((q - q0) / (k + 1) + 1) * (1 + k * r) ≤ W.card`.
     - Doubles `ch_half_floor` (`0.50 q r`) all the way to **`(1 - o(1)) q r`** (`0.7650 q r` at `q = 200` already beating Shen 2002's `1/1.312 = 0.7622 q r`, `0.9030 q r` at `q = 1000`, `0.9744 q r` at `q = 10000` with `r ≤ q0`).
- **Proved on paper / computed from verified Lean theorems (`kn_gm_bootstrap_probe.py`, `kn_multiexit_band_probe.py`, `kn_worst_profile_search.py`, `kn_exact_band_coverage.py`):**
  1. **Iterated `two_free_layered_lower_bound` bootstrap on §2 (`kn_gm_bootstrap_probe.py`):** Iterating our verified `two_free_layered_lower_bound` pushes `|ball_H(a, q - 1)|` at `ρ = q` from `0.4449 q²` (Iter 1) → `0.4540 q²` (Iter 2) → **`0.4551 q²`** (Iter 5, **`91.0%` of exact §2** and `98.5%` of the unweighted `W^{(q/2)}` theoretical ceiling `0.4621 q²`); at `ρ = 0.6 q, 0.7 q, 0.8 q` it reaches `99.67%`, `98.21%`, `95.73%` of exact §2.
  2. **Open strip-band coverage (`fa_coverage.py`: `198,165` triples across `6,703` pairs, flat terminal shells `e = 0`, ZERO `CHAt`):**
     - **Single-exit exact finite-`q` (`kn_exact_band_coverage.py`):** Section 9 cleared `34,039 / 198,165` (`17.2%`, `4,508` pairs); **1-step Section 11 (`two_free_layered_lower_bound`) jumps to `92,144 / 198,165` (`46.5%`) across `5,747 / 6,703` pairs (`85.7%` of all pairs)** — nearly **3×** Section 9 and beating even the full-`CHAt` stopped ODE (`56,065`) unconditionally; 4-step iteration reaches `k + 2 = 14/15` at `q = 30`, `23/25` at `q = 50`, `46/50` at `q = 100`, `69/75` at `q = 150`.
     - **Multi-exit asymptotic worst-case profile (`kn_multiexit_band_probe.py`, `kn_worst_profile_search.py`):** Over **all** non-increasing multi-exit profiles `g : [0, 1] → [0, 1]` with `∫ g ≥ 0.5` (`q = r`), where the full-`CHAt` stopped ODE drops to `0.2731 q r` (only `3,568 / 198,165` triples = `1.8%` of the band), our **unconditional (zero-`CHAt`) Section 10 + Section 11 (`graded_lipschitz_of_T_le_half_q_sub_sqrt` + `two_free_layered_lower_bound`)** stays **`≥ 0.362 q r` globally** (`≥ 0.3758 q r` across all two-level profiles, `0.4126 q r` on flat `0.5`, `0.5000 q r` on the ODE's nemesis step profile `1` on `[0, 0.5)`!) — asymptotically clearing roughly **half of the entire multi-exit open strip band (`K = 0.25 q → 0.362 q`)** without any `CHAt` oracle!
  3. **Next big-swing mechanisms probed (`kn_pivot_probe.py`, `kn_pivot_stress.py`, `kn_ell_ball_probe.py`):**
     - **Layer-shifted `ℓ`-metric (`ℓ(u → v) := 1 + layer(u) - layer(v) ≥ 0`, `kn_ell_ball_probe.py`):** Preserves cycle lengths `ℓ(C) = |C| ≥ q + 1`, so `G_ℓ` (`dist_ℓ(x, y) ≤ ⌊q/2⌋`) is `2`-free AND eliminates the `0.4621` unweighted ceiling (`ell_sum / cap → 1.0000` on `AcyclicCore` and `TriCycle`, with `min |B^ℓ_{q/2}(x)| / rem_target ≥ 1.0000`). Proving a universal lower bound on `|B^ℓ_{q/2}(x)|` would jump straight from `0.4551 q²` to **`0.5000 q²` (full §2)**!
     - **Non-uniform depth-`k` pivot contraction on `Ψ(W) = ∑ 1 / d⁺_W(x)` (`kn_pivot_probe.py`, `kn_pivot_stress.py`):** Tested across circulants `Circ(25,3)..Circ(61,6)`, weighted circulants, spikes, triangular blowups, and random maximal `q`-free digraphs: max-degree pivot `v` (`d⁺(v) = Δ⁺(W)`, zero boundary penalty!) achieved `gain / (k + 1) ∈ [0.927, 3.006]` (`gain - (k + 1) ≥ -0.57`) on all tested strongly connected graphs (counterexample to naive max-degree-only rule identified: a unique max-degree vertex with a thin in-chain, which is instead killed by single-vertex `Ψ`-minimality).

---

## 2026-12-01 (Entry 7) — Major Breakthrough: ABCZ Harmonic Potential + Topological-Source Deletion breaks BOTH `ρ` and `T` barriers to linear in `q` (17 Lean theorems, 0 warnings); Johnson Reweighting, `SDGL`, and Warm-Started LNS at `q = 6, 7`

- **Files:** [kn_GradedKernelBase.lean](kn_GradedKernelBase.lean), [kn_big_ideas_probe.py](kn_big_ideas_probe.py), [kn_test_primal_dual_lp.py](kn_test_primal_dual_lp.py), [kn_test_jump_down_and_t3.py](kn_test_jump_down_and_t3.py), [kn_bootstrap_and_lns.py](kn_bootstrap_and_lns.py), [kn_verify_abcz_source_del.py](kn_verify_abcz_source_del.py), [kn_lns_q6_q7.py](kn_lns_q6_q7.py)
- **Proved in Lean** (`lake env lean checkpoints/kernel_20261201/kn_GradedKernelBase.lean`: exit `0`, `0` warnings, `0` `sorry`, `0` `native_decide`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all **17** exported theorems; generic in free `q, ρ, T, d`, zero `CHAt`):
  1. `abcz_harmonic_bound` (Section 9): Self-contained proof of Aharoni–Berger–Chudnovsky–Guo–Zerbib (2021) Theorem 2.2: every nonempty sinkless `q`-free digraph `W` (`1 ≤ q`) satisfies
     `((q + 1 : ℕ) : ℚ) / 2 ≤ ∑ x ∈ W, 1 / ((outN D W x).card + 1 : ℚ)`.
  2. **`graded_linear_of_two_rho_le` (Section 9):** **Full §2 for ALL `2 * ρ ≤ q + 2` (`ρ ≤ q / 2 + 1`, ALL `T ≤ q - 1`, cycles allowed, completely unconditional)** — via `abcz_harmonic_bound` + Abel summation (`(t - 1) + (ρ - t + d) / (d + 1) ≤ ρ - 1 < (q + 1) / 2`). Smashes the previous `ρ = Ω(q^{2/3})` barrier all the way to a **full linear half of `ρ ≤ q`**.
  3. **`graded_linear_T_le_4_of_q_ge_8` (Section 9):** **Full §2 for ALL `T ≤ 4`, ALL `q ≥ 8`, ALL `ρ ≤ q`** (including `ρ = q`, cycles allowed, completely unconditional) — via topological-source prefix deletion on `L_3` (`exists_topological_prefix`, `abcz_sl0_source_del_bound` at `s = 3`).
  4. **`graded_linear_of_T_le_half_q_sub_sqrt` (Section 9):** **Full §2 for ALL `ρ ≤ q` (including `ρ = q`!) and ALL `T ≤ q / 2 - O(√q)`** (`2 * T + 5 ≤ q` and `8 * (q + 3) < (q + 5 - 2 * T)^2`, cycles allowed, completely unconditional). Smashes the previous `T ≤ 3` barrier all the way to linear `T = q / 2 - O(√q)` — covering the Plan A §1 depth window up to `q / 2 - O(√q)` and implying `|ball_H(v, q - 1)| ≥ (3/8 - O(q^{-1/2})) q^2` unconditionally at `ρ = q`.
- **Proved on paper (new big-picture mechanisms discovered for closing the remaining `ρ > q / 2 + 1, T > q / 2 - O(√q)` corner):**
  1. **Johnson Reweighting & `m`-Free Functor (`G_m`):** Given `(QFree D H q, p*)`, define `ℓ*(x → y) := 1 + p*(y) - p*(x) ≥ 0`. Every cycle preserves length `ℓ*(C) = |C| ≥ q + 1`, the zero-weight subgraph `ℓ* = 0` is acyclic, and for every `m ≥ 2` the derived digraph `G_m` (`x →_m y :⇔ m · dist_H(x, y) ≤ q + p(x) - p(y)`) is `m`-free. On extremal strongly connected cores, `G_2` (tie-weighted `K`) hits `95.2%` (`q=3`), `98.2%` (`q=4`), and **`99.58%` (`119.5/120`, `q=5`)** of all vertex pairs, while uphill arcs (`ℓ* ≥ 2`) drop to **1 arc** (`Core (4,4,3)`) and **2 arcs** (`Core (5,5,4)`) — i.e., `|FAS(K)| = 1, 2`!
  2. **Strictly-Decreasing (Jump-Down) Graded Ball Law (`SDGL`):** `f(0) ≤ q`, `f(i + 1) < f(i)` (`T ≤ q - 1`) ⇒ `|ball(v, T)| ≥ 1 + ∑_{i < T} f(i)` (proved on paper for `T ≤ 2`; `0` counterexamples in CP-SAT at `q = 4, 5, 6`). If `SDGL` holds for `< ρ`, applying it to any terminal SCC `K` in `(SL_0)` adds **`+ d(d - 3)/2`** to `sl0_of_terminal_scc_deep`, closing **ALL `d ≥ √(2t) + 2`** unconditionally even at `m = 1` (strongly connected cores)!
  3. **Multi-level ABCZ + `ch_half_floor` on `VGL₀` level sets `S_m` (`kn_big_ideas_probe.py`):** Gives `|H| ≥ 0.3837 q^2` unconditionally at `ρ = q` (`q = 40`), with the exact remaining obstacle isolated to `d_m ≈ 0.45 q` (which is precisely the regime killed by the `+ d(d - 3)/2` `SDGL` bonus!).
- **Solver-supported:**
  1. **Blow-up LP/ILP hunt (`kn_big_ideas_probe.py`, `q = 6, 7, 8, 10, 12`, `a_i ≥ 1, A a ≥ b`):** `0` counterexamples across 200 structured & random maximal `q`-free base digraphs (`best_frac = best_int = q(q+1)/2` identically at `21, 28, 36, 55, 78`).
  2. **Primal-dual LP (`kn_test_primal_dual_lp.py`, `a_i ≥ 0, A a ≥ b`):** `0` violations across `1,278` random maximal `q`-free tests (`q = 3..8`), circulants `C_{q^2+1}(1..q)` (`q = 4..8`), and extremal cores `K` (`q = 3..5`); confirmed the lone violation `9.2 < 10` occurs only on `v → all q + 1 of C_{q+1} → A` where fractional `a(c_i) = 0.8 < 1` under-counts `C_{q+1}`.
  3. **`SDGL` CP-SAT sweep (`kn_test_jump_down_and_t3.py`):** INFEASIBLE below bound for `(4,[4,2,1])`, `(4,[3,1])`, `(5,[5,2,1])`, `(5,[4,2,1])`, `(6,[6,2,1])`; `0` counterexamples anywhere.
  4. **Warm-started CP-SAT LNS (`kn_lns_q6_q7.py` — fixes blind-SA limitation from Entry 6):**
     - Sanity check at `n = bound`: `LGL(6,6,5, n=21)` and `LGL(7,7,6, n=28)` both verified **`viol = 0, valid = True`** in `0.00s`.
     - Counterexample hunt at `n = bound - 1`: `LGL(6,6,5, n=20)` (5 seeds, `7.4s`) and `LGL(7,7,6, n=27)` (5 seeds, `15.0s`) both reached **`best_viol = 2`** (vs `48` and `133` for blind SA) with **0 counterexamples**.
- **Exact remaining open region for full all-`(q, ρ, T)` `kn_GradedLinear.lean`:**
  Only the single upper-right corner **`q / 2 + 1 < ρ ≤ q`** AND **`T > q / 2 - O(√q)`** (plus `T = 4` at `q = 6, 7`), inside strongly connected `(SL_0)` cores with shallow terminal SCC entry `2m + (q - ρ) + c < t + d`.

---

## 2026-12-01 (Entry 6) — `sl0_of_terminal_scc_deep` & `graded_linear_of_rho_cube_le` (`ρ = Ω(q^{2/3})`) proved in Lean; Colab `q = 6, 7` CP-SAT + SA sweep (0 counterexamples)

- **Files:** [kn_GradedKernelBase.lean](kn_GradedKernelBase.lean), [kn_colab_q6_search.py](kn_colab_q6_search.py)
- **Proved in Lean** (`lake env lean checkpoints/kernel_20261201/kn_GradedKernelBase.lean`: exit `0`, `0` warnings, `0` `sorry`, `0` `native_decide`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all **13** exported theorems; generic in free `q, ρ, T, d`, zero `CHAt`):
  1. `sl0_of_terminal_scc_deep` (Section 7): For any `q`-free digraph `H`, `ρ ≤ q`, `1 ≤ m ≤ t`, `1 ≤ d ≤ ρ - t`, and nontrivial strongly connected `K ⊆ ball D H a t` disjoint from `ball D H a (m - 1)` with entry `u ∈ K` and cycle witness `w ∈ K, D w u, Walk D K u w L`, given `(SL_0)` on `ball D H a (m - 1)` at `c` and the radius-`(t - m)` graded ball bound in `K` from `u`, whenever `t + d ≤ 2 * m + (q - ρ) + c`, `(SL_0)` holds at `(t, d)`:
     `(1 + ∑ i ∈ range t, (ρ - i)) + min d (ρ - t) ≤ (ball D H a t).card`.
     (Unconditionally closes all `m > t / 2` at `d = 1` and all `m = t`.)
  2. `graded_linear_of_rho_cube_le` (Section 8): **Full §2 for ALL `(q, ρ, T)` with `64 * ρ * ρ * ρ ≤ q * q`** (`ρ ≤ q`, `T ≤ q - 1`, cycles allowed, completely unconditional), combining `graded_linear_of_rho_sq_le_four_q`, `surplus_potential_linear`, `graded_linear_T_le_3`, `LeanCH.BR.BRsGen.exists_deficiency_completion_marked`, nested high-degree balls `Q m = (ball D H a (min (t - 1) (ρ - (m + 1)))).erase a` (`deficiency_sum_le_nested`), and `ch_half_floor` at target degree `k = q / (4 * ρ)`. Extends unconditional Lean coverage from `ρ = O(q^{1/2})` to **`ρ = Ω(q^{2/3})`** for all `T ≤ q - 1`.
  3. **Complete Lean-verified §2 frontier in `kn_GradedKernelBase.lean` (13 theorems, all `[propext, Classical.choice, Quot.sound]`):**
     - Floors & SCC lemma: `ch_half_floor`, `ch_triangular_floor`, `ch_deg3_ge_two_q_add_two`, `strong_component_ball_bound`
     - Acyclic & surplus engine: `surplus_potential_linear`, `graded_linear_acyclic`
     - Low radius: `graded_linear_T_le_2`, `sl0_t2`, **`graded_linear_T_le_3`** (all `T ≤ 3`)
     - SCC + tail & deep SCC: `graded_linear_of_scc_tail_mT`, `graded_linear_of_scc_tail_exit`, **`sl0_of_terminal_scc_deep`**
     - Low-to-intermediate `ρ`: **`graded_linear_rho_le_4`** (all `ρ ≤ 4`), **`graded_linear_of_rho_sq_le_four_q`** (`ρ(ρ + 1) ≤ 4q`), **`graded_linear_of_rho_cube_le`** (`64 * ρ^3 ≤ q^2`)
- **Solver-supported** ([kn_colab_q6_search.py](kn_colab_q6_search.py), executed on 8-CPU Colab High-RAM VM `kn-q6-sweep`, cleanly stopped after completion — **0 counterexamples found**):
  - **Batch 1a — `(q=6, ρ=5, t=3, d=1, n=13)`** (15 shapes, 20s/shape, 29.6s total): **12 UNSAT, 0 SAT, 3 TIMEOUT** (`(5,6,1)`, `(6,5,1)`, `(7,4,1)`).
    - *Proved on paper (conditional on `CH(d = 3): |U| ≥ 3q + 1`):* All 3 remaining shapes have `|L_3| = 1` and `|L_1 ∪ L_2| = 11` with `outdeg_{W'} ≥ 3`; `k = 3` deficiency completion on `W' = B \ {v}` (`|W'| = 12`) yields a `6`-free `δ⁺ ≥ 3` digraph `U` of order `|U| ≤ 12 + 2 = 14 < 19 = 3·6 + 1`, ruling out all 3 shapes.
  - **Batch 1b — `(q=6, ρ=5, t=3, d=2, n=14)`** (22 shapes, 20s/shape, 81.1s total): **11 UNSAT, 0 SAT, 11 TIMEOUT**.
  - **Batch 1c — `(q=6, ρ=5, t=4, d=1, n=15)`** (37 shapes, 20s/shape, 115.3s total): **20 UNSAT, 0 SAT, 17 TIMEOUT**.
  - **Batch 2 — `(q=6, ρ=6, t=3, d=1, n=16)`** (26 shapes, 25s/shape, 150.6s total): **7 UNSAT, 0 SAT, 19 TIMEOUT**.
  - **Batch 3 — Direct §2 (`LGL`) parallel SA (8 restarts each):**
    - `(q=6, ρ=6, T=5, n=21)`: `best = (score=60, deg=0, cyc=60)` (`|X|=6`, 25.8s)
    - `(q=6, ρ=6, T=5, n=20)`: `best = (score=48, deg=0, cyc=48)` (`|X|=7`, 23.2s)
    - `(q=7, ρ=7, T=6, n=28)`: `best = (score=151, deg=0, cyc=151)` (`|X|=7`, 57.2s)
    - `(q=7, ρ=7, T=6, n=27)`: `best = (score=133, deg=0, cyc=133)` (`|X|=7`, 53.5s)
- **Exact remaining open frontier for full all-`(q, ρ, T)` `kn_GradedLinear.lean`:**
  Strongly connected `(SL_0)` cores with `T ≥ 4`, `ρ ≥ 5`, `ρ(ρ + 1) > 4q`, `64 * ρ^3 > q^2`, and shallow terminal SCC entry `2m + (q - ρ) + c < t + d`. Every standard reduction (uniform-`δ⁺` / stopped-ODE even with full CH oracle, symmetric distance-sum, bounded-weight LP `0 ≤ w ≤ 1, Aw ≥ p`, universal/existential head-credit, `t`-closed descent, single-root in-ball deletion, `BRq2Ball` redirection, single-vertex bypassing, and deficiency completion) has been rigorously bounded or refuted on this core, while exhaustive small-`q` CP-SAT (`q ≤ 5` 100% resolved, `q = 6` 50 UNSAT / 0 SAT) and multi-core SA (`q = 6, 7`) found 0 counterexamples.

---

## 2026-12-01 (Entry 5) — Exact `(SL_0)` slack measurements (`kn_check_sl0_slack.py`) & vertex-bypassing / deficiency-completion analysis

- **Files:** [kn_check_sl0_slack.py](kn_check_sl0_slack.py), [kn_GradedKernelBase.lean](kn_GradedKernelBase.lean)
- **Solver-supported (`kn_check_sl0_slack.py`, exact CP-SAT, 15s limit per instance):**
  - `(4, 4, t=2, d=1)`: `n=9` (`slack=0`) **UNSAT** (`0.26s`); `n=10` (`slack=+1`) **SAT** (`layers=[1,4,5]`, `0.09s`).
  - `(5, 4, t=2, d=1)`: `n=9` (`slack=0`) **UNSAT** (`0.22s`); `n=10` (`slack=+1`) **UNSAT** (`1.40s`) (needs `1 + ρ + (q + 1) = 11`).
  - `(5, 5, t=2, d=1)`: `n=11` (`slack=0`) **UNSAT** (`5.53s`); `n=12` (`slack=+1`) **SAT** (`layers=[1,5,6]`, `0.17s`).
  - `(5, 4, t=3, d=1)`: `n=11` (`slack=0`) **UNSAT** (`13.09s`); `n=12` (`slack=+1`) TIMEOUT (`15s`).
  - `(5, 5, t=3, d=1)`: `n=14` (`slack=0`) TIMEOUT (`15s`); `n=15` (`slack=+1`) **SAT** (`layers=[1,5,4,5]`, `0.93s`).
  - Note: `(q=6, ρ=5)` layered sweep (`kn_check_q6_rho5.py`) was cancelled at 240s due to buffered output / long total timeout budget; not counted as verified.
- **Proved on paper:**
  1. **Single-vertex bypassing preserves `(q - 1, ρ - 1, T - 1)` graded hypotheses:** For any `u ∈ H \ {v}`, bypassing `u` (`x → u → y` becomes `x → y`) yields a `(q - 1)`-free digraph `H'_u` on `H \ {u}` satisfying ALL §2 hypotheses at `(q - 1, ρ - 1, T - 1)` (using `QFree D H q` to forbid `y → u` whenever `dist` drops by `1`). However, `ball_{H'_u}(v, T - 1)` can equal `ball_H(v, T) \ {u}` (e.g. on `TT`), dropping order by `1` while the inductive bound drops by `ρ`, so single-vertex bypassing alone cannot close the `q → q - 1` induction.
  2. **Exact exponent of general-`k` deficiency completion + `ch_half_floor`:** `ρ ≲ 0.63 q^{2/3}` (capped at small `t` where `S_t - S_{t - 1} ≈ ρ` requires `k ≤ q / (2ρ)`).
- **Exact status of Plan A (`PLAN_A_strip_kernel.md` §6):**
  - `kn_GradedKernelBase.lean` compiles cleanly (exit 0, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) with full §2 proved unconditionally for: all acyclic `H`, all `T ≤ 3`, all `ρ ≤ 4`, all `ρ(ρ + 1) ≤ 4q`, and the Maximal-SCC + Acyclic-Tail cases (`m = T`, SCC entry exit to acyclic tail).
  - Full all-`(q, ρ, T)` `kn_GradedLinear.lean` remains open solely on **strongly connected `(SL_0)` cores with `T ≥ 4`, `ρ(ρ + 1) > 4q`, and shallow terminal SCC entry `2m + (q - ρ) + c < t + d`**. Every standard reduction (uniform-`δ⁺` / stopped-ODE even with full CH oracle, symmetric distance-sum, bounded-weight LP `0 ≤ w ≤ 1, Aw ≥ p`, head-credit, `t`-closed descent, single-root in-ball deletion, `BRq2Ball` redirection, single-vertex bypassing, and deficiency completion) has been rigorously shown insufficient or refuted for this core.

---

## 2026-12-01 (Entry 4) — `graded_linear_of_rho_sq_le_four_q` & `graded_linear_rho_le_4` proved in Lean; barrier classification & refutation of 4 further candidate routes

- **Files:** [kn_GradedKernelBase.lean](kn_GradedKernelBase.lean), [kn_test_ex_head_credit.py](kn_test_ex_head_credit.py), [kn_test_vgl0_and_dual.py](kn_test_vgl0_and_dual.py), [kn_test_lp_dual.py](kn_test_lp_dual.py)
- **Proved in Lean** (`lake env lean checkpoints/kernel_20261201/kn_GradedKernelBase.lean`: exit 0, 0 warnings, 0 `sorry`, 0 `native_decide`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all 11 exported theorems; generic in free `q, ρ, T`, zero `CHAt`):
  1. `graded_linear_of_rho_sq_le_four_q`: **Full §2 for ALL `(q, ρ, T)` with `ρ * (ρ + 1) ≤ 4 * q`** (`ρ ≤ q`, `T ≤ q - 1`, cycles allowed, completely unconditional), combining `surplus_potential_linear`, `graded_linear_T_le_3`, `corB`, and `LeanCH.BR.BRsGen.small_one_core_high_count`.
  2. `graded_linear_rho_le_4`: **Full §2 for ALL `ρ ≤ 4`, ALL `q`, ALL `T ≤ q - 1`** (cycles allowed, completely unconditional).
- **Proved on paper:**
  1. **Exact equivalence `VGL(all m) ⇔ VGL₀`:** `VGL` at arbitrary threshold `m` is logically equivalent to `VGL₀` (`m = 0`: `∀ x ∈ H, outdeg_H(x) ≥ p(x)`) by attaching a layered transitive tail `A_m` of size `m(m + 1)/2`; moreover, the unique maximal `VGL₀` potential is `p*(x) = min(q, min_{y ∈ reach(x)} (outdeg(y) + dist(x, y)))`.
  2. **Last shape `(6, 6, 1)` of `(SL_0)` at `(q = 5, ρ = 5, t = 3, d = 2, n = 14)` killed in 1 line:** completing the single vertex of `L_3` from `d = 2` to `3` via `BRDeficiencyCompletion` gives a `5`-free `δ⁺ ≥ 3` digraph of order `13 + 1 = 14 < 16 = 3·5 + 1` (`BRq3`), completing 100% verification of `q = 5` (all `(ρ, T)`).
  3. **`(SL_0)` at `t = 3, d = 1, c = 0` (`B_2'` has a sink):** proved for all `q ≥ 5, ρ = q`.
  4. **General-`k` deficiency completion + `ch_half_floor`:** `k |W'| ≥ 1 + (⌊q/2⌋ + 1) k + ∑_{j = 1}^{k - 1} |B_{t - j}'|` extends §2 unconditionally up to `ρ ≲ 0.81 q^{3/4}` (still `< q`).
  5. **Deep terminal-SCC elimination (all `q, ρ, t, d`):** In any minimal counterexample `W' = B_t \ {v}` to `(SL_0)`, every terminal SCC `K` of `W'` (`m := min_{u ∈ K} dist(v, u)`, `c := δ⁺(B_{m - 1}')`) satisfies `|W'| ≥ S_t + (q - ρ) + c + (2 m - t)` (via `strong_component_ball_bound` + IH on `T`), unconditionally closing all `2 m + (q - ρ) + c ≥ t + d` (in particular the entire bottom half `m > t / 2` at `d = 1`, and all `m = t`) and reducing §2 completely to strongly connected `(SL_0)` with seed set `X_1 = outN(s) ∩ K` (`|X_1| ≥ q - t + m + 2 - d`).
  6. **Barrier classification (why uniform-`δ⁺` and symmetric pair/LP relaxations cannot prove all-`(q, ρ, T)` §2):**
     - Even assuming full Caccetta–Häggkvist (`|W| ≥ q δ⁺(W) + 1`) as an oracle, top-down + bottom-up stopped-ODE bounds cap below `0.42 q² < 0.5 q²`.
     - Every symmetric distance-sum inequality `∑_{x} ∑_{k = 1}^{q - 1} c_k (|ball(x, k)| - 1) ≤ M · n(n - 1)/2` (`c_k ≥ 0`) falls strictly below `0.125` on `TT` (optimal is `c_{q/2} = 1` at `0.107 / 0.125`; uniform `c_k = 1` gives `11/120 = 0.0917 / 0.125`).
- **Refuted:**
  1. **Existential head-credit `∃ x ∈ X, |ball_H(x, T - 1) ∪ X| ≥ bound - 1` (even for `|X| = ρ`):** **refuted** by CP-SAT (`kn_test_ex_head_credit.py`) at `(q=4, ρ=3, T=3, n_K=7)` (`max = 5 < 6`) and `(q=4, ρ=4, T=3, n_K=10)` (`max = 8 < 9`).
  2. **Bounded-weight LP relaxation (`min ∑ w(x)` s.t. `0 ≤ w ≤ 1, A w ≥ p`):** **refuted** on the 2-blow-up of `C_5 + A` (`q = 4, ρ = 4, T = 3, m = 1`: `LP_opt = 8.2 < 9`).
  3. **`t`-closed subset descent (`∃ S ⊆ H \ {v}` `t`-closed with `|S| ≥ ∑_{j < t} (ρ - j)`):** **refuted** on `C_{q+1} + A` for every `1 ≤ t < q`.
  4. **Vertex-wise asymmetric pair bound `|E(x)| ≥ p(x)(p(x) + 1)/2` (`E = {(x, y) : 2 dist(x, y) ≤ q + p(x) - p(y)}`):** **refuted** on circulant `C_{q²+1}(1..q)` (`q ⌊q/2⌋ < q(q + 1)/2`).
- **Solver-supported:**
  - Free-BFS SA (`kn_test_vgl0_and_dual.py`) on `δ⁺(K) ≥ 1` cores at `(5, 5, 4, n_K = 13..14)`, `(6, 6, 5, n_K = 19..20)`, `(7, 7, 6, n_K = 26)` found 0 counterexamples (`best_pen = 18..145`).
  - `q = 5` is now 100% resolved with 0 counterexamples across all `(ρ, T)`.
- **Exact remaining obstruction for `kn_GradedLinear.lean` (all `q, ρ, T`):**
  Strongly connected `q`-free cores `K` with `T ≥ 4` and `ρ(ρ + 1) > 4q` (equivalently `(SL_0)` for `3 ≤ t ≤ q - 2` and `ρ(ρ + 1) > 4q`), which requires an intrinsically graded, non-linear/integral cyclic argument that neither reduces to uniform `δ⁺` nor factors through `A w ≥ p` or symmetric pair-counting.

---

## 2026-12-01 (Entry 3) — `kn_GradedKernelBase.lean` compiled cleanly (0 warnings, 0 sorry, standard axioms) + SCC core extremal probe

- **Files:** [kn_GradedKernelBase.lean](kn_GradedKernelBase.lean), [kn_probe_sc.py](kn_probe_sc.py)
- **Proved in Lean** (`lake env lean checkpoints/kernel_20261201/kn_GradedKernelBase.lean`: exit 0, 0 warnings, 0 `sorry`, 0 `native_decide`, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on all exported theorems; all generic in free `q, ρ, T, d`, zero `CHAt` assumptions):
  1. `ch_half_floor` & `ch_triangular_floor`: unconditional Chvátal–Szemerédi floors `1 + (q / 2 + 1) * d ≤ W.card` (`2 ≤ q`) and `1 + d * (d + 1) / 2 ≤ W.card` (`2 ≤ q, d ≤ q`).
  2. `ch_deg3_ge_two_q_add_two`: `δ⁺ ≥ 3` in a `q`-free digraph (`4 ≤ q`) implies `2 * q + 2 ≤ W.card`.
  3. `strong_component_ball_bound` & `strong_component_deg_bound`: for nontrivial strongly connected `q`-free `K`, `(ball D K u s).card + (q - s) ≤ K.card` for `s ≤ q - 1` (`q + (outN D K u).card ≤ K.card` at `s = 1`).
  4. `surplus_potential_linear` & `graded_linear_acyclic`: §2 for all acyclic digraphs and the `(SL_0) ⇒ §2` surplus-potential engine.
  5. `sl0_t0`, `sl0_t1`, `graded_linear_T_le_2`, `sl0_t2_d1_core`, `sl0_t2`, **`graded_linear_T_le_3`**: **full §2 for all `T ≤ 3`** (cycles allowed, completely unconditional in free `q, ρ ≤ q`).
  6. `acyclic_outclosed_tail_bound`, `graded_linear_of_scc_tail_mT`, `graded_linear_of_scc_tail_exit`: **Maximal-SCC + Acyclic-Tail Reduction** (generic in free `q, ρ, T`), closing all cyclic cases where a maximal nontrivial SCC `K` sits at distance `m = T` or has an exit arc into the acyclic out-closed tail `A` from its entry vertex `u ∈ K ∩ B_m`.
- **Solver-supported** (`kn_probe_sc.py`):
  - Found extremal strongly connected cores `K` (`QFree D K q`, `|X| = ρ`, `dist_K(X, y) = j < T - 1 ⇒ outdeg_K(y) ≥ (ρ - 1 - j)_+`) for `(3,3,2)` (`n_K=6`), `(4,3,3)` (`n_K=7`), `(4,4,3)` (`n_K=10`), `(5,3,4)` (`n_K=8`), `(5,4,4)` (`n_K=11`), `(5,5,4)` (`n_K=14` timeout at 20s; `n_K=15` SAT in 0.41s, layers `[5, 5, 3, 2]`).
  - **Refuted** naive single-root in-ball deletion in `H = {v} ∪ K` keeping `v` (`hits_H = 0` on `(3,3,2)`, `(4,3,3)`, `(5,4,4) n_K=12`, `(5,5,4) n_K=15`), while inside `K` keeping `≥ 1` vertex of `X`, in-ball deletion succeeded `11..32` times on every tested extremal core.
- **Next:** Crack the all-`(q, ρ, T)` **Strongly Connected Core Obstruction** (or equivalent all-`t` `(SL_0)` / `VGL` / `CLGL` proof) to build `kn_GradedLinear.lean`.

---

## 2026-12-01 (Entry 2) — Step 1/2 equivalence `§2 ⇔ (SL_0)`, strengthened candidates (`VGL`, `SGL_q`, `CLGL`), and full control-family + CP-SAT verification

- **Files:** [kn_sl0_solver.py](kn_sl0_solver.py), [kn_test_candidates.py](kn_test_candidates.py), [kn_test_clgl.py](kn_test_clgl.py), [kn_sl0_layered.py](kn_sl0_layered.py), [kn_test_controls.py](kn_test_controls.py)
- **Proved on paper:**
  1. **Exact equivalence `§2 ⇔ (SL_0)`:** The linear graded ball law §2 (all `q, ρ ≤ q, T ≤ q - 1`) is logically equivalent to the closed-ball surplus law `(SL_0)`: for every `q`-free closed ball `W = ball_W(v, t)` (`1 ≤ t ≤ q - 2`, `t < ρ ≤ q`, `1 ≤ d ≤ ρ - t`) with `dist(v, y) = i < t ⇒ outdeg_W(y) ≥ ρ - i` and `dist(v, y) = t ⇒ outdeg_W(y) ≥ d`, `|W| ≥ 1 + ∑_{i < t} (ρ - i) + d`. (`⇐` is `fa_SurplusPotential.surplus_potential`; `⇒` attaches `(ρ - t) - d` sinks to `L_t` without creating cycles, giving a `§2` instance at `T = t + 1 ≤ q - 1`.)
  2. **`(SL_0)` at `t = 1` (all `q, ρ ≤ q, d ≥ 1`)** and **`SGL_q` at `T = 1` (all `q, ρ ≤ q, S ≠ ∅`)**: `d = 1` gives `≥ q + 1`; `d ≥ 2` gives `≥ 2q + 1` via `BRq3.corB`.
  3. **`(SL_0)` at `t = 2, d = 1` (all `q ≥ 4, ρ ≤ q`)**: via a simple directed cycle `C` (`|C| = L ≥ q + 1`, each `x ∈ C` has `≤ L - q` out-neighbors in `C`) and sink peeling on `U = W' \ C`.
  4. **`(SL_0)` whenever a terminal SCC `K ⊆ L_t` (all `q, ρ, t, d ≥ 1`)**: `|B_{t-1}| + |K|` with `|K| ≥ q + 1` (`d = 1`) or `|K| ≥ 2q + 1` (`d ≥ 2`, `corB`).
  5. **Generalized Strong-Component Lemma:** For any nontrivial strongly connected `q`-free `K`, any `u ∈ K`, and any `s ≤ q - 1`, `|K| ≥ |ball_K(u, s)| + (q - s)`.
  6. **Refuted naive head-credit (`|ball(x, T - 1)| ≥ γ + |ball(x, T - 1) ∩ (X \ {x})|`):** **refuted** on the tight Case 2 family `C_{q+1} + A` (`∀ q ≥ 3`), where `ball(c_0, q - 2)` contains `q - 2` other heads of `X` yet `|ball(c_0, q - 2)| = γ + (q - 3)`.
- **Three unrefuted strengthened candidates (**solver-supported**, 0 violations across all 79 control graphs — `TT`, `C_{q+1}+A`, `qq1`, 47 clump-wave controls, and all 5 dip-ladder carry witnesses & their `H = punct(0, k)` induced subgraphs — and 0 CP-SAT violations):**
  1. **`VGL` (Vertex-wise 1-Lipschitz potential):** For `QFree D H q`, `p : H → ℕ` with `∀ x ∈ H, p(x) ≤ q`, `x → y ⇒ p(x) ≤ p(y) + 1`, `m < p(x) ⇒ outdeg_H(x) ≥ p(x)`: `|H| ≥ 1 + ∑_{k = m + 1}^{\max p} k` (even for `m = 0, ρ = q`, i.e., `T = q`! CP-SAT INFEASIBLE below bound for `(3,3,0), (3,3,1), (4,4,0), (4,4,1), (4,3,0), (5,4,0)`).
  2. **`SGL_q` (Set-graded linear law):** For `QFree D H q`, nonempty `S ⊆ H`, `ρ ≤ q`, `T ≤ q - 1`, `dist(S, y) = i < T ⇒ outdeg_H(y) ≥ (ρ - i)_+`: `|ball_H(S, T)| ≥ min(|S|, q) + ∑_{i < T} (ρ - i)_+` (note `min(|S|, ρ + 1)` is **refuted** at `T = 1, ρ = q, S = C_{q+1}`; `min(|S|, q)` has 0 CP-SAT violations on all 14 resolved `(q, ρ, T, |S|)` cells up to `q = 5`).
  3. **`CLGL` (Cyclic linear graded ball law):** If `ball_H(v, T)` contains ANY directed cycle, `|ball_H(v, T)| ≥ 1 + q + ∑_{i = 1}^{T - 1} (ρ - i)_+` (matches `n_min(Case 2) = bound + (q - ρ)` across every resolved Case 2 cell in Entry 1; 0 CP-SAT violations on all 10 resolved cells up to `(6, 3, 5)`; tight on `C_{q+1}+A`, `qq1`, `dip-0-H(k=3)`, `dip-1-H(k=3)`).
  4. **Closed-ball `(SL_0)` CP-SAT sweep:** 0 violations on all resolved cells including `(5,5,2,1..3)`, `(6,6,2,1..2)`, and **all 15 layer shapes of `(5, 5, t = 3, d = 1)` at `n = 13` proved INFEASIBLE** via `kn_sl0_layered.py`.
- **Next:** Find the all-`(q, ρ, T)` paper proof of §2 (via `VGL`, `SGL_q`, `CLGL`, or `(SL_0)`), then formalize `kn_GradedLinear.lean`.

---

## 2026-12-01 (Entry 1) — Step 1 Case 2 CP-SAT sweep (`q = 3..6`)

- **Status:** **solver-supported**
- **File:** [kn_case2_solver.py](kn_case2_solver.py)
- **Statement checked:** Target statement of `PLAN_A_strip_kernel.md` §2 restricted to **Case 2** (every `x ∈ X = N⁺(v)` reaches some `x' ∈ X \ {x}` within `T - 1` steps):
  for a `q`-free digraph `H = ball(v, T)` with `ρ ≤ q`, `T ≤ q - 1`, and `dist(v, y) = i < T ⇒ outdeg_H(y) ≥ (ρ - i)_+`, check `|ball(v, T)| ≥ bound(ρ, T) := 1 + ∑_{i < T} (ρ - i)_+` and find the minimum feasible order `n_min` in Case 2.
- **Results (15s timeout per `(q, ρ, T, n)`):**
  - `(3, 3, 2)`, `bound = 6`: `n = 5` **INFEASIBLE** (0.02s); `n_min = 6` (**slack = 0**). Layers `[1, 4, 1]`, `|X| = 4 = q + 1`, `X` is a 4-cycle `C_4` with each vertex pointing to the single sink in layer 2.
  - `(4, 3, 3)`, `bound = 7`: `n = 6, 7` **INFEASIBLE**; `n_min = 8` (**slack = +1**). Layers `[1, 3, 3, 1]`, `|X| = 3`, 5-cycle through `X` with legs `[2, 1, 2]`.
  - `(4, 4, 3)`, `bound = 10`: `n = 9` **INFEASIBLE** (0.12s); `n_min = 10` (**slack = 0**). Layers `[1, 4, 3, 2]`, `|X| = 4 = ρ`, outdegs `[[4], [3,3,3,3], [3,2,2], [0,0]]`, a single 5-cycle through `X` with legs `[1, 1, 1, 2]` (4 vertices in layer 1, 1 vertex in layer 2). Notably, every `x ∈ X` has `|ball(x, 2)| = 7 = γ + 1`, and **every BFS ball `B_0, B_1, B_2, B_3` has an internal sink (`d = 0`)**.
  - `(5, 3, 4)`, `bound = 7`: `n = 6, 7, 8` **INFEASIBLE**; `n_min = 9` (**slack = +2**). Layers `[1, 6, 1, 1, 0]`, `|X| = 6 = q + 1`.
  - `(5, 4, 4)`, `bound = 11`: `n = 10` **INFEASIBLE** (1.63s); `n = 11` UNKNOWN (15s).
  - `(5, 5, 4)`, `bound = 15`: `n = 14` UNKNOWN (15s); `n = 15` **OPTIMAL (slack = 0)** (0.66s). Layers `[1, 6, 3, 3, 2]`, `|X| = 6 = q + 1`, `X` is a 6-cycle `C_6`, outdegs `[[6], [4^6], [3^3], [2,3,2], [0,1]]`.
  - `(6, 3, 5)`, `bound = 7`: `n = 6..9` **INFEASIBLE**; `n_min = 10` (**slack = +3**). Layers `[1, 3, 4, 1, 1, 0]`, `|X| = 3`, legs `[1, 2, 4]` (sum 7).
  - `(6, 4, 5)`, `bound = 11`: `n = 10` **INFEASIBLE** (1.75s); `n = 11` UNKNOWN (15s).
  - `(6, 5, 5)`, `bound = 16`: `n = 15, 16` UNKNOWN (15s).
- **Key structural discovery (tight Case 2 family for every `q ≥ 3`):**
  Case 2 achieves **exact equality (`slack = 0`)** for EVERY `q ≥ 3` at `ρ = q, T = q - 1`: take `v → C_{q+1}` (a `(q+1)`-cycle in layer 1), each vertex of `C_{q+1}` having `1` cycle arc plus `q - 2` arcs to an acyclic chain of layers of sizes `q - 2, q - 2, q - 3, ..., 2` (total `1 + (q+1) + (q-2) + (q-2) + (q-3) + ... + 2 = 1 + q + (q-1) + ... + 2 = q(q+1)/2`).
  Moreover, in this tight family, `B_1 = {v} ∪ C_{q+1}` has minimum internal degree `d = 1` and exact size `|B_1| = 1 + q + 1 = 1 + f(0) + min(1, f(1))`, saturating the closed-ball surplus law `(SL_0)` of `fa_SurplusPotential.lean`.
- **Next:** Inspect the exact tight Case 2 graphs, resolve `(5, 5, 4)` at `n = 14` and `(6, 5, 5)`, and run a dedicated CP-SAT sweep on the closed-ball surplus law `(SL_0)` (both verifying no counterexample and finding minimal closed-ball configurations for `t ≥ 2`).
