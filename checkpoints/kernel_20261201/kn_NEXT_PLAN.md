# Plan A & Above-the-Diagonal Roadmap (`kn_NEXT_PLAN.md`)

**Starting baseline (verified green on `main`, commit `c46b340`, CI runs `46935519147` & `46936618651`):**
- Above the diagonal ($q = \lceil n/r \rceil \ge r$): `from_degree_80` ($r \ge 80$), `above_diagonal_10` ($q \ge r + 10$), `cubic_region_80` ($80\,r^2 < q^3$), `strip_frontier_80` (**538** remaining $(q, r)$ cells / **20,878** orders for $r \ge 10$; closed **4,450 / 4,988** cells = **89.2%**).
- Plan A graded kernel (`PublicGradedKernel.lean`): 30 `#guard_msgs`-guarded generic theorems (ABCZ harmonic potential, linear/1-Lipschitz graded ball growth through $q/2 - O(\sqrt{q})$, $65/144\,q^2$, $19/24\,qr$ open ball, pivot contraction, vertex & power-graph blow-up transfer, graded boundary-bleed $B_K$).
- Working branch: `verify/strip-boost-v2` (branched off `origin/main` at `c46b340`).

---

## Track 1 (ACTIVE FIRST) — Crush the Remaining 538 Above-the-Diagonal Cells

**Goal:** Push `r ≥ 80`, `q ≥ r + 10`, `80·r² < q³` as far down as possible (target: `r ≥ 40` or lower, `q ≥ r + 6` or lower, or full diagonal closure) using general-in-$(q, r)$ structural upgrades — no per-order hacks.

**Concrete levers to diagnose & combine with `kn_PairBoost.lean`:**
1. **Inspect the exact failing `(k, e, N, x)` witnesses** across `r = 10..79` (`q ∈ [r, r + 9]`) to see what actually stops `kn_PairBoost` at `r = 79` and `q = r + 9`.
2. **Small-excess elimination (`e ≤ 4` and window prices):** couple `kn_PairBoost` with already-proved theorems in `checkpoints/laws_external_20261130/`:
   - `PublicFrontier.lean`: `one_unit_half_depth`, `two_unit_half_depth`, `peak_before_failure`
   - `PublicLevels.lean`: `local_window_no_dip`, `no_dip_height_four_prices` (`r ≥ 11`), `excursion_level_floor`, `geometric_level_floor`, `failure_pays_earlier_excess`
   - `PublicExcursion.lean`: `excursion_payment`, `history_before_all_tail_dip`, `single_return_triangle`, `puncture_deficit`
3. **Acyclic terminal shell & position-dependent pricing:** couple `rampBoost` with `PublicAssembly.lean` (`acyclic_shell_retained_order`, `position_pair_price`, `retained_suffix_order`, `ch_of_paired_checks`) — replacing the uniform `N.card - q` cheap-segment penalty when the terminal shell is acyclic, and charging internal excesses `X_i` at their exact ramp slope (`2r - d` on top `tcap` layers vs `r` below).
4. **Bootstrap our own `above_diagonal_10` / `from_degree_80` / `cubic_region_80` back into the engine:**
   - Replace `2 * d - 5 ≤ q` (`ExtCapstoneDegree.capstone_degree`) inside `ExtFloorDepth`, `ExtWideSegment`, `ExtResidualFloor.WidthCut`, and `kn_PairBoost` with **`CHdegAt q d` from `kn_PairBoost` itself** (`d ≤ q - 10`, `80 * d² < q³`, `80 ≤ d`)!
   - Check whether larger `d` (`d > (q + 5)/2`) unlocks deeper `WidthCut`, stronger `C = d * a - d - r`, or tighter `a`-step bounds (`a < q - k` / shorter in-ball radius `b < k` trading off with `a = q - b`!).
5. **Dual / reverse-graph & tighter `outR` / `inR` coupling:**
   - Check if `inBall` core-surplus can be combined with a shorter in-ball radius `b < k` (`inR` cut at depth `b`, `outR` at depth `k - j`) or with `outN` density on `bfs(k)` / `bfs(k + 1)`.
   - Formalize every surviving general-(q, r) improvement cleanly in Lean, verify locally + CI-green on `verify/strip-boost-v2`, update `README.md` + `docs/above-diagonal-q-r.svg`, and land on `main`.

---

## Track 2 (NEXT) — Close Full Plan A §2 (`kn_GradedLinear` to 100%) via the Lab 13 Domination Law

**Goal:** Prove `1 + ∑_{i < T} (ρ - i) ≤ |B_T(a)|` for all `ρ ≤ q`, `T ≤ q - 1` (and open constant-degree ball `1 + T * r ≤ |B_T(a)|` beyond `19/24 q r`).

**Method (using Colab High-RAM VM via `colab-cli` §5F detached):**
1. Inspect the actual integer strict out-dominating sets `S` (`|S| ≤ q`) and dual LP certificates on tight Lab 13 `QFree(g)` (`g ≥ t`) `(SL_0)` violators — including non-BFS graphs.
2. Test `QFree(q - 1)` vs `QFree(t)` at larger `q = 7, 8, 9` to confirm the exact structural invariant that forces `γ_int(W') ≤ q` (or `γ*_strict(W') ≤ q`).
3. Extract a constructive rule (greedy, topological/SCC-ordered, or potential-guided) producing `S` with `|S| ≤ q` (or rational weights `w` with `∑ w ≤ q·M`), contradicting `CHAt q 1` via `blowup_ch_implies_weighted_dom_gt` (`kn_GradedKernelBase.lean` Section 17).
4. Formalize in Lean and verify CI-green.

---

## Track 3 (AFTER TRACK 1 LANDS) — Register New General `(n, r, q)` Exclusions in Capstone Catalog & Replay

**Goal:** Equip all 16 open contexts in `checkpoints/shen_extension/Capstone.lean` with our strongest proved strip bounds (`from_degree_*`, `above_diagonal_*`, `cubic_region_*`) so every open leaf carries `s ≤ q → ...` automatically, then run one clean full capstone replay on `main`.
