# Future Generalization Candidates & Anti-Regression Standards

## Completed Generalizations (Eliminated from `main`)

**325 subsumed/single-case `.lean` files (105,774 lines)** have been generalized and removed from the Capstone import closure (on top of the 4,915 dead non-capstone files archived to `archive/full-corpus-20261204`):

| Eliminated Group | Files Cut | Replacement |
|---|---:|---|
| `checkpoints/r10_20261128/` (all 50 files) & 191 `checkpoints/laws_external_20261130/` files | 241 | Subsumed by `checkpoints/above_diagonal/AboveDiagonalAll.lean` (`r ≤ q`) + dropped 0-hit `CatalogSyncOrderLaws.lean` |
| `checkpoints/kernel_20261201/` (`PublicPairBoost`, `kn_PairBoost*`, `PublicGradedKernel`, `kn_GradedKernelBase`, 34 `v2certs/Direct*` & `Exc*`) | 39 | Replaced `CHRootExclusions.Gate.pairCubic` directly with `LeanCH.Results.above_diagonal_all`; kept only `v2certs/Defs.lean` for `docs/CoverageMap.lean` |
| `checkpoints/fisher_ssnc/` (`FiveTriangle` + `FiveEval0..7`, `CdfDistFlag*`, `CdfVarianceFlag*`) | 16 | Strictly subsumed by `FlagSOSN6T4_17_50.triangle_17_50` (`17 * n ≤ 50 * r`) |
| `LeanCH/CompromiseNine*.lean` (9 files) + `LeanCH/CompromiseTenSubsetCount.lean` + `CompromiseTenTransfer.lean` | 11 | Strictly subsumed by `FlagSOSN6T4_17_50.triangle_17_50_pred` (`17 * (n - 1) ≤ 50 * r`, closing all `q = 3, 1 ≤ r ≤ 17`) |
| `checkpoints/shen_extension/` subsumed above-diagonal strip stacks (`FifthStripAllEven`, `WindowSchedule`, `TightWindow`, `CumulativeDeficitSharp`, `SixthStripSharp`, `CatalogSyncOrderLaws`, `CompromiseTenTransfer`, etc.) | 9 | Subsumed by `AboveDiagonalAll.lean` (unused `PublicResults` strip wrappers removed) |
| `LeanCH/BR/` (`Triangle24`, `CH8`, `CH8Local`, `Reg24`, `Reg24Eight`) | 5 | `triangle24` & `nonedgeRatio` proved directly from `FlagSOS.triangle_17_50_pred`; `minOut_mono` moved to `LeanCH/BR/SmallBR.lean` |
| `checkpoints/pair_count_20261130/` (all 3 files) | 3 | Subsumed by `AboveDiagonalAll.lean` |
| `checkpoints/dist_flag_univ_20261203/DistFlagUniv_q3*` | 2 | Strictly subsumed by `FlagSOSN6T4_17_50.triangle_17_50` |

Additionally, `checkpoints/gate6/DegreeSevenShell.lean` (`induced_size`) and `checkpoints/shen_extension/PairPowerTransfer.lean` were decoupled from `PublicResults.lean`.

---

## Remaining Generalization Candidates (1,667 `.lean` files total)

1. **`AboveDiagonal/Core.lean` ↔ `PublicResults.lean` circularity (Tier 2, ~29 files / ~7k lines):**
   - `checkpoints/above_diagonal/Core.lean` imports `PublicResults.lean` ONLY for `above_top_strip` (`2 * r - 6 < q`) and the **10 above-diagonal base pairs** (`6 ≤ r ≤ 9, r ≤ q ≤ 2 * r - 6`).
   - Also `WideTopExcursion.lean` imports `R10FlatDiagonal.lean` only for ~250 lines of `DiagH`/`above`/`Near` BFS helpers.
   - Decoupling both makes `checkpoints/above_diagonal/` self-contained and lets `CHRuleCatalogCore.RemainingOrders`, `CHRootExclusionsCore` strip gates, and `FourthStrip*`/`FifthStrip*`/`SixthStripTraffic`/`CumulativeDeficitTensor` collapse to 1-line `omega` calls on `q < s`.
2. **Subdiagonal `r ≤ 9` singletons (~62 files / ~16k lines):**
   - `r = 9` exact-top singletons (`ThirtySix`, `NineFive`, `Close54`, `Close62`, `Close63`, `Close72`) and subdiagonal `dot_tensor_research` (`r = 6, 7, 8` at `q < r`).
   - Enter `Capstone.lean` ONLY via `PrefixPromotion.floor_ten : 10 ≤ s` and `CompletedDegreeClimb`. Unifying the 4 exact-top files into one parameterized `ExactTopRegularObstruction (q r : ℕ)` generalizes directly to `r = 10`.
3. **Fixed-`q` distance-flag certificates (`q = 4, 5, 6, 7, 8`):**
   - `q = 4` (`21/80`), `q = 5` (`43/200`), `q = 6` (`9/50`), `q = 7` (`161/1000`) genuinely beat all-`q` `OutdegreeGrowth` on subdiagonal cells.
   - `DistFlagN3_q8` (`29/200`, `n / r ≤ 6.8966 < 7 = q - 1`) is vacuous on root `q = 8` CH instances (only tightens induced subgraph bounds above `OutdegreeGrowth`).
4. **Dead `Capstone.lean` local hypotheses & `compare_frontier.py` modernization (Tier 3):**
   - Lines 421–1254 (`prefer_ch_descent ... retaining { ... }`) are retained solely because `CHContextCatalog.collect` harvests witness constructions from the `retaining` fallback; audit which harvested lemmas actually fire on the 16 open leaves before pruning.

---

## Standing Anti-Trap Guards Enforced by CI

Every push and PR is automatically gated by `tools/build_capstone.py`, `lakefile.toml`, and `checkpoints/shen_extension/check_regressions.sh`:
- **No implicit variables:** `autoImplicit = false` and `relaxedAutoImplicit = false` globally (`lakefile.toml` + every checkpoint + every regression test).
- **No unspaced operator / matroid-minor tokenization hazards:** `weak.linter.style.whitespace = true` globally + full-import `Lean.Parser.testParseFile` of `Capstone.lean` with `-DwarningAsError=true`.
- **No deprecated APIs:** `-Dlinter.deprecated=true` globally with build failure on any deprecated warning (`--fail-on-warnings`).
- **No soundness or linter escapes:** `--check-clean` rejects `sorry`, `admit`, `native_decide`, `axiom`, and `set_option` overrides disabling `autoImplicit=false`, `linter.style.whitespace`, `linter.deprecated`, or `warningAsError`.
- **No orphan or retired files:** `--check-clean` fails if any `.lean` file sits outside the Capstone + `RunCHRuleCatalog` + `CoverageMap` + regression closure or reintroduces a retired singleton path.
