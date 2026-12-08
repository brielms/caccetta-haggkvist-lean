# Caccetta–Häggkvist in Lean

**Conjecture (open):** every loopless digraph on `n ≥ 1` vertices with minimum outdegree `r ≥ 1` has a directed cycle of length at most `q = ⌈n / r⌉`.

Every theorem below is formally verified in Lean 4 with **zero `sorry`**, **zero `native_decide`**, and axioms strictly within `[propext, Classical.choice, Quot.sound]`, pinned by `#guard_msgs`. Proof details are in the accompanying paper ([`paper/main.pdf`](paper/main.pdf) · [LaTeX source](paper/main.tex)); this README indexes the main verified entry points.

---

## Proved Caccetta–Häggkvist regions

| Region | Verified range | Entry point |
|---|---|---|
| **Above the diagonal** | 100% closed for every `r ≥ 1` and `n ≥ r² − r + 1` (`q = ⌈n / r⌉ ≥ r`, 0 open cells) | [`AboveDiagonalAll.lean`](checkpoints/above_diagonal/AboveDiagonalAll.lean) |
| **First subdiagonal** | 100% closed unconditionally for every `q ≥ 1` (`r = q + 1`, 0 open cells) | [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean) |
| **Second subdiagonal** | Closed unconditionally for every `q ≥ 65` (`r = q + 2`, odd & even, zero lookup tables, `chdegAt_subdiag2_ge_65`; plus `1 ≤ q ≤ 7`; finite gap `8 ≤ q ≤ 64`) | [`UniformSubdiagDelta.lean`](checkpoints/subdiagonal/UniformSubdiagDelta.lean) · [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean) |
| **Third subdiagonal** | Closed unconditionally for every odd `q ≥ 77` and every even `q ≥ 304` (full tail `q ≥ 304` odd & even, `chdegAt_subdiag3_odd_ge_77`, `chdegAt_parabolic_tent_even_23`; plus `1 ≤ q ≤ 6`) | [`TentKernelEvenCone.lean`](checkpoints/subdiagonal/TentKernelEvenCone.lean) · [`TiltedBallWalkQ3Odd.lean`](checkpoints/subdiagonal/TiltedBallWalkQ3Odd.lean) · [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean) |
| **Even parabolic subdiagonal cone** | Closed unconditionally for every even `q ≥ 304` and every `Δ ≥ 3` with `(24Δ − 4)(Δ − 1) < q + Δ − 1` (`r = q + Δ`: all even `Δ = 3, 4` from `q ≥ 304`, `Δ = 5` from `q ≥ 462`, cone `Δ ≲ 0.204 √q`, zero `Real.log` / lookup tables) | [`TentKernelEvenCone.lean`](checkpoints/subdiagonal/TentKernelEvenCone.lean) · [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean) |
| **Small degrees** | All orders `n ≥ 1` for `1 ≤ r ≤ 9` | [`PublicResults.lean`](checkpoints/shen_extension/PublicResults.lean) |
| **Cutoff `q = 3` finite orders** | `17(n − 1) ≤ 50r` (all `n ≤ 3r` for `r ≤ 17`, and `n ≤ 53` at `r = 18`; `n = 54` open) | [`FlagSOSN6T4_17_50.lean`](checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50.lean) |
| **All-`q` weighted growth** | `1 + R(2m + 1) δ⁺ ≤ n` with `R(2m + 1) = 2^(1/m) / (2^(1/m) − 1)`, `m = ⌊q / 2⌋ ≥ 1` | [`AllQGrowth.lean`](checkpoints/fisher_ssnc/AllQGrowth.lean) · [`OutdegreeGrowth.lean`](checkpoints/fisher_ssnc/OutdegreeGrowth.lean) |
| **Even-`q` two-layer growth** | Strictly improves `AllQGrowth` for every even `q = 2m ≥ 6` (`d^m = 2d² − 4d + 4`, via vendored Seymour) | [`TwoLayerEvenGrowth.lean`](checkpoints/breakthroughs_20261207/TwoLayerEvenGrowth.lean) |
| **Shortcut-free, regular & Seymour-free CH** | Unconditional all-`q`, all-`r` non-regular shortcut-free CH (`q r < n`), regular `CH(3, r = 3, 4)` + `Log-CBQ` / Average Seymour, and Seymour-free `CH(3, 4)` (`13 ≤ n`) | [`WholePieGlobalBounds.lean`](checkpoints/breakthroughs_20261207/WholePieGlobalBounds.lean) · [`WholePieClosures.lean`](checkpoints/breakthroughs_20261207/WholePieClosures.lean) · [`GlobalCirculationBounds.lean`](checkpoints/breakthroughs_20261207/GlobalCirculationBounds.lean) |
| **Extremizer-class closure** | All `(q, r)` on digraphs with modular terminal cyclic clusters and twin-closed walk-sink out-forks | [`ClusterNonModularity.lean`](checkpoints/graph_classes_20261130/ClusterNonModularity.lean) |
| **Full conjecture status** | [Capstone](checkpoints/shen_extension/Capstone.lean) replay leaves [16 open Lean contexts](evidence/README.md) | [`evidence/README.md`](evidence/README.md) |

## Verified subdiagonal & quadratic infrastructure

Intermediate ball-growth floors and general frameworks verified in Lean (prerequisite machinery — these do **not** by themselves close open `(q, r)` CH cells):

| Infrastructure | Scope | Entry point |
|---|---|---|
| **Uniform `Δ`-subdiagonal floor** | `rootStratDelta_floor` for all `1 ≤ Δ`, `q ≥ 65`, `57 + 4Δ ≤ q` (`r ≤ 1.25 q`) via sink-SCC peeling | [`UniformSubdiagDelta.lean`](checkpoints/subdiagonal/UniformSubdiagDelta.lean) |
| **1-bit `Δ`-tilted ball-walk engine** | General-`Δ` discharging across `3 ≤ Δ ≤ q / 4` (odd `q ≥ 15` & even `q ≥ 50`) | [`TiltedBallWalkDelta.lean`](checkpoints/subdiagonal/TiltedBallWalkDelta.lean) |
| **Route-1B conservation & even `r = q + 3` kernel** | Geometric-potential step-in conservation (`geom_potential_step_in_bound`) and symmetric even-`q` discharging (`ballWalk_tilted_q3_even_ge_6000`) | [`Route1BConservation.lean`](checkpoints/subdiagonal/Route1BConservation.lean) · [`EvenSubdiag3.lean`](checkpoints/subdiagonal/EvenSubdiag3.lean) |
| **Parabolic backward-jump & tent-kernel engine** | General-`Δ` `strong_dropBase_firewall`, log-free weighted tent-kernel redistribution (`TentKernelCore/Walk/Redist/ReachB2`), and unified `no_sinkSCC_nonfan_dip_contra_gen` | [`TentKernelParabolic.lean`](checkpoints/subdiagonal/TentKernelParabolic.lean) · [`TentKernelReachB2Walk.lean`](checkpoints/subdiagonal/TentKernelReachB2Walk.lean) · [`ParabolicBackwardJump.lean`](checkpoints/subdiagonal/ParabolicBackwardJump.lean) |
| **Subdiagonal collar floor** | Ball-growth floor `pLin` for `70 r² < q³` (`r ≥ q + 2`, crosses `r = 2q` at `q ≥ 281`) and `r = q + 2` (`q ≥ 65`) | [`ParabolaCollarRelV.lean`](checkpoints/subdiagonal/ParabolaCollarRelV.lean) |
| **Ball-quadratic & Turán form** | Weighted pair law, ring induction (`chdegAt_layered_ring`), degree-2 rigidity, and Motzkin–Straus Turán-form equivalence | [`BallQuadratic.lean`](checkpoints/subdiagonal/BallQuadratic.lean) · [`BallQuadraticBridge.lean`](checkpoints/subdiagonal/BallQuadraticBridge.lean) · [paper §8](paper/sections/08_ball_quadratic.tex) |
| **All-depth No-Acyclic-Drop (`NAD-EXACT`)** | Zero-table symbolic Pascal proof across `q ≥ 6, 1 ≤ r ≤ 2q − 4, k ≤ ⌊q / 2⌋ + 1`, cyclic-top `first_drop_is_minFan` dichotomy, depth-3 quadratic `q(q − 2) ≤ 2(r − 1)` and arbitrary-bloat bounds | [`NoAcyclicDropAllDepth.lean`](checkpoints/breakthroughs_20261207/NoAcyclicDropAllDepth.lean) · [`NoAcyclicDrop.lean`](checkpoints/breakthroughs_20261207/NoAcyclicDrop.lean) |
| **All-`Δ` fan-target zero-backarc** | Uniform all-parity Pillar 1 for all `Δ ≥ 2, 14Δ ≤ q` (all `z₀ ∈ L_j`) plus tight `Δ = 2..6` (`q ≥ 11, 24, 38, 51, 64`) | [`FanTargetZeroBackarcAllDelta.lean`](checkpoints/breakthroughs_20261207/FanTargetZeroBackarcAllDelta.lean) |
| **Whole-pie Bregman, `Log-CBQ` & canonical flow** | Exact forward–backward KL & Pythagorean Bregman decomposition, `HALF A`/`HALF B`/`Log-UC_k` all-`q` reductions, `S2-CH_k` & `Geom-S2-CH_k` (tournaments, TTF, shortcut-free, `Δ⁺ ≤ 2`), `reg3`/`reg4` `Log-CBQ`, all-`r` telescoping 3rd-neighborhood bound, and tournament `P_big` canonical load `≤ 1/2` | [`WholePieGlobalBounds.lean`](checkpoints/breakthroughs_20261207/WholePieGlobalBounds.lean) · [`WholePieClosures.lean`](checkpoints/breakthroughs_20261207/WholePieClosures.lean) |
| **Circulation–entropy, `χ²` ball-quadratic & `UC_k`** | TTF `T1–T4` (arbitrary in-degree), algebraic `χ²` Walk Ball-Quadratic law, all-`k` shortcut-free `INREG-SD_{k+2}`, `UC_{q−1} ⟹ CH(q, ∀r)` reduction, `I_loc ↔ Idea 4` identity, oriented `E_μ[d⁻ + d^{--}] ≥ 2`, `Δ⁺/Δ⁻ ≤ 2` and tournament domination laws | [`CirculationEntropy.lean`](checkpoints/breakthroughs_20261207/CirculationEntropy.lean) · [`GlobalCirculationBounds.lean`](checkpoints/breakthroughs_20261207/GlobalCirculationBounds.lean) · [`UniversalSecondIn.lean`](checkpoints/breakthroughs_20261207/UniversalSecondIn.lean) |
| **Universal local conservation & looped ring** | `H1.1` / `H1.2+` local conservation for arbitrary `r ≥ 1, e₂ ≥ 0` and Titu-lemma looped-ring ball-quadratic inequality for all `q ≥ 1` | [`UniversalLocalConservation.lean`](checkpoints/breakthroughs_20261207/UniversalLocalConservation.lean) · [`LoopedRingBallQuad.lean`](checkpoints/breakthroughs_20261207/LoopedRingBallQuad.lean) |

---

## Exact finite-order bounds (`3 ≤ q ≤ 8`)

| Cutoff `q` | Verified threshold (`r / n`) | Order cutoff (`n / r`) | Target (`1 / q`) | Lean entry point |
|---|---|---|---|---|
| `q = 3` | `(17 / 50)(1 − 1 / n)` (`r ≥ 1`) | `50 / 17 + 1 / r` | `1 / 3` | [`FlagSOSN6T4_17_50.lean`](checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50.lean) |
| `q = 3` | `171 / 500 = 0.342` (5-vertex, all `n`) | `2.92398` | `1 / 3` | [`FiveBound.lean`](checkpoints/fisher_ssnc/FiveBound.lean) |
| `q = 4` | `21 / 80 = 0.26250` | `3.8095` | `0.25000` | [`PublicDistFlagN4.lean`](checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean) |
| `q = 5` | `43 / 200 = 0.21500` | `4.6512` | `0.20000` | [`PublicDistFlagUniv.lean`](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean) |
| `q = 6` | `9 / 50 = 0.18000` | `5.5556` | `0.16667` | [`PublicDistFlagUniv.lean`](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean) |
| `q = 7` | `161 / 1000 = 0.16100` | `6.2112` | `0.14286` | [`DistFlagN3_q7.lean`](checkpoints/flag_sos_20261202/DistFlagN3_q7.lean) |
| `q = 8` | `29 / 200 = 0.14500` | `6.8966` | `0.12500` | [`DistFlagN3_q8.lean`](checkpoints/flag_sos_20261202/DistFlagN3_q8.lean) |

---

## Coverage maps

![Caccetta–Häggkvist Lean 4 proved regions across (q, r): above diagonal and first subdiagonal 100% closed, second subdiagonal q ≥ 65 closed, third subdiagonal odd q ≥ 77 and all q ≥ 304 closed, even parabolic cone Δ ≥ 3 from q ≥ 304, small degrees 1 ≤ r ≤ 9, and q = 3 through r ≤ 17](docs/frontier-q-r.svg)

![Who closes each order n, by cutoff q = ⌈n/r⌉ and degree r (r = 1..12)](docs/coverage-q-r.svg)

Certified by [`CoverageMap.lean`](docs/CoverageMap.lean) ([interactive map](docs/coverage.html)).

---

## Additional verified modules

<details>
<summary><strong>Module index (subdiagonal, weighted laws, digraph classes, notes)</strong></summary>

- **Above-diagonal & strip extensions:** [`AboveDiagonalAll.lean`](checkpoints/above_diagonal/AboveDiagonalAll.lean), [`PublicResults.lean`](checkpoints/shen_extension/PublicResults.lean).
- **Subdiagonal engine & sparse deletion:** [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean), [`TentKernelEvenCone.lean`](checkpoints/subdiagonal/TentKernelEvenCone.lean), [`TentKernelParabolic.lean`](checkpoints/subdiagonal/TentKernelParabolic.lean), [`TentKernelReachB2Walk.lean`](checkpoints/subdiagonal/TentKernelReachB2Walk.lean), [`TentKernelReachB2.lean`](checkpoints/subdiagonal/TentKernelReachB2.lean), [`TentKernelRedistWalk.lean`](checkpoints/subdiagonal/TentKernelRedistWalk.lean), [`TentKernelRedist.lean`](checkpoints/subdiagonal/TentKernelRedist.lean), [`TentKernelWalk.lean`](checkpoints/subdiagonal/TentKernelWalk.lean), [`TentKernelCore.lean`](checkpoints/subdiagonal/TentKernelCore.lean), [`GeneralSubdiagAll.lean`](checkpoints/subdiagonal/GeneralSubdiagAll.lean), [`UniformSubdiagDelta.lean`](checkpoints/subdiagonal/UniformSubdiagDelta.lean), [`Subdiag3Struct.lean`](checkpoints/subdiagonal/Subdiag3Struct.lean), [`TiltedBallWalkQ3Odd.lean`](checkpoints/subdiagonal/TiltedBallWalkQ3Odd.lean), [`Route1BConservation.lean`](checkpoints/subdiagonal/Route1BConservation.lean), [`EvenSubdiag3.lean`](checkpoints/subdiagonal/EvenSubdiag3.lean), [`EvenSubdiag3Uncond.lean`](checkpoints/subdiagonal/EvenSubdiag3Uncond.lean), [`TiltedBallWalkDelta.lean`](checkpoints/subdiagonal/TiltedBallWalkDelta.lean), [`ParabolicBackwardJump.lean`](checkpoints/subdiagonal/ParabolicBackwardJump.lean), [`ParabolaCollarRelV.lean`](checkpoints/subdiagonal/ParabolaCollarRelV.lean), [`BallQuadratic.lean`](checkpoints/subdiagonal/BallQuadratic.lean), [`BallQuadraticBridge.lean`](checkpoints/subdiagonal/BallQuadraticBridge.lean), [`Order.lean`](checkpoints/subdiagonal/Order.lean), [`FanRing.lean`](checkpoints/subdiagonal/FanRing.lean), [`FanRingOne.lean`](checkpoints/subdiagonal/FanRingOne.lean), [`ExteriorExcursion.lean`](checkpoints/subdiagonal/ExteriorExcursion.lean), [`CycleSpliceDescent.lean`](checkpoints/subdiagonal/CycleSpliceDescent.lean).
- **Weighted neighborhood laws & certificates:** [`checkpoints/fisher_ssnc/README.md`](checkpoints/fisher_ssnc/README.md), [`FiveResults.md`](checkpoints/fisher_ssnc/FiveResults.md), [`CdfResults.md`](checkpoints/fisher_ssnc/CdfResults.md), [`Pivot.md`](checkpoints/fisher_ssnc/Pivot.md), [`ReductionResults.md`](checkpoints/fisher_ssnc/ReductionResults.md).
- **Zero-table structural & global circulation modules:** [`WholePieGlobalBounds.lean`](checkpoints/breakthroughs_20261207/WholePieGlobalBounds.lean), [`WholePieClosures.lean`](checkpoints/breakthroughs_20261207/WholePieClosures.lean), [`NoAcyclicDropAllDepth.lean`](checkpoints/breakthroughs_20261207/NoAcyclicDropAllDepth.lean), [`NoAcyclicDrop.lean`](checkpoints/breakthroughs_20261207/NoAcyclicDrop.lean), [`FanTargetZeroBackarcAllDelta.lean`](checkpoints/breakthroughs_20261207/FanTargetZeroBackarcAllDelta.lean), [`TwoLayerEvenGrowth.lean`](checkpoints/breakthroughs_20261207/TwoLayerEvenGrowth.lean), [`CirculationEntropy.lean`](checkpoints/breakthroughs_20261207/CirculationEntropy.lean), [`GlobalCirculationBounds.lean`](checkpoints/breakthroughs_20261207/GlobalCirculationBounds.lean), [`UniversalSecondIn.lean`](checkpoints/breakthroughs_20261207/UniversalSecondIn.lean), [`UniversalLocalConservation.lean`](checkpoints/breakthroughs_20261207/UniversalLocalConservation.lean), [`LoopedRingBallQuad.lean`](checkpoints/breakthroughs_20261207/LoopedRingBallQuad.lean).
- **Special digraph classes & cluster-tower obstructions:** [`ClusterNonModularity.lean`](checkpoints/graph_classes_20261130/ClusterNonModularity.lean), [`NoOutFork.lean`](checkpoints/graph_classes_20261130/NoOutFork.lean), [`GraphCover.lean`](checkpoints/graph_classes_20261130/GraphCover.lean), [`FlatDefectCollapse.lean`](checkpoints/graph_classes_20261130/FlatDefectCollapse.lean), [`EntryAndSlackDefect.lean`](checkpoints/graph_classes_20261130/EntryAndSlackDefect.lean), [`CleanParentIdentities.lean`](checkpoints/graph_classes_20261130/CleanParentIdentities.lean), [`MissedTargetReplay.lean`](checkpoints/gate6/MissedTargetReplay.lean).
- **Notes & counterexamples:** [`gd-counterexample.md`](docs/gd-counterexample.md), [`tensor_spectrum_feasibility.md`](docs/tensor_spectrum_feasibility.md), [`kn_REPORT.md`](checkpoints/kernel_20261201/kn_REPORT.md).

</details>

---

## Verify

```bash
lake exe cache get
bash checkpoints/shen_extension/check_capstone.sh --build-only
lake env lean checkpoints/above_diagonal/AboveDiagonalAll.lean
lake env lean checkpoints/subdiagonal/SubdiagonalAll.lean
lake env lean checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50.lean
lake env lean checkpoints/fisher_ssnc/FiveBound.lean
lake env lean checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean
lake env lean checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean
lake env lean checkpoints/flag_sos_20261202/DistFlagN3_q7.lean
lake env lean checkpoints/flag_sos_20261202/DistFlagN3_q8.lean
lake env lean checkpoints/graph_classes_20261130/ClusterNonModularity.lean
lake env lean checkpoints/shen_extension/PublicResults.lean
bash checkpoints/shen_extension/check_capstone.sh --replay   # exits 1: 16 open contexts
```

CI checks branches via `git push origin HEAD:verify/<name>` without touching `main`, publishing errors and `#guard_msgs` notices as public check-run annotations ([workflow](.github/workflows/replay.yml)). On `main`, the full capstone replay runs only when a file in its import closure changed ([`replay_inputs.py`](checkpoints/shen_extension/replay_inputs.py)).

Vendored Apache-2.0 proof: [notice](checkpoints/shen_extension/vendor/seymour/README.md).
