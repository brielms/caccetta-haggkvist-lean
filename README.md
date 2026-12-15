# Caccetta–Häggkvist in Lean

**Conjecture (open):** every loopless digraph on `n ≥ 1` vertices with minimum outdegree `r ≥ 1` has a directed cycle of length at most `q = ⌈n / r⌉`.

Every theorem below is formally verified in Lean 4 with **zero `sorry`**, **zero `native_decide`**, and axioms strictly within `[propext, Classical.choice, Quot.sound]`, pinned by `#guard_msgs`. Proof details are in the accompanying papers — above the diagonal ([`paper/above_diagonal/upper_half_plane.pdf`](paper/above_diagonal/upper_half_plane.pdf) · [LaTeX source](paper/above_diagonal/upper_half_plane.tex)) and the subdiagonal frontier ([`paper/main.pdf`](paper/main.pdf) · [LaTeX source](paper/main.tex)); this README indexes the main verified entry points.

---

## Proved Caccetta–Häggkvist regions

| Region | Verified range | Entry point |
|---|---|---|
| **Above the diagonal** | 100% closed for every `r ≥ 1` and `n ≥ r² − r + 1` (`q = ⌈n / r⌉ ≥ r`, 0 open cells) | [`AboveDiagonalAll.lean`](checkpoints/above_diagonal/AboveDiagonalAll.lean) · [paper](paper/above_diagonal/upper_half_plane.pdf) |
| **First subdiagonal** | 100% closed unconditionally for every `q ≥ 1` (`r = q + 1`, 0 open cells) | [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean) |
| **Second subdiagonal** | Closed unconditionally for every `q ≥ 65` (`r = q + 2`, odd & even, zero lookup tables, `chdegAt_subdiag2_ge_65`; plus `1 ≤ q ≤ 7`; finite gap `8 ≤ q ≤ 64`) | [`UniformSubdiagDelta.lean`](checkpoints/subdiagonal/UniformSubdiagDelta.lean) · [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean) |
| **Third subdiagonal (odd `q`)** | Closed unconditionally for every odd `q ≥ 77` (`r = q + 3`, zero lookup tables, zero `TightPair`, `chdegAt_subdiag3_odd_ge_77`; plus `1 ≤ q ≤ 6`) | [`TiltedBallWalkQ3Odd.lean`](checkpoints/subdiagonal/TiltedBallWalkQ3Odd.lean) · [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean) |
| **Small degrees** | All orders `n ≥ 1` for `1 ≤ r ≤ 9` | [`PublicResults.lean`](checkpoints/shen_extension/PublicResults.lean) |
| **Cutoff `q = 3` (elementary, cert-free)** | All `n ≤ 47` (`n ≤ 3r`, `literal_CH3_through_47`), plus `n ≤ 83` (`n ≡ 2 mod 3`) and `n ≤ 121` (`n ≡ 1 mod 3`, `literal_CH3_of_rounded_orders`); zero certificates or lookup tables | [`PublicCH3Through47.lean`](checkpoints/ch3_through_47/PublicCH3Through47.lean) · [note](checkpoints/ch3_through_47/README.md) |
| **Cutoff `q = 3` (Flag-SOS)** | `17(n − 1) ≤ 50r` (all `n ≤ 3r` for `r ≤ 17`, and `n ≤ 53` at `r = 18`; `n = 54` open) | [`FlagSOSN6T4_17_50.lean`](checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50.lean) |
| **All-`q` weighted growth** | `1 + R(2m + 1) δ⁺ ≤ n` with `R(2m + 1) = 2^(1/m) / (2^(1/m) − 1)`, `m = ⌊q / 2⌋ ≥ 1` | [`AllQGrowth.lean`](checkpoints/fisher_ssnc/AllQGrowth.lean) · [`OutdegreeGrowth.lean`](checkpoints/fisher_ssnc/OutdegreeGrowth.lean) |
| **Extremizer-class closure** | All `(q, r)` on digraphs with modular terminal cyclic clusters and twin-closed walk-sink out-forks | [`ClusterNonModularity.lean`](checkpoints/graph_classes_20261130/ClusterNonModularity.lean) |
| **Full conjecture status** | [Capstone](checkpoints/shen_extension/Capstone.lean) replay leaves [16 open Lean contexts](evidence/README.md) | [`evidence/README.md`](evidence/README.md) |

## Verified subdiagonal & quadratic infrastructure

Intermediate ball-growth floors and general frameworks verified in Lean (prerequisite machinery — these do **not** by themselves close open `(q, r)` CH cells):

| Infrastructure | Scope | Entry point |
|---|---|---|
| **Uniform `Δ`-subdiagonal floor** | `rootStratDelta_floor` for all `1 ≤ Δ`, `q ≥ 65`, `57 + 4Δ ≤ q` (`r ≤ 1.25 q`) via sink-SCC peeling | [`UniformSubdiagDelta.lean`](checkpoints/subdiagonal/UniformSubdiagDelta.lean) |
| **1-bit `Δ`-tilted ball-walk engine** | General-`Δ` discharging across `3 ≤ Δ ≤ q / 4` (odd `q ≥ 15` & even `q ≥ 50`) | [`TiltedBallWalkDelta.lean`](checkpoints/subdiagonal/TiltedBallWalkDelta.lean) |
| **Subdiagonal collar floor** | Ball-growth floor `pLin` for `70 r² < q³` (`r ≥ q + 2`, crosses `r = 2q` at `q ≥ 281`) and `r = q + 2` (`q ≥ 65`) | [`ParabolaCollarRelV.lean`](checkpoints/subdiagonal/ParabolaCollarRelV.lean) |
| **Ball-quadratic & Turán form** | Weighted pair law, ring induction (`chdegAt_layered_ring`), degree-2 rigidity, and Motzkin–Straus Turán-form equivalence | [`BallQuadratic.lean`](checkpoints/subdiagonal/BallQuadratic.lean) · [`BallQuadraticBridge.lean`](checkpoints/subdiagonal/BallQuadraticBridge.lean) · [paper §8](paper/sections/08_ball_quadratic.tex) |

---

## Exact finite-order bounds (`3 ≤ q ≤ 8`)

| Cutoff `q` | Verified threshold (`r / n`) | Order cutoff (`n / r`) | Target (`1 / q`) | Lean entry point |
|---|---|---|---|---|
| `q = 3` | `(17 / 50)(1 − 1 / n)` (`r ≥ 1`) | `50 / 17 + 1 / r` | `1 / 3` | [`FlagSOSN6T4_17_50.lean`](checkpoints/flag_sos_20261202/FlagSOSN6T4_17_50.lean) |
| `q = 3` | `171 / 500 = 0.342` (5-vertex, all `n`) | `2.92398` | `1 / 3` | [`FiveBound.lean`](checkpoints/fisher_ssnc/FiveBound.lean) |
| `q = 3` | `(171351 / 500000)(1 − 1 / n) = 0.342702(1 − 1 / n)` (elementary, cert-free) | `500000 / 171351 + 1 / r` | `1 / 3` | [`PublicCH3Through47.lean`](checkpoints/ch3_through_47/PublicCH3Through47.lean) |
| `q = 4` | `21 / 80 = 0.26250` | `3.8095` | `0.25000` | [`PublicDistFlagN4.lean`](checkpoints/dist_flag_n4_20261203/PublicDistFlagN4.lean) |
| `q = 5` | `43 / 200 = 0.21500` | `4.6512` | `0.20000` | [`PublicDistFlagUniv.lean`](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean) |
| `q = 6` | `9 / 50 = 0.18000` | `5.5556` | `0.16667` | [`PublicDistFlagUniv.lean`](checkpoints/dist_flag_univ_20261203/PublicDistFlagUniv.lean) |
| `q = 7` | `161 / 1000 = 0.16100` | `6.2112` | `0.14286` | [`DistFlagN3_q7.lean`](checkpoints/flag_sos_20261202/DistFlagN3_q7.lean) |
| `q = 8` | `29 / 200 = 0.14500` | `6.8966` | `0.12500` | [`DistFlagN3_q8.lean`](checkpoints/flag_sos_20261202/DistFlagN3_q8.lean) |

---

## Coverage maps

![Caccetta–Häggkvist Lean 4 proved regions across (q, r): above diagonal and first subdiagonal 100% closed, second subdiagonal q ≥ 65 closed, third subdiagonal odd q ≥ 77 closed, small degrees 1 ≤ r ≤ 9, and q = 3 elementary n ≤ 47 (r ≤ 15; mod 3: 83, 121) + Flag-SOS r ≤ 17 (n ≤ 53)](docs/frontier-q-r.svg)

![Who closes each order n, by cutoff q = ⌈n/r⌉ and degree r (r = 1..12)](docs/coverage-q-r.svg)

Certified by [`CoverageMap.lean`](docs/CoverageMap.lean) ([interactive map](docs/coverage.html)).

---

## Additional verified modules

<details>
<summary><strong>Module index (subdiagonal, weighted laws, digraph classes, notes)</strong></summary>

- **Elementary `CH(3)` through order 47:** [`PublicCH3Through47.lean`](checkpoints/ch3_through_47/PublicCH3Through47.lean), [`RowOrders.lean`](checkpoints/ch3_through_47/RowOrders.lean), [`IntegralRows.lean`](checkpoints/ch3_through_47/IntegralRows.lean), [`PathDegree.lean`](checkpoints/ch3_through_47/PathDegree.lean) ([note](checkpoints/ch3_through_47/README.md)).
- **Above-diagonal & strip extensions:** [`AboveDiagonalAll.lean`](checkpoints/above_diagonal/AboveDiagonalAll.lean), [`PublicResults.lean`](checkpoints/shen_extension/PublicResults.lean).
- **Subdiagonal engine & sparse deletion:** [`SubdiagonalAll.lean`](checkpoints/subdiagonal/SubdiagonalAll.lean), [`GeneralSubdiagAll.lean`](checkpoints/subdiagonal/GeneralSubdiagAll.lean), [`UniformSubdiagDelta.lean`](checkpoints/subdiagonal/UniformSubdiagDelta.lean), [`Subdiag3Struct.lean`](checkpoints/subdiagonal/Subdiag3Struct.lean), [`TiltedBallWalkQ3Odd.lean`](checkpoints/subdiagonal/TiltedBallWalkQ3Odd.lean), [`TiltedBallWalkDelta.lean`](checkpoints/subdiagonal/TiltedBallWalkDelta.lean), [`ParabolaCollarRelV.lean`](checkpoints/subdiagonal/ParabolaCollarRelV.lean), [`BallQuadratic.lean`](checkpoints/subdiagonal/BallQuadratic.lean), [`BallQuadraticBridge.lean`](checkpoints/subdiagonal/BallQuadraticBridge.lean), [`Order.lean`](checkpoints/subdiagonal/Order.lean), [`FanRing.lean`](checkpoints/subdiagonal/FanRing.lean), [`FanRingOne.lean`](checkpoints/subdiagonal/FanRingOne.lean), [`ExteriorExcursion.lean`](checkpoints/subdiagonal/ExteriorExcursion.lean), [`CycleSpliceDescent.lean`](checkpoints/subdiagonal/CycleSpliceDescent.lean).
- **Weighted neighborhood laws & certificates:** [`checkpoints/fisher_ssnc/README.md`](checkpoints/fisher_ssnc/README.md), [`FiveResults.md`](checkpoints/fisher_ssnc/FiveResults.md), [`CdfResults.md`](checkpoints/fisher_ssnc/CdfResults.md), [`Pivot.md`](checkpoints/fisher_ssnc/Pivot.md), [`ReductionResults.md`](checkpoints/fisher_ssnc/ReductionResults.md).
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
lake env lean checkpoints/ch3_through_47/PublicCH3Through47.lean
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
