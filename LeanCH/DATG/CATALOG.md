# DATG Lean Theorem Catalog (`namespace DATG.Capstone`)

Stage 2 modularization of the 36,408-line monolith `LeanCH/DATG/Capstone.lean` (`592de07`) into **39 zero-`sorry`, zero-warning reusable library modules** (**126,790 lines**) plus a **471-line thin `Capstone.lean`** (**127,261 lines total**), adding Carbon's `DATG v10-HR` half-radius module `HalfRadius.lean` (`§5.15`), the **4 modular Wave 10 leaf modules** (`§5.16`: `AutoReversalL02.lean`, `MEQC2AndLinialShoshani.lean`, `SkewPencilAndDeletion.lean`, `MultiRootBounds.lean`), the **3 modular pure-`CH`-closure leaf modules** (`§5.17`: `ClosureReductions.lean`, `AllQComplementaryGames.lean`, `AllQPowerBall.lean`), the **2 modular Cycle 1 / Gate 2–3 closure leaf modules** (`§5.18`: `SylvesterKonigHall.lean`, `ParabolicAndPKER.lean`), the **2 modular Cycle 2 closure leaf modules** (`§5.19`: `BHallAndDetuning.lean`, `InRegularPKERAndIsotonePE.lean`), the **2 modular Cycle 3 closure leaf modules** (`§5.20`: `SixRegularCH4AndBHall.lean`, `IrregularPKERAndStrongPE.lean`), the **2 modular Astra 6.3 Ultra closure leaf modules** (`§5.21`: `VertexTransitiveBHallAndCommutant.lean`, `ThreeRegAllKPBAndIntervalPE.lean`), the **purely general-graph reductions & transfer leaf module** (`§5.22`: `GeneralReductionsAndTransfer.lean`), the **3 modular `DATG v12` generic theorem leaf modules** (`§5.23`: `TournamentFlagAndHodge.lean`, `AllQComplementaryPencil.lean`, `GirthPartitionCohomology.lean`), the **3 modular `DATG v12` Track A & Ext #3 generic theorem leaf modules** (`§5.24`: `WalkCovarianceAndWitnessBridge.lean`, `AnalyticResolventDATG.lean`, `SimplicialHodgeAndCirculants.lean`), the **2 modular `V47` sovereign full-CH generic theorem leaf modules** (`§5.25`: `RecursiveHostAndTransfer.lean`, `MinimalDetSignAndWordBound.lean`), the **3 modular `V48`/`V49` sovereign full-CH generic theorem leaf modules** (`§5.26`: `WeightedEulerianNineEighths.lean`, `HalfCircleBreachAndWinding.lean`, `CompressedHostDepthAndCriterion.lean`), and the **4 modular Wave 11 (`V50`–`V57`) flagship generic theorem leaf modules** (`§5.27`: `FourFreeFASAndTwentyEightTwentyFifths.lean`, `SinkhornMetricScalingAndRHP.lean`, `NerveCollapseSpinAndJetCocycle.lean`, `FourRegPBAndSharpWindowDAG.lean`).

All declaration names remain verbatim in `namespace DATG.Capstone` (100% backwards-compatible; 16 internal helper declarations had `private` removed solely for cross-module visibility).

## Module Inventory & Compile Verification

| # | Module | Lines | Source Range / Origin | Direct Imports | Compile Status | Time | External `.olean` |
|---:|---|---:|---|---|---|---:|---:|
| 1 | [`Core.lean`](Core.lean) | 4,096 | `§§1–4` (lines `1–4095` minus `import OAI`) | `Mathlib` | `rc=0`, 0 warnings | `276s` | `22.42 MB` |
| 2 | [`HodgeAndFredholm.lean`](HodgeAndFredholm.lean) | 7,217 | `§§5.1–5.5` (lines `4096–11298`, unused `push_cast` removed) | `LeanCH.DATG.Core` | `rc=0`, 0 warnings | `83s` | `33.35 MB` |
| 3 | [`OAIAndMinimalCE.lean`](OAIAndMinimalCE.lean) | 4,037 | `§§5.6–5.8` (lines `11299–15320`) | `LeanCH.DATG.HodgeAndFredholm`, `OAI.Combinatorics.SecondNeighborhood.Main` | `rc=0`, 0 warnings | `68s` | `14.01 MB` |
| 4 | [`GapComplex.lean`](GapComplex.lean) | 7,443 | `§§5.9–5.11` (lines `15321–22749`) | `LeanCH.DATG.OAIAndMinimalCE` | `rc=0`, 0 warnings | `70s` | `25.99 MB` |
| 5 | [`AllQTower.lean`](AllQTower.lean) | 5,388 | `§5.12` (lines `22750–28123`) | `LeanCH.DATG.GapComplex` | `rc=0`, 0 warnings | `54s` | `21.43 MB` |
| 6 | [`AllQOAIAndL02.lean`](AllQOAIAndL02.lean) | 3,233 | `§5.13` (lines `28124–31342`) | `LeanCH.DATG.AllQTower` | `rc=0`, 0 warnings | `39s` | `7.45 MB` |
| 7 | [`CayleyPBAndL03.lean`](CayleyPBAndL03.lean) | 4,916 | `§5.14` (lines `31343–36244`) | `LeanCH.DATG.AllQOAIAndL02` | `rc=0`, 0 warnings | `38s` | `15.46 MB` |
| 8 | [`HalfRadius.lean`](HalfRadius.lean) | 1,263 | `§5.15` *(Carbon `DATG v10-HR`)* | `LeanCH.DATG.AllQOAIAndL02` | `rc=0`, 0 warnings | `30s` | `2.72 MB` |
| 9 | [`AutoReversalL02.lean`](AutoReversalL02.lean) | 1,586 | `§5.16` *(NEW — Wave 10 auto-reversal `L02(q)`)* | `LeanCH.DATG.CayleyPBAndL03` | `rc=0`, 0 warnings | `46s` | `4.75 MB` |
| 10 | [`MEQC2AndLinialShoshani.lean`](MEQC2AndLinialShoshani.lean) | 2,428 | `§5.16` *(NEW — Wave 10 `EQC(2)` & `E_{1/2}`)* | `LeanCH.DATG.HalfRadius` | `rc=0`, 0 warnings | `45s` | `8.71 MB` |
| 11 | [`SkewPencilAndDeletion.lean`](SkewPencilAndDeletion.lean) | 2,082 | `§5.16` *(NEW — Wave 10 2D pencil & deletion)* | `LeanCH.DATG.HalfRadius`, `LeanCH.DATG.CayleyPBAndL03`, `LeanCH.DATG.MEQC2AndLinialShoshani` | `rc=0`, 0 warnings | `30s` | `5.52 MB` |
| 12 | [`MultiRootBounds.lean`](MultiRootBounds.lean) | 2,322 | `§5.16` *(NEW — Wave 10 `MR-1`–`MR-6`)* | `LeanCH.DATG.CayleyPBAndL03` | `rc=0`, 0 warnings | `63s` | `14.72 MB` |
| 13 | [`ClosureReductions.lean`](ClosureReductions.lean) | 4,783 | `§5.17` *(NEW — Astra `v11` + Shots #1–2)* | `LeanCH.DATG.SkewPencilAndDeletion`, `LeanCH.DATG.MEQC2AndLinialShoshani`, `LeanCH.DATG.HalfRadius`, `LeanCH.DATG.AutoReversalL02` | `rc=0`, 0 warnings | `52s` | `16.49 MB` |
| 14 | [`AllQComplementaryGames.lean`](AllQComplementaryGames.lean) | 4,024 | `§5.17` *(NEW — Shot #3 `Gbar_q` & Kneser)* | `LeanCH.DATG.MEQC2AndLinialShoshani`, `LeanCH.DATG.AutoReversalL02` | `rc=0`, 0 warnings | `38s` | `11.86 MB` |
| 15 | [`AllQPowerBall.lean`](AllQPowerBall.lean) | 2,775 | `§5.17` *(NEW — Shot #4 `PB(k)` & `N+`)* | `LeanCH.DATG.AllQOAIAndL02`, `LeanCH.DATG.CayleyPBAndL03`, `LeanCH.DATG.HalfRadius`, `LeanCH.DATG.SkewPencilAndDeletion`, `LeanCH.DATG.AutoReversalL02` | `rc=0`, 0 warnings | `34s` | `10.75 MB` |
| 16 | [`SylvesterKonigHall.lean`](SylvesterKonigHall.lean) | 1,529 | `§5.18` *(NEW — Cycle 1 Gap A & Gap B)* | `LeanCH.DATG.ClosureReductions` | `rc=0`, 0 warnings | `25s` | `3.83 MB` |
| 17 | [`ParabolicAndPKER.lean`](ParabolicAndPKER.lean) | 3,338 | `§5.18` *(NEW — Cycle 1 + Gates 2–3 `PKER`/`PE`/`G3-1`)* | `LeanCH.DATG.ClosureReductions`, `LeanCH.DATG.AllQComplementaryGames`, `LeanCH.DATG.AllQPowerBall` | `rc=0`, 0 warnings | `65s` | `14.83 MB` |
| 18 | [`BHallAndDetuning.lean`](BHallAndDetuning.lean) | 2,216 | `§5.19` *(NEW — Cycle 2 Slot 3 + Carbon `Lemma D2`)* | `LeanCH.DATG.SylvesterKonigHall`, `LeanCH.DATG.MEQC2AndLinialShoshani` | `rc=0`, 0 warnings | `43.0s` | `6.19 MB` |
| 19 | [`InRegularPKERAndIsotonePE.lean`](InRegularPKERAndIsotonePE.lean) | 2,447 | `§5.19` *(NEW — Cycle 2 Slot 2 + Gate 3 `G3-2`/`G3-3`)* | `LeanCH.DATG.ParabolicAndPKER` | `rc=0`, 0 warnings | `38.8s` | `10.48 MB` |
| 20 | [`SixRegularCH4AndBHall.lean`](SixRegularCH4AndBHall.lean) | 3,790 | `§5.20` *(NEW — Cycle 3 Slot 1 + Slot 2)* | `LeanCH.DATG.BHallAndDetuning`, `LeanCH.DATG.AllQComplementaryGames` | `rc=0`, 0 warnings | `40s` | `14.14 MB` |
| 21 | [`IrregularPKERAndStrongPE.lean`](IrregularPKERAndStrongPE.lean) | 2,085 | `§5.20` *(NEW — Cycle 3 Slot 3)* | `LeanCH.DATG.InRegularPKERAndIsotonePE` | `rc=0`, 0 warnings | `56s` | `26.59 MB` |
| 22 | [`VertexTransitiveBHallAndCommutant.lean`](VertexTransitiveBHallAndCommutant.lean) | 1,683 | `§5.21` *(NEW — Astra #1 Thms 2–3, Lem 4, Thm 5, Cor 5.1)* | `LeanCH.DATG.SixRegularCH4AndBHall` | `rc=0`, 0 warnings | `27.8s` | `4.56 MB` |
| 23 | [`ThreeRegAllKPBAndIntervalPE.lean`](ThreeRegAllKPBAndIntervalPE.lean) | 4,033 | `§5.21` *(NEW — Astra #2 §1.1, §2.2–2.4, §3.1, §5)* | `LeanCH.DATG.IrregularPKERAndStrongPE` | `rc=0`, 0 warnings | `52.0s` | `22.78 MB` |
| 24 | [`GeneralReductionsAndTransfer.lean`](GeneralReductionsAndTransfer.lean) | 2,545 | `§5.22` *(NEW — Astra A §1 + Astra B §§1.1, 2, 6.1)* | `LeanCH.DATG.SixRegularCH4AndBHall`, `LeanCH.DATG.MultiRootBounds` | `rc=0`, 0 warnings | `41s` | `8.95 MB` |
| 25 | [`TournamentFlagAndHodge.lean`](TournamentFlagAndHodge.lean) | 2,628 | `§5.23A` *(NEW — `Ext #2` Thms 1(3), 2(3), 3, 4, 6(1))* | `LeanCH.DATG.GeneralReductionsAndTransfer` | `rc=0`, 0 warnings | `39s` | `9.93 MB` |
| 26 | [`AllQComplementaryPencil.lean`](AllQComplementaryPencil.lean) | 1,580 | `§5.23B` *(NEW — `Ext #4` E4-1, E4-2(2B), E4-3(3A–3B), E4-5(5A–5B) + `Astra v12` §V.1)* | `LeanCH.DATG.AllQComplementaryGames`, `LeanCH.DATG.ParabolicAndPKER` | `rc=0`, 0 warnings | `77s` | `7.87 MB` |
| 27 | [`GirthPartitionCohomology.lean`](GirthPartitionCohomology.lean) | 996 | `§5.23C` *(NEW — `Ext #1` Thms 1, 2(2–3), 4, 8(1) + `Astra v12` §IV.1, Eq. 0.1)* | `LeanCH.DATG.AllQTower`, `LeanCH.DATG.SixRegularCH4AndBHall` | `rc=0`, 0 warnings | `40s` | `3.46 MB` |
| 28 | [`WalkCovarianceAndWitnessBridge.lean`](WalkCovarianceAndWitnessBridge.lean) | 1,492 | `§5.24A` *(NEW — `Astra v12 Track A` §§1, 2.2, 4.1, 6.1–6.2, 6.5, 8.1–8.2)* | `LeanCH.DATG.GirthPartitionCohomology`, `LeanCH.DATG.AllQComplementaryPencil`, `LeanCH.DATG.TournamentFlagAndHodge` | `rc=0`, 0 warnings | `26.24s` | `4.72 MB` |
| 29 | [`AnalyticResolventDATG.lean`](AnalyticResolventDATG.lean) | 1,066 | `§5.24B` *(NEW — `Ext #3` §§1–4)* | `LeanCH.DATG.HodgeAndFredholm`, `LeanCH.DATG.AllQComplementaryGames` | `rc=0`, 0 warnings | `39.24s` | `13.37 MB` |
| 30 | [`SimplicialHodgeAndCirculants.lean`](SimplicialHodgeAndCirculants.lean) | 757 | `§5.24C` *(NEW — `Ext #3` §5, Thms 5.1, 5.3, 5.4)* | `LeanCH.DATG.HodgeAndFredholm`, `LeanCH.DATG.AllQComplementaryGames` | `rc=0`, 0 warnings | `26.60s` | `3.41 MB` |
| 31 | [`RecursiveHostAndTransfer.lean`](RecursiveHostAndTransfer.lean) | 5,596 | `§5.25A` *(NEW — `V47` §§1 intro, 2, 2.1, 3, 5, 6)* | `LeanCH.DATG.ClosureReductions` | `rc=0`, 0 warnings | `55.32s` | `21.19 MB` |
| 32 | [`MinimalDetSignAndWordBound.lean`](MinimalDetSignAndWordBound.lean) | 3,218 | `§5.25B` *(NEW — `V47` §§1.1, 1.2, 4)* | `LeanCH.DATG.RecursiveHostAndTransfer` | `rc=0`, 0 warnings | `39.19s` | `9.67 MB` |
| 33 | [`WeightedEulerianNineEighths.lean`](WeightedEulerianNineEighths.lean) | 2,803 | `§5.26A` *(NEW — `V49` §1)* | `LeanCH.DATG.TournamentFlagAndHodge` | `rc=0`, 0 warnings | `38.35s` | `10.10 MB` |
| 34 | [`HalfCircleBreachAndWinding.lean`](HalfCircleBreachAndWinding.lean) | 4,975 | `§5.26B` *(NEW — `V48` §§1–4, 6 + `V49` §§2–3)* | `LeanCH.DATG.MinimalDetSignAndWordBound` | `rc=0`, 0 warnings | `54.30s` | `17.38 MB` |
| 35 | [`CompressedHostDepthAndCriterion.lean`](CompressedHostDepthAndCriterion.lean) | 2,299 | `§5.26C` *(NEW — `V49` §§4–5)* | `LeanCH.DATG.HalfCircleBreachAndWinding` | `rc=0`, 0 warnings | `43.19s` | `12.59 MB` |
| 36 | [`FourFreeFASAndTwentyEightTwentyFifths.lean`](FourFreeFASAndTwentyEightTwentyFifths.lean) | 4,250 | `§5.27A` *(NEW — `V54` Slot 5)* | `LeanCH.DATG.WeightedEulerianNineEighths` | `rc=0`, 0 warnings | `44s` | `15.50 MB` |
| 37 | [`SinkhornMetricScalingAndRHP.lean`](SinkhornMetricScalingAndRHP.lean) | 3,196 | `§5.27B` *(NEW — `V57` Slot 8)* | `LeanCH.DATG.AnalyticResolventDATG` | `rc=0`, 0 warnings | `51s` | `20.27 MB` |
| 38 | [`NerveCollapseSpinAndJetCocycle.lean`](NerveCollapseSpinAndJetCocycle.lean) | 3,075 | `§5.27C` *(NEW — `V50`–`V53` Slots 1–4)* | `LeanCH.DATG.CompressedHostDepthAndCriterion` | `rc=0`, 0 warnings | `42s` | `8.12 MB` |
| 39 | [`FourRegPBAndSharpWindowDAG.lean`](FourRegPBAndSharpWindowDAG.lean) | 7,594 | `§5.27D` *(NEW — `V55`–`V56` Slots 6–7)* | `LeanCH.DATG.ThreeRegAllKPBAndIntervalPE`, `LeanCH.DATG.AllQComplementaryPencil`, `LeanCH.DATG.GeneralReductionsAndTransfer`, `LeanCH.DATG.WalkCovarianceAndWitnessBridge`, `LeanCH.DATG.InRegularPKERAndIsotonePE` | `rc=0`, 0 warnings | `108s` | `35.23 MB` |
| — | [`Capstone.lean`](Capstone.lean) | 471 | `§6` (7 prior + 5 `§5.17` + 1 `§5.18` + 1 `§5.19` + 1 `§5.22` + 1 `§5.25` + 1 `§5.26` + 1 `§5.27` `done` open goals) | All 39 modules above | `rc=1` (18 exact `done` errors, 0 warnings) | `34s` | — |

> Verification standards: zero `sorry`, zero `admit`, zero `native_decide`, zero custom `axiom`, zero `maxHeartbeats` overrides across all 40 files (**126,790** library LoC + **471** `Capstone.lean` LoC = **127,261** total LoC). All 29 theorems/lemmas in `HalfRadius.lean`, all **80 public theorems/lemmas** across the 4 Wave 10 modules (`AutoReversalL02`: 24, `MEQC2AndLinialShoshani`: 17, `SkewPencilAndDeletion`: 16, `MultiRootBounds`: 23), all **91 public theorems/lemmas** across the 3 `§5.17` pure-`CH`-closure modules (`ClosureReductions`: 33 [incl. 2 axiom-free], `AllQComplementaryGames`: 41, `AllQPowerBall`: 17 [incl. 1 in `[propext, Quot.sound]`]), all **50 public theorems/lemmas** across the 2 `§5.18` modules (`SylvesterKonigHall`: 27, `ParabolicAndPKER`: 23), all **47 public theorems/lemmas** across the 2 `§5.19` Cycle 2 modules (`BHallAndDetuning`: 27, `InRegularPKERAndIsotonePE`: 20), all **53 public theorems/lemmas** across the 2 `§5.20` Cycle 3 modules (`SixRegularCH4AndBHall`: 25, `IrregularPKERAndStrongPE`: 28 [incl. 2 in `[propext, Quot.sound]`]), all **29 public theorems/lemmas** across the 2 `§5.21` Astra 6.3 Ultra closure modules (`VertexTransitiveBHallAndCommutant`: 16, `ThreeRegAllKPBAndIntervalPE`: 13), all **29 public theorems/lemmas** in the `§5.22` general-graph module (`GeneralReductionsAndTransfer`: 29 [incl. 3 in `[propext, Quot.sound]`]), all **63 public theorems/lemmas** across the 3 `§5.23` `DATG v12` modules (`TournamentFlagAndHodge`: 18, `AllQComplementaryPencil`: 30, `GirthPartitionCohomology`: 15 [incl. 6 in `[propext, Quot.sound]`]), all **52 public theorems/lemmas** across the 3 `§5.24` `DATG v12` Track A & Ext #3 modules (`WalkCovarianceAndWitnessBridge`: 24, `AnalyticResolventDATG`: 16, `SimplicialHodgeAndCirculants`: 12), all **59 public theorems/lemmas** across the 2 `§5.25` `V47` sovereign full-CH modules (`RecursiveHostAndTransfer`: 43 [incl. 2 axiom-free & 1 in `[propext, Quot.sound]`], `MinimalDetSignAndWordBound`: 16), all **44 public theorems/lemmas** across the 3 `§5.26` `V48`/`V49` sovereign full-CH modules (`WeightedEulerianNineEighths`: 16, `HalfCircleBreachAndWinding`: 21, `CompressedHostDepthAndCriterion`: 7), and all **87 public theorems/lemmas** across the 4 `§5.27` Wave 11 (`V50`–`V57`) modules (`FourFreeFASAndTwentyEightTwentyFifths`: 18, `SinkhornMetricScalingAndRHP`: 29, `NerveCollapseSpinAndJetCocycle`: 21 [incl. 2 in `[propext, Quot.sound]`], `FourRegPBAndSharpWindowDAG`: 19) are verified via `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`. *(Pre-existing `Try this: ring_nf` info messages appear in `Core`, `HodgeAndFredholm`, `GapComplex`, `AnalyticResolventDATG`, and `MinimalDetSignAndWordBound` with zero warnings.)*

## Import DAG

```mermaid
flowchart TD
  Mathlib["Mathlib"] --> Core["Core.lean (§§1–4)"]
  Core --> HF["HodgeAndFredholm.lean (§§5.1–5.5)"]
  HF --> OAI["OAIAndMinimalCE.lean (§§5.6–5.8)"]
  OAIVendor["OAI.Combinatorics.SecondNeighborhood.Main"] --> OAI
  OAI --> GC["GapComplex.lean (§§5.9–5.11)"]
  GC --> AQT["AllQTower.lean (§5.12)"]
  AQT --> AQO["AllQOAIAndL02.lean (§5.13)"]
  AQO --> CPB["CayleyPBAndL03.lean (§5.14)"]
  AQO --> HR["HalfRadius.lean (§5.15)"]
  CPB --> ARL["AutoReversalL02.lean (§5.16 NEW)"]
  HR --> MEQ["MEQC2AndLinialShoshani.lean (§5.16 NEW)"]
  HR --> SPD["SkewPencilAndDeletion.lean (§5.16 NEW)"]
  CPB --> SPD
  MEQ --> SPD
  CPB --> MRB["MultiRootBounds.lean (§5.16)"]
  SPD --> CR["ClosureReductions.lean (§5.17 NEW)"]
  MEQ --> CR
  HR --> CR
  ARL --> CR
  MEQ --> ACG["AllQComplementaryGames.lean (§5.17 NEW)"]
  ARL --> ACG
  AQO --> AQP["AllQPowerBall.lean (§5.17 NEW)"]
  CPB --> AQP
  HR --> AQP
  SPD --> AQP
  ARL --> AQP
  MRB --> Cap["Capstone.lean (§6 Open Goals 1–18)"]
  CR --> Cap
  CR --> SKH["SylvesterKonigHall.lean (§5.18)"]
  CR --> PAP["ParabolicAndPKER.lean (§5.18)"]
  ACG --> PAP
  AQP --> PAP
  SKH --> BHall["BHallAndDetuning.lean (§5.19 NEW)"]
  MEQ --> BHall
  PAP --> InReg["InRegularPKERAndIsotonePE.lean (§5.19 NEW)"]
  ACG --> Cap
  AQP --> Cap
  SKH --> Cap
  PAP --> Cap
  BHall --> Cap
  InReg --> Cap
  BHall --> SR["SixRegularCH4AndBHall.lean (§5.20 NEW)"]
  ACG --> SR
  InReg --> Irr["IrregularPKERAndStrongPE.lean (§5.20 NEW)"]
  SR --> Cap
  Irr --> Cap
  SR --> VTB["VertexTransitiveBHallAndCommutant.lean (§5.21 NEW)"]
  Irr --> TRK["ThreeRegAllKPBAndIntervalPE.lean (§5.21 NEW)"]
  VTB --> Cap
  TRK --> Cap
  SR --> GRT["GeneralReductionsAndTransfer.lean (§5.22 NEW)"]
  MRB --> GRT
  GRT --> Cap
  GRT --> TFH["TournamentFlagAndHodge.lean (§5.23A NEW)"]
  ACG --> ACP["AllQComplementaryPencil.lean (§5.23B NEW)"]
  PAP --> ACP
  AQT --> GPC["GirthPartitionCohomology.lean (§5.23C NEW)"]
  SR --> GPC
  TFH --> Cap
  ACP --> Cap
  GPC --> Cap
  GPC --> WCV["WalkCovarianceAndWitnessBridge.lean (§5.24A NEW)"]
  ACP --> WCV
  TFH --> WCV
  HF --> ARD["AnalyticResolventDATG.lean (§5.24B NEW)"]
  ACG --> ARD
  HF --> SHC["SimplicialHodgeAndCirculants.lean (§5.24C NEW)"]
  ACG --> SHC
  WCV --> Cap
  ARD --> Cap
  SHC --> Cap
  CR --> RHT["RecursiveHostAndTransfer.lean (§5.25A NEW)"]
  RHT --> MDS["MinimalDetSignAndWordBound.lean (§5.25B NEW)"]
  RHT --> Cap
  MDS --> Cap
  TFH --> WEN["WeightedEulerianNineEighths.lean (§5.26A NEW)"]
  MDS --> HCB["HalfCircleBreachAndWinding.lean (§5.26B NEW)"]
  HCB --> CHD["CompressedHostDepthAndCriterion.lean (§5.26C NEW)"]
  WEN --> Cap
  HCB --> Cap
  CHD --> Cap
  WEN --> FFF["FourFreeFASAndTwentyEightTwentyFifths.lean (§5.27A NEW)"]
  ARD --> SMS["SinkhornMetricScalingAndRHP.lean (§5.27B NEW)"]
  CHD --> NSJ["NerveCollapseSpinAndJetCocycle.lean (§5.27C NEW)"]
  TRK --> FRP["FourRegPBAndSharpWindowDAG.lean (§5.27D NEW)"]
  ACP --> FRP
  GRT --> FRP
  WCV --> FRP
  InReg --> FRP
  FFF --> Cap
  SMS --> Cap
  NSJ --> Cap
  FRP --> Cap
```

## Public Theorem & Definition Highlights by Module

### 1. `Core.lean` (45 defs, 16 theorems)
Canonical foundations (`OrientedDigraph`, `LiteralCH3`, `LiteralAllQCH`, `SoftKernel`, `WeightedCH3`, `WeightedAllQCH`, `SharpCubicHolds`, `FredholmBinomialHolds`, `cutObjective`, `PureCutUniformDescent`), Master Closure Bridges (`fredholm_q3_iff_sharp_cubic`, `fredholm_binomial_implies_weighted_allQCH`, `sharp_cubic_zeroDiag_implies_strict_CH3`, `sharp_cubic_implies_literal_CH3`, `fredholm_binomial_zeroDiag_implies_strict_allQCH`, `fredholm_binomial_implies_literal_allQCH`, `fredholm_appell_derivative`, `fredholm_binomial_rank1_allQ`), Turn 56 engine (`exact_pointwise_price_cap`, `uniform_reverse_degree_law`, `interacting_block_copositivity`, `interacting_pair_beats_independent`, `allQ_scalar_transfer`, `allQ_tight_substitution_repulsion`), and `DATG_CH3_MasterFrontier`.

### 2. `HodgeAndFredholm.lean` (42 defs, 55 theorems)
Minimal weighted `CH(3)` CE definitions & bridges (`OrientedDigraph.secondOutNbrs`, `WeightedCH3CE`, `MinimalWeightedCH3CE`, `no_minimal_weighted_CE_implies_literal_CH3`, `minimal_weighted_CE_second_nbr_and_eight_ninths`, `weighted_second_nbr_closes_literal_CH3`, `p_weighted_second_nbr_closes_literal_CH3`), Hodge/sharp-cubic walls (`hodge_theorem1_identities`, `sharp_cubic_of_gap_triple_zero`, `sharp_cubic_of_high_gap_var`, `sharp_cubic_of_symmetric_le_third`, `weighted_bochner_weitzenbock`), Fredholm 5-cutoff equivalence (`fredholm_five_cutoff_equiv`, `fredholm_five_cutoff_supercritical_allQ`), pure cut-game descent bridges (`pure_cut_descent_implies_weighted_allQCH`, `pure_cut_descent_implies_strict_allQCH`), `sharp_cubic_residual_implies_literal_CH3`, `sharp_cubic_rowScaledBinary_s54_implies_literal_CH3`, and universal resolvent accretivity (`universal_resolvent_accretivity`, `universal_resolvent_accretivity_z3`, `universal_resolvent_accretivity_z4`).

### 3. `OAIAndMinimalCE.lean` (13 defs, 38 theorems)
Direct vendored `OAI` Seymour bridge (`weighted_seymour_second_neighborhood`, `weighted_oai_triangle_free_row_le_one`, `weighted_eulerian_ch3_closed_via_OAI`, `regular_ch3_closed_via_OAI`), equalizer split & unified coffee drop (`ctOp`, `phiUSC`, `phiUSCVec`, `phiUSCVecPlus`, `neon_thm61_equalizer_split_and_lifted_energy`, `phiUSC_eq_two_T3_sub_sq_of_rowEqualized`, `phiUSCVec_nonneg_of_gap_ge_third`, `phiUSCVec_nonneg_of_psd_gap`, `phiUSCVec_spectral_shift_bound`, `curl_interpolation_exact_identity`), saturated-prime-minimal `CH(3)` CE reduction (`IsSaturatedTF`, `IsPrimeDigraph`, `HasNoSinkCut`, `no_saturated_prime_minimal_CH3_CE_implies_literal_CH3`, `minimal_weighted_CE_strict_irregularity`, `isSaturatedTF_secondOutNbrs_eq_gapNbrs`, `saturated_prime_minimal_CE_strict_gap_product`), and signless-Laplacian defect bounds (`astra3_bilateral_lock_identity`, `astra3_bilinear_directed_cubic_identity`, `signless_laplacian_exact_residual`, `sl_defect_two_thirds_bound`).

### 4. `GapComplex.lean` (35 defs, 63 theorems)
Ordered gap predicates (`OrientedDigraph.isGap`, `gapCount`, `OrientedDigraph.gapMat`), block-matrix cochain complex (`BlockMat`, `stackedGapMap`, `stackedGapMap4`, `gapComplexH1`, `sandwich_double_factorization`, `abstract_half_codomain_kernel_bound`, `deterministic_half_codomain_kernel_bound`, `four_vector_gap_complex_exact_cohomology`, `four_vector_gap_complex_hall_deficit_bound`), bilateral equalizer & coupling-cone congruence (`bilateral_equalizer_quad_identity`, `coupling_cone_congruence_one`, `minimal_weighted_CE_exists_bilateral_equalizer`, `minimal_weighted_CE_exists_nonneg_coupling`, `minimal_weighted_CE_delta_lt_0023880349`, `coupling_cut_cardinality_bound`), and median-order laws (`exists_weighted_median_order`, `median_left_move_ineq`).

### 5. `AllQTower.lean` (25 defs, 31 theorems)
Distance strata (`OrientedDigraph.hasWalkBool`, `OrientedDigraph.distStratum`, `OrientedDigraph.cumBall`, `OrientedDigraph.farGap`, `OrientedDigraph.twoStepGap`), abstract 4-partite relation complex (`four_partite_relation_complex_exact_cohomology`, `shrunk_N2_codomain_four_vector_complex`, `four_partite_hall_deficit_bound`), Carbon's all-`q` homological tower (`allQ_distance_strata_tower_bound`, `allQ_bilateral_equalizer_tower_identity`), balanced middle-gap bounds, and all-`q` coupling cone (`WeightedAllQCHCE`, `MinimalWeightedAllQCHCE`, `coupling_cone_congruence_allQ`, `minimal_weighted_allQ_CE_exists_nonneg_coupling`, `det_one_add_m_adjMat_ne_zero`).

### 6. `AllQOAIAndL02.lean` (29 defs, 25 theorems)
Generic walk/ball relations (`HasWalkRel`, `NoCycleLeRel`, `relImage`, `relBall`, `relShellUnion`, `OrientedDigraph.kOutBall`, `OrientedDigraph.kStrictBall`, `OrientedDigraph.kInBall`, `OrientedDigraph.kOutImage`, `OrientedDigraph.kInImage`, `OrientedDigraph.kOutShellUnion`, `SubsetDeficitK`, `StrictSubsetGrowthK`), all-`k` `OAI(k)` reduction (`L16-T4`: `oaiK_implies_weightedCH_k`, `oaiK_implies_weightedEulerianCH_succ`, `weighted_oaiK_ce_exists_unweighted_minimal_subsetDeficitK`, `subsetDeficitK_implies_transitiveBlowup_strictSubsetGrowthK`, `no_strictSubsetGrowthK_implies_literalAllQCH`, `no_strictSubsetGrowth3_implies_literalCH3`), dyadic `OAI-Pow` (`dyadic_oai_pow_bound`, `ttFree_outRegular_weighted_CH4`, `ttFree_regular_weighted_CH5`), and all-`q` `L02(q)` theorems (`l02_allQ_iff_all_scaling_matrix_game`, `l02_allQ_mutual_information_identity`, `l02_allQ_matrix_packing_closure`).

### 7. `CayleyPBAndL03.lean` (19 defs, 29 theorems)
Shift-symmetric Abelian Cayley closure (`iterSumset`, `sumsetUnion`, `shiftSym_abelian_cayley_l02_and_weighted_CH_allQ`, `universal_kl_B_eq_I_and_pi`), `QFree(m)`-preserving `OAI(k)` reduction & Wave 9 structure (`oaiK_reduction_preserves_qfree`, `qfree4_no_strictSubsetGrowth3_implies_weightedEulerianCH4`, `dyadic_weighted_oai_strictSubsetGrowth`, `minimal_oaiK_ce_hall_circuit`, `allK_sliding_window_concavity`, `qfree4_oaiPow_diam3_exclusion`, `qfree4_two_sided_arc_seeded_oai_invariant`, `mersenne_collapse_tower_allQ`, `pruning_vm_conservation_law`), `PB(2)` (`weighted_pb2_and_sullivan1_all_tournaments`, `pb2_adom_decomposition_and_adomFree_closure`, `vertexTransitive_weighted_pb_pow2_and_lexSub`, `exact_weighted_two_path_bilinear_identity`, `two_relation_commuting_square_pruning`), and `L03(q)`.

### 8. `HalfRadius.lean` (9 defs, 20 theorems — NEW, Carbon `DATG v10-HR`)
| Theorem / Definition | Summary |
|---|---|
| `OrientedDigraph.twoBallMat`, `twoStepGapMat`, `mAvg3Mat`, `b3Mat`, `twoBallCount`, `IsEulerian` | Canonical `H_2`, `N_2`, `M_avg^(3) = 2A - Aᵀ - ½(N_2 + N_2ᵀ)`, `B_3 = I + 3A`, `|H_2|`, and unweighted Eulerian predicates |
| `WeightedEQC2`, `UnweightedEulerianEQC2`, `indepBlowup` | `EQC(2)` predicates on `QFree(m)` and independent-set blowup `D[K̄_{m_1}, …, K̄_{m_s}]` |
| `qfree4_half_radius_matrix_bound` (`v10-B1`) | On `QFree(4)`, `H_2(i,j) + H_2(j,i) ≤ 1` for `i ≠ j` |
| `qfree4_half_radius_quadratic_bound` (`v10-B1`) | On `QFree(4)` and `x ∈ Δ_n`, `∑ x_i² + 2 xᵀ H_2 x ≤ 1` |
| `qfree4_weighted_eqc2_implies_weightedEulerianCH4` (`v10-B1`) | Weighted `EQC(2)` ⇒ `∑ x_i² + 4 xᵀ A x ≤ 1` |
| `qfree4_weighted_eqc2_implies_row_le_one` | Derives `∃ i, 0 < x_i ∧ x_i + 4 x(O_i) ≤ 1` |
| `qfree4_eqc2_implies_regular_bound` | Doubly regular `QFree(4)` + `EQC(2)` ⇒ `4 d + 1 ≤ n` |
| `rat_ker_dense_in_real_ker` | Elementary elimination proof that `ker_ℚ(A)` is `ℓ_∞`-dense in `ker_ℝ(A)` |
| `rat_eulerian_dense_in_real_eulerian` | Rational probability solutions dense in `{x ∈ Δ_n : A x = Aᵀ x}` |
| `indepBlowup_not_hasDirectedCycleLe` | Independent-set blowup preserves `QFree(q_len)` |
| `unweighted_eulerian_eqc2_implies_rat_eqc2` (`v10-B2`) | Support restriction + denominator clearing + blowup reduces rational `EQC(2)` to `2|A| ≤ |H_2|` |
| `unweighted_eulerian_eqc2_implies_weighted_eqc2` (`v10-B2`) | Continuity + rational density lifts to full real Weighted-Eulerian `EQC(2)` for all `m ≥ 2` |
| `unweighted_eulerian_eqc2_implies_weightedEulerianCH4` | Chains `v10-B2` + `v10-B1`: unweighted Eulerian `2|A| ≤ |H_2|` on `QFree(4)` ⇒ Weighted-Eulerian `CH(4)` |
| `mavg3_eq_sym_add_skew`, `qfree3_mavg3_quad_eq_eqc2`, `qfree3_b3_sub_one_le_mavg3` | `M_avg^(3) = E + (3/2)(A - Aᵀ)`, `xᵀ M_avg^(3) x = xᵀ(2A - H_2)x` on `QFree(3)`, entrywise `B_3 - J ≤ M_avg^(3)` |
| `qfree3_mavg3_dual_implies_y_row_le_one`, `qfree3_mavg3_dual_implies_row_le_one`, `qfree3_mavg3_primal_implies_row_le_one` | Primal & dual `M_avg^(3)` row consequences |
| `qfree3_mavg3_le_zero_implies_weightedCH3`, `qfree3_mavg3_le_zero_implies_literalCH3`, `qfree3_mavg3_dual_le_zero_implies_literalCH3` | Closes `¬WeightedCH3CE ∧ ¬WeightedAllQCHCE 3` and unrestricted `LiteralCH3` |

### 9. `AutoReversalL02.lean` (3 defs, 24 theorems/lemmas — NEW, Wave 10 `§5.16`)
| Theorem / Definition | Summary |
|---|---|
| `HasAutoReversal`, `WeightedL02`, `WeightedCHAt` | Zero-group-theory auto-reversal (`σ` with `D.adj x u = D.adj u (σ x)`), weighted `L02(q)`, and vertex-weighted `CH(q)` predicates |
| `isAut_of_autoReversal`, `autoReversal_outNbrs_symm`, `autoReversal_rev`, `HasAutoReversal.rev`, `shiftSym_cayley_hasAutoReversal`, `autoReversal_shell_translate` | Automorphism & reversal closure, shift-symmetric Cayley embedding, and shell translation |
| `exists_stationary_dist`, `autoReversal_integral_gap_packing_allQ` (`Thm 4`) | All-`q` integral gap-packing theorem on auto-reversal `QFree(q)` digraphs (zero group theory!) |
| `autoReversal_weighted_l02_allQ`, `weighted_ch_of_l02_at_vertex`, `autoReversal_weighted_CH_allQ`, `autoReversal_WeightedL02` | Weighted `L02(q)` and weighted `CH(q)` closure for all auto-reversal `QFree(q)` digraphs |
| `lexSub_nbr_sum_decomp`, `weightedL02_lexSub_closure`, `weightedCH_lexSub_closure`, `l02_packing_lexSub_indep_closure` | Iterated `lexSub` blowup closure for weighted `L02(q)` and `CH(q)` via `P26` |
| `uniform_averaging_weighted_CH_allQ`, `vertexTransitive_isDoublyRegular`, `vertexTransitive_weighted_CH_of_order_ge`, `vertexTransitive_qfree3_weighted_CH3`, `abelianCayley_isVertexTransitive`, `abelianCayley_weighted_CH_of_order_ge` (`Thm 5a`) | Uniform-averaging weighted `CH(q)` closure for vertex-transitive & Abelian Cayley `QFree(q)` digraphs |
| `autoReversal_thm2_algebraic_immunity_ineq`, `symmetric_zeroHole_density_ceiling` (`Thm 2`) | Algebraic immunity inequality `(n - 2)² / (q(n - 2) - 2) < (n - 1) / q` (`q ≥ 3, n ≥ 5`) & zero-hole density ceiling |

### 10. `MEQC2AndLinialShoshani.lean` (7 defs, 17 theorems/lemmas — NEW, Wave 10 `§5.16`)
| Theorem / Definition | Summary |
|---|---|
| `OrientedDigraph.meqc2Psi`, `MEQC2`, `WeightedMEQC2`, `OrientedDigraph.IsAcyclic`, `OrientedDigraph.delArcs`, `OrientedDigraph.IsTransitive`, `OrientedDigraph.IsTTFree`, `OrientedDigraph.symCoreMat`, `OrientedDigraph.eLambdaMat` | `M-EQC2` deficit `ψ`, weighted/unweighted `M-EQC2`, acyclicity, arc deletion, transitivity, `TT`-free, and pure-skew symmetric-ball pencil `E_λ = E + λ(A - Aᵀ)` |
| `meqc2Psi_eq_two_arc_sub_twoBall_sub_imbal`, `meqc2_cyclic_block_embedding`, `unweighted_eulerian_eqc2_iff_meqc2`, `unweighted_eulerian_eqc2_implies_dag_meqc2`, `meqc2_implies_weightedEulerianCH4` (`E1`) | Exact finite cyclic-block equivalence `EQC(2) ⇔ M-EQC2` and Weighted-Eulerian `CH(4)` bridge via `HalfRadius` |
| `meqc2_deficit_sub_arcs`, `meqc2_L_DEL1`, `linial_shoshani_poset_large_cut`, `weighted_linial_shoshani_poset_cut` (`E2`) | `L-DEL1` arc-minimal deletion law, 6-line proof of Linial–Shoshani (2025) poset cut theorem, and weighted poset lift |
| `ttFree_weighted_eqc2`, `ttFree_qfree4_weightedEulerianCH4`, `maxDeg2_eulerian_eqc2`, `exists_cycle_of_min_outdeg_pos`, `dRegular_qfree_pred_eqc2`, `five_regular_CH4_unconditional` (`E3`) | Infinite-family closures: all `TT`-free Weighted-Eulerian `CH(4)`, `Δ ≤ 2` Eulerian `EQC(2)`, `d`-regular `QFree(d - 1)` `EQC(2)` (`d ≥ 3`), and unconditional `5`-regular `CH(4)` (`n ≥ 21`) |
| `qfree4_two_eHalf_ge`, `qfree4_eHalf_implies_ch4_and_ch3` (`E4`) | On `QFree(4)`, `2 E_{1/2} ≥ I + 3A + Aᵀ - J`, so `v(E_{1/2}) ≤ 0` simultaneously implies Weighted-Eulerian `CH(4)` and unrestricted `CH(3)` on `QFree(4)` |

### 11. `SkewPencilAndDeletion.lean` (2 defs, 16 theorems/lemmas — NEW, Wave 10 `§5.16`)
| Theorem / Definition | Summary |
|---|---|
| `OrientedDigraph.pencilMat2D`, `IsDoubleDomArc`, `IsDoubleDomClass` | 2D pencil `M(c, s) = E + cU + s(H_2 - H_2ᵀ)` and double-dominating arc/class predicates |
| `pencilMat2D_zero_eq_eLambdaMat`, `pencilMat2D_apply`, `pencilMat2D_three_halves_zero_eq_mAvg3`, `pencilMat2D_one_half_eq_pb2`, `pencilMat2D_one_neg_half_eq_oai2` | Exact specializations recovering `E_λ`, `M_avg^(3)`, `PB(2)`, and `OAI(2)` |
| `hr_t1_midpoint_schur`, `hr_t1_large_c_eqc2_bound` (`HR-T1`) | Midpoint Schur identities and exact large-`c` upper bound (`WeightedEQC2 → ∀ ε > 0, ∃ c₀, ∀ c ≥ c₀, ∀ x ∈ Δ_n, ∃ i, ((E + cU) x)_i ≤ ε`) |
| `cdd_fisher_strip_master_theorem`, `pb2_double_dom_row_elim` (`HR-T2`) | Unified `C_DD` Fisher dual theorem across the full strip `s ∈ [-1/2, 1/2], c + s ≥ 1/2`, plus Fisher-free `PB(2)` row elimination |
| `ttFree_mC_nonpos`, `vertexTransitive_mC_nonpos`, `copositive_E_mC_nonpos`, `lexSub_mC_dual_closure` (`HR-T3`) | Weighted `v(M(c)) ≤ 0` (`∀ c ≥ 1/2`) on `TT`-free, vertex-transitive, copositive-`E`, and exact `lexSub` dual closure |
| `hr_t4_arbitrary_arc_subset_deletion`, `hr_t4_unsaturated_oai_pi_contraction`, `hr_t4_maxDegOut2_closure` (`HR-T4`) | Arbitrary arc-subset deletion law (`M(c)(D) - M(c)(D \ F) ≤ (c + 1) 1_F` for `c ≥ 1`), unsaturated `OAI × Π` skew-contraction, and unweighted `Δ⁺ ≤ 2` `QFree(2)` closure |

### 12. `MultiRootBounds.lean` (1 def, 23 theorems/lemmas — NEW, Wave 10 `§5.16`)
| Theorem / Definition | Summary |
|---|---|
| `closedOutBall`, `closedOutBall_zero`, `closedOutBall_step_subset`, `closedOutBall_outNbrs_subset`, `OrientedDigraph.powerDigraph` | Closed multi-step out-balls and `m`-th power digraph `H_m(D)` |
| `mr1_strong_hall_circuit_upgrade`, `mr1_return_avoidance_allK`, `mr1_kills_minimal_non_qfree_tower` (`MR-1`) | All-`k` geometric ball expansion, return-avoidance, and arithmetic kill of `C_{d(k-1)+1}^{1..d}` |
| `mr2_acyclic_sink_tower_floor`, `mr2_power_digraph_qfree`, `mr2_composite_divisor_descent`, `mr2_composite_divisor_descent_of_literalAllQCH`, `mr2_oaiK_min_outdeg_floor` (`MR-2`) | Acyclic sink-tower floor, `m ∣ q` composite-ratio power-descent `(s, q) ↦ (ms, q/m)`, and `OAI(k)` minimum out-degree floor |
| `qfree2r_shells_nonempty`, `mr5_shell_lyapunov_step_allK`, `oaiPow_shell_sum_le`, `mr5_qfree4_oai3_exact_floor`, `mr5_jacobsthal_qfree_2r_oai3_floor`, `mr5_allK_quadratic_girth_degree_oaiK` (`MR-5`) | Shell Lyapunov step, exact all-`r` Jacobsthal floor, `QFree(4)` `OAI(3)` floor (`d_1 ≥ 9, n ≥ 39`), and all-`k` quadratic girth-degree law |
| `exists_minimal_oaiK_ce_with_max_outDeg`, `qfree4_unweighted_oai3_closed_le_38`, `regular_CH4_closed_d_le_9`, `regular_CH6_closed_d_le_4`, `regular_CH8_closed_d_le_3` | Unconditional `QFree(4)` `OAI(3)` (`n ≤ 38 ∨ Δ⁺ ≤ 8`), Regular `CH(4)` (`d ≤ 9`), Regular `CH(6)` (`d ≤ 4`), and Regular `CH(8)` (`d ≤ 3`) closures |
| `mr6_supermodular_deficit` (`MR-6`) | Supermodularity of `k|X| - |Φ_{k-1}(X)|` and irredundant multi-root deficit bound |

### 13. `ClosureReductions.lean` (3 defs, 33 theorems/lemmas — NEW, `§5.17` Astra `v11` + Shots #1–2)
| Theorem / Definition | Summary |
|---|---|
| `inducedDigraph`, `arcSupportSubmodule`, `twoBallSupportSubmodule` | Induced subdigraphs & arc/`H_2`-supported matrix submodules for Sylvester Jacobian maps |
| `exists_dual_or_strict_primal`, `exists_skew_dual_local`, `indepBlowup_cumBall_two_eq_pub`, `subdigraph_twoBallMat_le`, `inducedDigraph_hasWalk`, `inducedDigraph_not_hasDirectedCycleLe`, `inducedDigraph_twoBallMat_le`, `inducedDigraph_eLambdaMat_ge`, `one_sub_isUnit_and_inv_nonneg`, `eLambdaMat_quad_eq_symCore` | Minimax/skew-dual helpers, independent-blowup `H_2` invariance, induced subdigraph monotonicity, and resolvent positivity |
| `qfree4_two_e1_ge_b4_sub_one`, `qfree4_e1_primal_implies_row_le_one`, `qfree4_e1_dual_implies_row_le_one`, `qfree4_e1_le_zero_implies_weightedAllQCH4`, `qfree4_e1_le_zero_implies_literalCH4`, `qfree4_e1_dual_le_zero_implies_literalCH4` | Unrestricted `CH(4)` via `E_1` (`2 E_1 = 4A - H_2 - H_2ᵀ ≥ 2(I + 4A - J)` on `QFree(4)`) |
| `mC_exchange_iff_abs_ge`, `signed_bisection_cut_implies_exchange_ineq`, `signed_bisection_cut_implies_mC_nonpos`, `unweighted_bisection_cut_implies_mC_nonpos`, `signed_bisection_cut_qfree3_implies_literalCH3`, `signed_bisection_cut_qfree4_implies_literalCH4`, `unweighted_bisection_cut_qfree3_implies_literalCH3`, `unweighted_bisection_cut_qfree4_implies_literalCH4` | Shot #2 `§5` signed-energy & unweighted bisection cut bridges closing `v(M(c)) ≤ 0`, unrestricted `LiteralCH3`, and unrestricted `LiteralAllQCH 4` |
| `eLambdaMat_mulVec_ones`, `minimal_mC_ce_invertible_nonneg`, `unweighted_single_vertex_CH3_reduction`, `unweighted_single_vertex_CH4_reduction` | Shot #2 `§4` perturbation/cofactor reduction to unweighted single-vertex balance `M(3/2) 1 = 2 e_r` (`CH(3)`) and `M(1) 1 = 2 e_r ∧ det M(1) ≠ 0` (`CH(4)`) |
| `sylvester_jacobian_injective_implies_two_arc_le_twoBall`, `sylvester_jacobian_injective_on_qfree4_implies_weightedEulerianCH4`, `weighted_peeling_dom_poset`, `weighted_meqc2_cdd`, `weighted_meqc2_all_tournaments` | Astra `v11 Thm B` Sylvester Jacobian bridge to `2|A| ≤ |H_2|` & Weighted-Eulerian `CH(4)`, plus `Thm A` weighted `M-EQC2` for `C_DD` and all tournaments |

### 14. `AllQComplementaryGames.lean` (7 defs, 41 theorems/lemmas — NEW, `§5.17` Shot #3 `Gbar_q` & Kneser)
| Theorem / Definition | Summary |
|---|---|
| `splitGameMat`, `compBallMat`, `gBarMat`, `IsShortcutFreeUpTo`, `addStab`, `addFinset`, `cosetClos` | `G_{a,b}`, `M_comp^{(q,r)}`, `Gbar_q = M_comp^{(q, ⌊q/2⌋)}`, `(q-r)`-shortcut-free predicate, and additive-group stabilizer / Minkowski-sum / coset-closure defs |
| `splitGameMat_apply`, `compBallMat_apply`, `gBarMat_even_eq`, `gBarMat_3_eq_mAvg3`, `gBarMat_4_eq_two_e1`, `gBarMat_2m_eq_oai_add_pb`, `compBallMat_eq_half_gBar_add`, `splitGameMat_mulVec_apply`, `compBallMat_mulVec_apply` | Exact matrix identities recovering `M_avg^(3)`, `2 E_1`, and `OAI(m) + PB(m)` |
| `qfree_splitGame_ge_bq_sub_one`, `qfree_compBall_ge_bq_sub_one`, `compBall_le_zero_implies_weightedAllQCH`, `compBall_le_zero_implies_literalAllQCH`, `gBar_le_zero_implies_literalAllQCH`, `half_girth_gBar_2m_ge`, `half_girth_gBar_2m_implies_weightedCH_m`, `half_girth_gBar_2m_implies_literalCH_m_and_2m` | Master unrestricted all-`q` `CH(q)` bridges and half-girth `AG-C1` bridge closing both `CH(m)` and `CH(2m)` on `QFree(m)` |
| `clipping_sq_implies_compBall_le_zero`, `clipping_sq_implies_compBall_nonpos_of_ge2`, `allQ_weighted_poset_clipping` | `AG-2a` `(q - 1)^2` clipping sufficiency & `AG-2b` 6-line all-`q` weighted poset clipping theorem (all real `s ≥ 1`) |
| `compBall_arbitrary_subset_deletion`, `shortcutFree_compBall_nonpos`, `half_radius_shortcutFree_gBar_nonpos` | Arbitrary arc-subset deletion law & `AG-4A` half-radius `(q - r)`-shortcut-free closure |
| `mem_addFinset`, `kneser_add`, `kneser_two`, `kneser_iterSumset_insert_zero`, `abelian_cayley_ball_ge_td`, `abelian_cayley_splitGame_nonpos`, `abelian_cayley_compBall_nonpos`, `abelian_cayley_gBar_nonpos`, `abelian_cayley_half_girth_gBar_2m_nonpos`, `abelian_cayley_oai_pb_nonpos`, `hamidoune_abelian_cayley_CH` | Self-contained universe-polymorphic Kneser addition theorem & `AG-4B` Abelian Cayley closures (`|B_t^+(0)| ≥ t d` for `1 ≤ t ≤ q`, `Gbar`, `Gbar_{2m}`, `OAI`, `PB`, Hamidoune `CH(q)`) |
| `dyadic_sum_vt_compBall_nonpos`, `dyadic_pow_vt_gBar_nonpos`, `vt_qfree6_compBall_6_2_nonpos`, `sc_minOutDeg1_gBar_nonpos`, `maxDegOut2_unweighted_gBar_nonpos`, `lexSub_cumBall_eq`, `lexSub_compBall_dual_closure` | `AG-4C` non-Abelian VT dyadic-sum `q = 2^a + 2^b` closure, `AG-4D` all-`q` unweighted `Δ⁺ ≤ 2` closure, and `AG-4E` `lexSub` product-dual closure |

### 15. `AllQPowerBall.lean` (0 defs, 17 theorems/lemmas — NEW, `§5.17` Shot #4 `PB(k)` & `N+`)
| Theorem / Definition | Summary |
|---|---|
| `indepBlowup_cumBall_eq`, `unweighted_pbK_implies_weighted_pbK`, `unweighted_pbK_implies_literalAllQCH_k_and_succ` | `Thm 4A` exact weighted ⇔ unweighted blowup equivalence for all-`k` `PB(k)` and simultaneous `LiteralAllQCH k ∧ LiteralAllQCH (k + 1)` bridge |
| `pbK_double_dom_row_elim`, `pbK_minimal_ce_no_double_dom`, `pbK_strongly_connected_delta_out_ge_two` | All-`k` `PB(k)` double-dominating arc row elimination & minimal-CE structural pruning |
| `tree_leaf_contraction_lemma`, `key_arc_count_lemma`, `twoRegular_pointwise_kBall_ge_two_k`, `twoRegular_weighted_pbK_and_CH_allK`, `eulerian_maxDeg2_unweighted_pbK_allK` | `Thm 2` Tree-Leaf-Contraction & Key Arc-Count lemmas proving `|B_k^±(u)| ≥ 2k` and weighted `PB(k)` / `CH(k)` / `CH(k+1)` for all `k ≥ 2` on 2-regular `QFree(k)` digraphs (plus `Δ ≤ 2` Eulerian `PB(k)`) |
| `kPartite_cyclic_is_kUnambiguous`, `kUnambiguous_master_closure`, `cdd_weighted_gmpb2` | `Thm 3` all-`k` `k`-unambiguous / `k`-partite cyclic master closure & `C_DD` weighted `GM-PB(2)` |
| `sharpened_prefix_tail_Nplus`, `high_girth_bounded_outDeg_weighted_l02`, `qfree6_maxDegOut2_weighted_l02_3` | `Thm 5` sharpened prefix-tail `N+`, high-girth bounded-`Δ⁺` weighted `L02(q)`, and `QFree(6)` `Δ⁺ ≤ 2` weighted `L02(3)` |

### 16. `SylvesterKonigHall.lean` (8 defs, 27 theorems/lemmas — NEW, `§5.18` Cycle 1 Gap A & Gap B)
| Theorem / Definition | Summary |
|---|---|
| `OrientedDigraph.extInBdry`, `extOutBdry`, `reachIn`, `vecSupp`, `rowSupp`, `colSupp`, `genericMat`, `HasMatchingRank` | Support boundaries, induced forward reachability, matrix/vector supports, generic `MvPolynomial` matrix on `diag ∪ A(G)` (`diagVar : Bool`), and König–Hall matching-rank predicate |
| `OrientedDigraph.rev_isEulerian`, `disjoint_extInBdry`, `reachIn_subset`, `inter_subset_reachIn`, `reachIn_outClosed`, `mem_vecSupp`, `rowSupp_transpose`, `colSupp_transpose`, `genericMat_supp`, `HasMatchingRank.rev_transpose` | Basic boundary, reachability, support, and reversal-transpose helper lemmas |
| `generic_matrix_det_ne_zero_iff_matching`, `generic_matrix_hasMatchingRank` | **Lemma 1 (`Cycle 1 Gap A`):** unique-monomial Leibniz lemma over any field `𝕜` (arbitrary char, both identity and generic diagonal indeterminates) & embedding into any field `L` |
| `konig_hall_full_support_cut_identity`, `konig_hall_full_support_cut_lower_bound` | **Theorem 1(a):** Hall's Marriage Theorem cut-rank identity & `\|(A_z ∪ ∂⁻A_z) ∩ R_z\| ≥ \|∂⁻A_z\| + 1` (and `\|R_z\| ≥ \|∂⁻A_z\| + 1`) |
| `eulerian_sylvester_overlap_defect_primal`, `eulerian_sylvester_overlap_defect_bound`, `eulerian_sylvester_near_disjoint_impossible`, `eulerian_sylvester_disjoint_support_impossible`, `eulerian_sylvester_overlap_sum_ge_three`, `eulerian_sylvester_overlap_sum_ge_four_of_both_nonempty`, `eulerian_generic_sylvester_disjoint_support_impossible` | **Theorem 2 (`Cycle 1 Gap A` closed for all ranks `r ≥ 1`):** exact overlap-defect bounds on any Eulerian simple digraph (no `QFree` needed!), ruling out disjoint supports (`I ∩ S = ∅ ∧ J ∩ R = ∅ ⇒ Z = 0`, untied or tied `X = Y`), yielding `\|O\| + \|O'\| ≥ 3` unconditionally and `\|O\| + \|O'\| ≥ 4` whenever both `O, O'` are nonempty |
| `eulerian_sylvester_reach_cut_primal`, `eulerian_sylvester_reach_cut_dual`, `eulerian_sylvester_reachability_refined_exclusion`, `eulerian_sylvester_qfree_escape_has_long_cycle` | **Theorem 3 (`Cycle 1 Gap B`):** reachability-refined König–Hall overlap exclusion (`A_j` escaping `reachIn G A_j (A_j ∩ O)` forces `\|R_j\| ≥ m_U + 1`) and `QFree(q)` escape-cycle consequence |
| `qfree_overlap_nonspanning`, `qfree_overlap_complete_flag` | **Theorem 2 (`Cycle 1 Gap B`):** `QFree(q)` overlap non-spanning (`finrank span(U '' O) < r`) and adapted complete-flag extraction |

### 17. `ParabolicAndPKER.lean` (3 defs, 23 theorems/lemmas — NEW, `§5.18` Cycle 1 + Gates 2–3)
| Theorem / Definition | Summary |
|---|---|
| `PKER`, `WeightedPKER`, `weightedPKER_implies_pker`, `eqc2_and_pker_implies_mC_nonpos`, `eqc2_and_pker_implies_literalCH3`, `eqc2_and_pker_implies_literalCH4` | **`G2-T1`:** `PKER(Q, c)` unification via rational denominator clearing, independent-set blowup, and cyclic-layer lift (`h = Q k + 1`), deriving `LiteralCH3` (`c = 3/2`) and `LiteralAllQCH 4` (`c = 1`) from `EQC(2) + PKER` |
| `pker_tournaments`, `pker_dags`, `pker_dOutRegular_qfree_d`, `pker_3OutRegular_qfree3_ch3`, `pker_2OutRegular_qfree2_ch4`, `pker_maxDegOut2` | **`G2-T1(1B)` & `C1-1`:** unconditional `WeightedPKER` on all tournaments (`∀ c ≠ 0`) and DAGs (`∀ c ≥ 1`); unconditional `PKER` on all `d`-out-regular `QFree(d)` (`∀ d ≥ 2, c ≥ d/2`, incl. 3-out-regular `QFree(3)` at `c = 3/2` & 2-out-regular `QFree(2)` at `c = 1`) and all `Δ⁺ ≤ 2` digraphs (`∀ c ≥ 1`) |
| `cut_minimization_identity`, `ParabolicEnvelopeHolds`, `parabolicEnvelope_pointwise_iff_clipping`, `parabolicEnvelope_iff_twoLevel_clipping`, `parabolicEnvelope_implies_mC_nonpos`, `parabolicEnvelope_qfree3_implies_literalCH3`, `parabolicEnvelope_qfree4_implies_literalCH4` | **`G3-6A` & `G2-T3`:** 2-line cut-minimization identity `yᵀ M w = min_S (y^S)ᵀ M w`, exact Parabolic Envelope `PE` ⇔ two-level clipping equivalence on `D` & `D^{rev}`, and direct unrestricted `LiteralCH3` (`θ = 2/3, s² = 4`) & `LiteralAllQCH 4` (`θ = 1, s² = 9`, zero `det M(1) ≠ 0`!) closures |
| `parabolicEnvelope_all_weighted_posets`, `parabolicEnvelope_all_weighted_height3_dags` | **`G2-T3(3)` & `C2-1`:** unconditional full `PE` (`∀ θ ∈ [-2, 2]`) on all weighted posets (via `allQ_weighted_poset_clipping`) and all weighted height-3 non-transitive DAGs |
| `deltaOutGe2_pointwise_kBall_ge_two_k`, `deltaInGe2_pointwise_kInBall_ge_two_k`, `deltaOutGe2_ch_allK`, `maxDegOut2_unweighted_pbK_oaiK_gBar2k`, `twoInRegular_weighted_oaiK` | **`G3-1`:** all-`k` `δ⁺ ≥ 2` pointwise ball growth (`\|B_k^+(u) \ {u}\| ≥ 2k`, zero `Δ⁺` or `d⁻` bound!) via Punctured Caccetta–Häggkvist & `key_arc_count_lemma`, plus dual `δ⁻ ≥ 2`, self-contained `CH` (`n ≥ 2k + 1`), Corollary `G3-1a` (`Δ⁺ ≤ 2` unweighted `OAI(k)`, `PB(k)`, half-girth `Gbar_{2k}`), and Corollary `G3-1b` (2-in-regular weighted `OAI(k)`) |

### 18. `BHallAndDetuning.lean` (9 defs, 27 theorems/lemmas — NEW, `§5.19` Cycle 2 Slot 3 + Carbon `Lemma D2`)
| Theorem / Definition | Summary |
|---|---|
| `twoBallSet`, `arcSet`, `twoStepSet`, `bHallFP`, `bHallFQ`, `BHallHolds`, `BMHallHolds`, `genericArcMat`, `HasArcMatchingRank` | Pure combinatorial `H_2`, `A`, `A^2`, `F_P(W)`, `F_Q(W)`, `($\mathcal{B}$-HALL)` / `($\mathcal{B}^{(m)}$-HALL)` predicates, generic arc-only `MvPolynomial` matrix (zero diagonal indeterminates), and arc-matching-rank predicate |
| `twoBallSet_card_eq`, `arcSet_card_eq`, `arcSet_subset_twoBallSet`, `twoStepSet_subset_twoBallSet`, `bMHallHolds_iff_bHallHolds_of_isEulerian`, `bHallFP_twoBallSet`, `bHallFQ_twoBallSet`, `HasArcMatchingRank.rev_transpose` | Basic cardinality, subset, Eulerian equivalence, full-ball, and reversal-transpose helper lemmas |
| `bHall_implies_unweighted_eulerian_eqc2`, `bHall_qfree4_implies_weightedEulerianCH4`, `bMHall_implies_meqc2` | **Theorem `3A-3(1)`:** `($\mathcal{B}$-HALL)` at `W = H_2(D)` gives `2|A| ≤ |H_2|` and chains directly into Weighted-Eulerian & Regular `CH(4)` with **zero linear algebra or determinants** |
| `ttFree_bMHall_unconditional`, `ttFree_meqc2_unconditional`, `eulerian_twoStep_ge_arcs` | **Theorem `3A-3(2)`:** 5-line AM–GM fractional matching (`α_{uv} = m_u² / (m_u² + m_v²)`) closing unconditional `($\mathcal{B}^{(m)}$-HALL)` and `M-EQC2` on **all** finite TT-free digraphs (arbitrary non-Eulerian!), plus `\|A^2\| ≥ \|A\|` on every Eulerian digraph |
| `eulerian_rectangle_bHall` | **Theorem `3A-3(3)`:** unconditional `($\mathcal{B}$-HALL)` on **every rectangle** `(S × T) \ Δ` on every finite Eulerian `QFree(2)` digraph (rational-free `4×` integer proof) |
| `carbon_lemma_D2`, `carbon_lemma_D2_poly`, `carbon_lemma_D2_left_poly` | **Carbon `Lemma D2`:** 8-line all-rank strict two-sided transcendence lemma over any field `L` of any characteristic (`supp(XZ) ⊆ A` + double-domination from `Y`-constancy `⇒ Z = 0`) |
| `single_scalar_detuning_identity`, `ttFree_detuning_reduces_to_scaled_commutant`, `genericArcMat_det_ne_zero_iff_matching`, `genericArcMat_hasArcMatchingRank`, `eulerian_degree_monotonicity_lemma`, `scaled_commutant_rank_eq_forces_zero_mul`, `single_scalar_detuning_rank_eq_closure`, `ttFree_rankEq_sylvester_injective`, `ttFree_cycleCoverable_sylvester_injective` | **Theorem `3A-2`:** single-scalar detuning reduction to `B P = t P B`, `range B ⊕ ker B` block-diagonalization + `charpoly` killing (`Transcendental K t`, zero `AlgebraicClosure`!), and all-rank/all-characteristic injectivity of `(I + B, I + t B)` on TT-free Eulerian `rank(B²) = rank(B)` and cycle-coverable digraphs |

### 19. `InRegularPKERAndIsotonePE.lean` (3 defs, 20 theorems/lemmas — NEW, `§5.19` Cycle 2 Slot 2 + Gate 3 `G3-2`/`G3-3`)
| Theorem / Definition | Summary |
|---|---|
| `pker_dInRegular_qfree_d`, `pker_2InRegular_qfree2`, `pker_3InRegular_qfree3_ch4_ch3`, `pker_4InRegular_qfree4_ch3` | **Theorem `S2-3`:** 8-line unconditional unweighted `PKER(c)` on **all** `d`-in-regular `QFree(d)` digraphs (`d ≥ 2, c ≥ (d - 1)/2`), closing 2-in-regular `QFree(2)` (`c ≥ 1/2`), 3-in-regular `QFree(3)` (`c = 1, 3/2`), and 4-in-regular `QFree(4)` (`c = 3/2`) |
| `deltaOutGeD_qfreeD_twoBall_ge_two_d`, `deltaInGeD_qfreeD_twoInBall_ge_two_d`, `dRegular_qfreeD_weighted_pb2_oai2_gBar4`, `dInRegular_qfreeD_weighted_oai2`, `deltaOutGeD_qfreeD_order_ge_three_d_add_one` | **Theorem `G3-3`:** all-`d` `δ⁺ ≥ d` `QFree(d)` `2d ≤ \|B_2^+(u) \ {u}\|` (dual `δ⁻ ≥ d`), `n ≥ 3d + 1`, uniform-dual weighted `PB(2)`/`OAI(2)`/`Gbar_4` on all `d`-regular `QFree(d)`, and weighted `OAI(2)` on all `d`-in-regular `QFree(d)` |
| `deltaOutGe3_qfree3_threeBall_ge_nine`, `deltaInGe3_qfree3_threeInBall_ge_nine`, `threeRegular_qfree3_weighted_pb3_ch3_ch4_gBar6`, `threeInRegular_qfree3_weighted_oai3`, `deltaOutGe3_ch3_and_ch4` | **Theorem `G3-2`:** `δ⁺ ≥ 3` `QFree(3)` `9 ≤ \|B_3^+(u) \ {u}\|` (dual `δ⁻ ≥ 3`), weighted `PB(3)`, `CH(3)`, `CH(4)`, and half-girth `Gbar_6` on all 3-regular `QFree(3)` digraphs, weighted `OAI(3)` on 3-in-regular `QFree(3)`, and `δ⁺ ≥ 3` `CH(3)` (`n ≥ 10`) / `CH(4)` (`n ≥ 13`) |
| `ParabolicEnvelopeHoldsGen`, `ShiftedPinballPE`, `shiftedPinballPE_implies_pe`, `weakOrder_isotone_pe`, `tt_tournament_blowup_pe`, `star_skew_minimax_pe`, `theta_two_endpoint_pe` | **Theorem `S2-1`:** Shifted Pinball `PE` bridge, weak-order ordinal-sum `PE` (incl. all weighted `TT_k[T_1, …, T_k]` tournaments, closed-form clamped suffix sums), star skew-minimax `PE` (greedy threshold fill, zero ODE), and `θ = 2` endpoint closure on all finite posets via skew-averaging over `S = {b ∈ min(P) : z ≻ b}` |
| `pathP4`, `weighted_P4_full_pe` | **Theorem `S2-4`:** explicit 4-branch monotone-cut (`{0}`, `{0,1}`, `{0,1,2}`) proof of full `PE` on all weighted directed paths `P_4` (`∀ w ≥ 0, ∀ θ ∈ [-2, 2]`) |

### 20. `SixRegularCH4AndBHall.lean` (5 defs, 25 theorems/lemmas — NEW, `§5.20` Cycle 3 Slot 1 + Slot 2)
| Theorem / Definition | Summary |
|---|---|
| `dRegular_qfree_pred2_eqc2`, `five_regular_qfree3_eqc2`, `six_regular_CH4_unconditional` | **Headline `Slot 1 Thm S1-5`:** unconditional `EQC(2)` for all `d ≥ 5` `d`-regular `QFree(d - 2)` digraphs (2-tier integer charging `d - 1` vs `d` targeting `d(d - 1)`, Case A spanning `C_d` + Case B `(d-1)`-cycle subcases), corollary `5`-regular `QFree(3)` `EQC(2)`, and **new open `CH(4)` case: every `6`-regular `QFree(4)` digraph has `25 ≤ n`** |
| `bHall_of_capacity_split`, `bMHall_of_capacity_split`, `HasBMHallMatching`, `bMHallHolds_iff_hasBMHallMatching`, `HallPredHolds`, `HallSuccHolds`, `hallPred_implies_bHall`, `hallSucc_implies_bHall`, `hallPred_implies_bMHall`, `hallSucc_implies_bMHall` | **Capacity-split & `Prop C3-P1`:** fractional capacity-split bridges to `BHallHolds`/`BMHallHolds`, Hall-matching characterization via `Finset.all_card_le_biUnion_card_iff_exists_injective`, and In-Predecessor / Out-Successor Hall ⇒ `BHallHolds` & `BMHallHolds` |
| `abelian_qfree2_sumset_hall`, `abelianQFree2Cayley`, `abelian_qfree2_cayley_bHall`, `abelian_qfree2_cayley_eqc2`, `abelian_qfree4_cayley_CH4` | **Headline `Slot 2 Thms 1–2` (`Thm C3-AB`):** Kneser induction via `kneser_two` proving `|S| ≤ |(D + S) \ D|` on every finite `AddCommGroup` `QFree(2)` generating set, yielding universal `BHallHolds` & `EQC(2)` on all finite Abelian `QFree(2)` Cayley digraphs, plus on `QFree(4)` `4|S| + 1 ≤ |G|`, `WeightedCHAt 4`, and uniform-Eulerian `x = 1/|G|` `CH(4)` *(honest clarification: full non-uniform Weighted-Eulerian `CH(4)` on Abelian `QFree(4)` Cayley digraphs embeds arbitrary Eulerian `QFree(4)` digraphs and so is equivalent to the open conjecture)* |
| `dInRegular_acyclicNbr_hallPred_and_bHall`, `dOutRegular_acyclicNbr_hallSucc_and_bHall`, `dRegular_qfree_d_bHall`, `IsTournament`, `regTournament_le9_hallPred` | **`Slot 2 Thm 3` / `Slot 1 Thm S1-4(a)`:** `d`-in-regular / `d`-out-regular acyclic-neighborhood (incl. `d`-regular `QFree(d)`) `HallPred`/`HallSucc` & `BHallHolds`, plus `HallPred` on all regular tournaments with `n ≤ 9` |
| `poset_bUnifHall_and_bMHall`, `poset_bMHall`, `poset_strict_linial_shoshani`, `regTournament_bHall`, `maxDeg2_eulerian_bHall`, `dRegular_qfree_pred_bHall`, `bMHall_L_DEL1` | **`Slot 1 Thms S1-1, S1-2, S1-3, S1-4(b), S1-6(1)`:** strict Linial–Shoshani & `BMHallHolds` on all finite posets, `BHallHolds` on regular tournaments, `Δ ≤ 2` Eulerian digraphs, and `d ≥ 3` `d`-regular `QFree(d - 1)` digraphs, plus backwards `L-DEL1` deletion law `BMHallHolds (D - e) → BMHallHolds D` |

### 21. `IrregularPKERAndStrongPE.lean` (10 defs, 28 theorems/lemmas — NEW, `§5.20` Cycle 3 Slot 3)
| Theorem / Definition | Summary |
|---|---|
| `deltaInLe2_qfree2_pker`, `deltaInLeQ_qfreeQ_deltaOut_ge_deltaIn`, `dInRegular_qfreeQ_pker_half`, `four_inRegular_qfree4_pker_ch4`, `nearInRegular_qfreeQ_pker`, `inDeg_3_4_qfree4_pker_ch4`, `irregular_boundedInDeg_spread_pker`, `irregular_boundedInDeg_boundary_pker`, `inDeg_1_3_qfree3_pker_ch3`, `inDeg_2_4_qfree4_pker_ch3` | **`Slot 3 Thms 3C-1, 3C-2`:** unconditional `PKER(Q, c)` closures for all `Δ⁻ ≤ 2` `QFree(2)` (`∀ c > 1/2`), universal out-degree floor `δ⁺ ≥ δ⁻` (`Δ⁻ ≤ Q, c ≥ 1/2`), all `d`-in-regular `QFree(Q)` (`d ≤ Q, ∀ c ≥ 1/2`, incl. `4`-in-reg `QFree(4)`), near-in-regular `{d-1, d}` (`∀ c > 1/2`, incl. `{3,4}` at `c=1`), and irregular spread/boundary bounds (`1≤d⁻≤3` `QFree(3)` & `2≤d⁻≤4` `QFree(4)` at `c=3/2`) |
| `beyondGirth_inRegular_succ_pker`, `five_inRegular_qfree4_pker_ch4`, `beyondGirth_inRegular_le2Q_pker`, `beyondGirth_nearInRegular_pker`, `inDeg_4_5_qfree4_pker_ch3` | **`Slot 3 Thm 3C-3` (Beyond-Girth `PKER`):** via `deltaInGe2_pointwise_kInBall_ge_two_k`, closes all `(Q+1)`-in-regular `QFree(Q)` (`∀ c > 1/2`, incl. `5`-in-reg `QFree(4)` at `c=1`), all `d`-in-regular (`d ≤ 2Q`), and near-in-regular `{Q, Q+1}` `QFree(Q)` (`∀ c > 1`, incl. `{4,5}` `QFree(4)` at `c=3/2`) |
| `posetQuadQ`, `IsotoneSkewConeR`, `IsUpSet`, `posetSymE`, `posetSkewU`, `StrongQuadSionPE`, `strongQuadratic_universal_identity`, `strongQuadSionPE_implies_shiftedPinballPE`, `strongQuadSionPE_implies_full_PE` | **`Slot 3 Thm 3A-1(5)` (`S2-C1b++`):** exact universal strong-quadratic identity, Shifted Pinball `PE` bridge, and full `PE` (`∀ θ ∈ [-2, 2]`) for all unbounded `C ∈ R(P)` from `S2-C1b++(P) ∧ S2-C1b++(P.rev)` |
| `strongQuadSionPE_singleton`, `posetSeries`, `posetSeries_isTransitive`, `strongQuadSionPE_series`, `posetParallel`, `posetParallel_isTransitive`, `strongQuadSionPE_parallel`, `modSubst`, `modSubst_isTransitive`, `strongQuadSionPE_modular_subst`, `posetN`, `posetN_isTransitive`, `strongQuadSionPE_N_poset`, `strongQuadSionPE_N_poset_rev` | **`Slot 3 Thm 3A-2` (`Gen(⊕, ⊔, N[·])`):** closure of `StrongQuadSionPE` under singletons, series `⊕`, parallel `⊔`, general modular substitution `P[Q_1, …, Q_k]`, and the 4-vertex prime `N`-poset + dual `N.rev` via explicit 3-piece curve & exact 4-term SoS *(honest fix: corrected Slot 3 cone inequality typo from `C_{01} ≥ -C_{03}` to the true `C_{01} ≤ C_{03}` implied by `1 ≻ 3, 0 ∥ 1, 3`)* |

### 22. `VertexTransitiveBHallAndCommutant.lean` (2 defs, 16 theorems/lemmas — NEW, `§5.21` Astra #1)
| Theorem / Definition | Summary |
|---|---|
| `vertexTransitive_oriented_hallSucc`, `vertexTransitive_oriented_hallPred`, `vertexTransitive_oriented_bHall`, `vertexTransitive_oriented_eqc2`, `vertexTransitive_oriented_qfree4_ch4` | **Astra #1 Thm 2 (zero group theory):** Hamidoune submodular-boundary (`K_x` + marked-arc automorphism transport) proof that **every** finite vertex-transitive `OrientedDigraph n` satisfies `HallSuccHolds`, `HallPredHolds`, `BHallHolds`, and `2|A| ≤ |H_2|`, plus `4 d + 1 ≤ n` and `WeightedCHAt 4` on `QFree(4)` |
| `nonabelian_group_qfree2_cayley_hall` | **Conj `C3-NA` (all finite groups, Abelian or non-Abelian, both product orders):** for any `D ⊆ Γ` with `1 ∉ D` and `Disjoint D (D.image (·⁻¹))` and any `S ⊆ D`, both `|S| ≤ |(D * S) \ D|` and `|S| ≤ |(S * D) \ D|` via left-translation transitivity on `Cay(Γ, D)` |
| `BUnifHalfHall`, `bUnifHalfHall_implies_bMHall`, `ttFree_oriented_bUnifHalfHall`, `ttFree_oriented_bMHall` | **Astra #1 Thm 3:** explicit uniform-demand half-nonarc split (`p = min(a, d_j^+ / (2 d_i^+))`, `q = min(b, d_i^- / (2 d_j^-))`) closing `BUnifHalfHall` and `BMHallHolds` unconditionally on **all** TT-free oriented graphs (zero degree assumptions) |
| `genericRelArcMat`, `generic_rel_nilpotent_chain_exists_lt_inDeg`, `generic_nilpotent_chain_exists_lt_inDeg` | **Astra #1 Lem 4 (all ranks, all characteristics):** Vandermonde specialization over `FractionRing (MvPolynomial (Fin n) 𝔽)` proving that any nonzero kernel vector `B^k u = 0` (`k ≥ 1`) for the generic arc matrix visits some `v ∈ ⋃_{a < k} supp(B^a u)` with `inDeg v < |supp u|` |
| `eulerian_rel_scaled_commutant_eq_zero`, `eulerian_scaled_commutant_eq_zero`, `eulerian_independent_commutant_eq_zero`, `ttFree_eulerian_detuned_sylvester_injective`, `ttFree_eulerian_untied_sylvester_injective` | **Astra #1 Thm 5 & Cor 5.1 (all ranks, all characteristics):** on every Eulerian loopless digraph (general `Bool` or `OrientedDigraph`), only `P = 0` solves `B P(t) = t P(t) B` or independent `B_X P = P B_Y`; hence both detuned `(I + B, I + t B)` and untied `(I + B_X, I + B_Y)` Sylvester maps are injective on **all** TT-free Eulerian oriented graphs |

### 23. `ThreeRegAllKPBAndIntervalPE.lean` (3 defs, 13 theorems/lemmas — NEW, `§5.21` Astra #2)
| Theorem / Definition | Summary |
|---|---|
| `threeRegular_qfreeK_exterior_bound`, `threeRegular_qfreeK_exists_kOutBall_ge_threeK`, `threeRegular_qfreeK_unweighted_pbK` | **Astra #2 §5 (all `k ≥ 2`):** submodular-boundary + shortest-cycle exterior bound `2k - a < |T|` (`a ∈ {1, 2}`), terminal-SCC reduction giving `∃ u, 3k ≤ |B_k^+(u)|`, and reversal corollary closing unweighted `PB(k)` for **all** `k ≥ 2` on all doubly `3`-regular `QFree(k)` digraphs |
| `strongQuadSionPE_of_incomp_row_criterion` | **Astra #2 §2.2:** symmetric incomparable-pair residual criterion (`α_{ij}` downward-monotone, zero-total / nonpositive-up-set rows `d_{ij} = w_j(p_j - α_{ij})`) implying full `StrongQuadSionPE` |
| `IsIntervalOrder`, `strongQuadSionPE_intervalOrder`, `ferrersPoset`, `ferrersPoset_isIntervalOrder`, `strongQuadSionPE_ferrers`, `ferrersPoset_full_PE` | **Astra #2 §2.3:** Markov-operator harmonic function `H(J)` + Helly commutator `T_B T_U H ≥ T_U T_B H` closing `StrongQuadSionPE` on **all** finite interval orders, and full `PE` (`∀ θ ∈ [-2, 2]`, all `C ∈ R(F_m)`) on all Ferrers staircases `F_m` (`m ≥ 1`, incl. `F_3`) |
| `crownPoset`, `strongQuadSionPE_crown`, `crownPoset_full_PE` | **Astra #2 §2.4:** balanced (`c ≤ d`) and heavy (`c > d`, exact SoS `(a+b+c+d)(aXP+bYQ+cXY+dPQ) = ((a+d)P+(b+c)Y)² + (ab-cd)(q-x)(y-p)`) proof of `StrongQuadSionPE` and full `PE` on all weighted crowns `Crown_m` (`m ≥ 2`) *(honest fix: dropped the false 4th efficiency conjunct `x(1 - y) = 0` since `top i_0 ∥ bot i_0`)* |
| `twoBall_preserving_arcDeletion_pe`, `twoBall_preserving_strict_arcDeletion_no_nonneg_row` | **Astra #2 §3.1:** `H_2`-preserving arc deletion `D_0 ↦ D` transfers `ParabolicEnvelopeHolds`, and strict arc deletion rules out nonnegative rows |
| `cyclePower_tightVertex_pker_regular` | **Astra #2 §1.1:** for `c > 1/2` on `QFree(2)`, a `k`-power of an `h`-cycle with `-(2 M(c) 1)_i ≤ 0` and one vertex of out-degree `k` forces every cycle vertex to have `outDeg = inDeg = k` |

### 24. `GeneralReductionsAndTransfer.lean` (10 defs, 29 theorems/lemmas — NEW, `§5.22` Astra A §1 + Astra B §§1.1, 2, 6.1)
| Theorem / Definition | Summary |
|---|---|
| `WeightedEulerianCH4`, `weightedEulerianCH4_implies_row_le_one`, `circulantBlock`, `circulantBlock_outDeg`, `circulantBlock_inDeg`, `circulantBlock_isEulerian`, `circulantBlock_not_hasDirectedCycleLe_four`, `circulantBlowup`, `circulantBlowup_not_hasDirectedCycleLe_four`, `circulantBlowup_outDeg`, `circulantBlowup_inDeg`, `circulantBlowup_arcCount`, `unweighted_eulerian_qfree4_four_arcs_le_iff_weightedEulerianCH4`, `asymptotic_eulerian_qfree4_implies_weightedEulerianCH4` | **Astra B §1.1 (Circulant-Blowup Diagonal Recovery):** replaces vertex `i` by `J(4 k a_i, k a_i - 1)` with complete joins, proving exact equivalence between unweighted Eulerian `QFree(4)` `4\|A\| ≤ m(m - 1)` and full real `WeightedEulerianCH4`, plus asymptotic `4\|A\| ≤ (1 + o(1)) m²` sufficiency |
| `IsTriangleFreeMarking`, `triangleFreeMarking_iff_twoBall_subset`, `triangleFreeMarking_not_hasDirectedCycleLe_four`, `qfree4_exists_host_tournament`, `cyclicShiftBalanceLift`, `tournament_triangle_marking_iff_weightedEulerianCH4`, `tournament_triangle_marking_implies_weightedEulerianCH4` | **Astra B §2, Theorem 2 (Pure Tournament Directed-Triangle-Marking Equivalence):** characterizes `A ⊆ T` using ≤ 1 arc per directed 3-cycle of `T` via `A.cumBall 2 ⊆ T` (automatically `QFree(4)`), constructs host tournaments for every `QFree(4)` digraph, builds the `h = 4M + 1` cyclic-shift balance lift with exact `ℤ` identity `4\|A_lift\| - (hn)(hn-1) = h(4 ∑ min(d⁺, d⁻) - n(n-1))`, and proves exact equivalence with `WeightedEulerianCH4` |
| `outBdry`, `outClos`, `extSet`, `IsLocalMinFragment`, `internalKOutBall`, `biUnion_outNbrs_eq_kOutImage`, `outClos_eq_closedOutBall_one`, `outClos_union`, `outBdry_add_card_eq_outClos`, `card_internalKOutBall_eq_induced`, `minFragment_exterior_expansion`, `minFragment_ball_transfer`, `minFragment_saturated_ball_identity`, `minFragment_rev_pb_transfer`, `subsetDeficitK_minFragment_exterior_lt` | **Astra A §1 (Universal Sharp Minimum-Fragment Ball Transfer):** exterior expansion `(1)`, sharp subtraction-free `ℕ` ball transfer `(2)` (plus induced-subdigraph bridge `card_internalKOutBall_eq_induced`), saturated exact partition identity `(3)`, reversal `PB(k)` transfer & `ℤ` surplus `(6)`, and unamplified `SubsetDeficitK` exterior bound `\|extSet D S\| < (k - 1) \|outBdry D S\|` |
| `sylvesterOp`, `sylvesterOp_mem_twoBall`, `rectangle_moment_preservation_kernel_bound` | **Astra B §6.1, Eq. `(9)` (Sharp Rectangle Moment-Preservation Obstruction):** over any field `𝔽` and any `OrientedDigraph n`, rank-`p` left moment preservation `C X e_j = λ_j C e_j` on `S` (with `S × T ⊆ A(D)`, `\|U₀\| < p`, `\|V₀\| < \|T\|`) forces `(p - \|U₀\|)(\|T\| - \|V₀\|) ≤ finrank ker (sylvesterOp 𝔽 D X Y)` |

### 25. `TournamentFlagAndHodge.lean` (7 defs, 18 theorems/lemmas — NEW, `§5.23A` `Ext #2` Thms 1(3), 2(3), 3, 4, 6(1))
| Theorem / Definition | Summary |
|---|---|
| `transHypCount`, `cyc3Count`, `IsCirculation`, `skew_simplicial_hodge_identity`, `tournament_simplicial_hodge_split`, `tournament_hypotenuse_cycle_balance`, `tournament_subtournament_hyp_sum`, `tournament_circulation_conservation`, `tournament_moon_three_cycle_identity`, `tournament_c3Total_le`, `eulerian_dtm_master_conservation` | **`Ext #2` Thm 3:** exact simplicial Hodge 1-Laplacian split `n‖x‖² = ‖∂₁x‖² + ‖d₁^tr x‖² + ‖d₁^cyc x‖²`, hypotenuse-cycle balance, Landau subtournament arc sum, circulation conservation, Moon's exact 3-cycle identity `8 c₃ + 3 ∑(2d⁺ - (n-1))² = n(n-1)(n+1)` + corollary `8 c₃ ≤ n(n²-1)`, and Master Conservation Identity (`Eq. 3.4`) for Eulerian binary DTMs |
| `IsFractionalDTM`, `fractional_dtm_circulation_real_t_bound`, `fractional_dtm_circulation_int_t_bound`, `fractional_dtm_circulation_sqrt_bound`, `fractional_dtm_circulation_two_div_sqrt3_bound`, `fractional_dtm_circulation_closed_le_7`, `unweighted_eulerian_qfree4_two_div_sqrt3`, `weightedEulerianCH4_unconditional_two_div_sqrt3` | **`Ext #2` Thm 4:** unconditional all-`n` `√((n²+2)/3) - 1 < (2/√3)(n-1)/2` fractional DTM circulation bound, exact closure for all tournaments `2 ≤ n ≤ 7`, unweighted Eulerian `QFree(4)` `2/√3` bound, and **unconditional all-`n` `2/√3` bound for ALL Weighted-Eulerian `QFree(4)` digraphs** via `circulantBlowup` |
| `huberPenalty`, `huberTiltFunctional`, `transitiveTournament`, `huberTilt_transitive_tournament_eq_half`, `fractional_dtm_eulerian_iff_unbalanced`, `discrete_circulation_span_ineq` | **`Ext #2` Thms 1(3), 2(3), 6(1):** exact polynomial identity `Ψ(TT_n, TT_n, w) = 1/2` for all `w ∈ Δ_n`, fractional cyclic-balancing lift (`h = 4M + 1`) equivalence between Eulerian and unbalanced fractional DTM bounds, and sharp discrete circulation-span inequality (`Eq. 6.1`) |

### 26. `AllQComplementaryPencil.lean` (6 defs, 30 theorems/lemmas — NEW, `§5.23B` `Ext #4` E4-1, E4-2(2B), E4-3(3A–3B), E4-5(5A–5B) + `Astra v12` §V.1)
| Theorem / Definition | Summary |
|---|---|
| `compBallSymMat`, `compSymCoreMat`, `compNormCoreMat`, `compPencilMat`, `gUnderMat`, `AllQParabolicEnvelopeHolds`, `compBallSymMat_apply`, `compSymCoreMat_apply`, `compSymCoreMat_symm`, `compPencilMat_apply`, `compPencilMat_midpoint_eq_compBallMat`, `compNormCoreMat_poset_invariant`, `gUnder_qfree_ge_ch_pred`, `gUnder_qfree_le_zero_implies_weightedCH_pred`, `gUnder_qfree_le_zero_implies_literalCH_pred`, `gUnder_halfGirth_ge_eulerian_ch`, `gUnder_halfGirth_le_zero_implies_weightedEulerianCH_row`, `compPencilMat_quad_eq`, `allQ_parabolic_clipping_exact_identity`, `allQ_parabolic_iff_clipping`, `allQ_parabolic_iff_cutMin`, `allQ_parabolic_iff_tiltedCut`, `allQ_parabolic_endpoints_unconditional`, `allQ_parabolic_at_gBar_implies_literalAllQCH`, `allQ_parabolic_at_halfGirth_gBar_implies_literalCH_m_and_2m`, `phi_gBar_sq_sub_phiMin_sq_eq` | **`Ext #4` E4-1:** canonical all-`q` pencil `M^{(q,r)}(λ)` & left endpoint `G̲_q^{(r)}`, poset invariance `Ẽ^{(q,r)} = (A + Aᵀ)/2`, `CH(q-1)` & half-girth Eulerian-row dominations, 4-way parabolic–clipping–cut-min–tilted-cut equivalence, unconditional `φ = ±2` endpoints, `Gbar_q` & half-girth `m, 2m` closure bridges, and exact margin `φ(Gbar_q)² - φ_min(q)² = 16/q² > 0` |
| `compPencilMat_transpose_eq_rev`, `splitGameMat_transpose_eq_rev`, `ballPreserving_deletion_exact_ratio_identity`, `ballPreserving_arcDeletion_transfers_allQ_PE`, `allQ_PE_all_weighted_posets`, `allQ_PE_all_weighted_height3_dags`, `allQ_PE_hrSaturated_dags_sharpWindow`, `allQ_PE_boundedHeight_dags_sharpWindow` | **`Ext #4` E4-2(2B), E4-3(3A–3B), E4-5(5A):** transpose–reversal self-duality, exact quadruple-coincidence deletion-ceiling identity & sharp-window (`4(1 - 4/q) ≤ φ² ≤ 4`) ball-preserving arc-deletion transfer (incl. `φ = 0` at `q = 4`), full `[-2, 2]` `PE` on all weighted posets and height-3 DAGs, and growing-height-`(r+1)` (incl. `⌊q/2⌋+1` for `Gbar_q`) `H_r`-saturated DAG `PE(q)` closures |
| `shellSkew_dualCone_comparison`, `signedTransport_implies_parabolicEnvelope` | **`Ext #4` E4-5(5B) + `Astra v12` §V.1:** shell-skew dual-cone sandwich `G_{r,q-r}ᵀ y ≤ (M_comp^{(q,r)})ᵀ y ≤ G_{q-r,r}ᵀ y`, and exact trapezoid knot identity + finite simultaneous signed transport sufficiency for `PE` |

### 27. `GirthPartitionCohomology.lean` (4 defs, 15 theorems/lemmas — NEW, `§5.23C` `Ext #1` Thms 1, 2(2–3), 4, 8(1) + `Astra v12` §IV.1, Eq. 0.1)
| Theorem / Definition | Summary |
|---|---|
| `girthPartition_fourCycle_top_strata`, `girthPartition_fourCycleDiagIncl_cumBall`, `girthPartition_fourCycleDiagIncl_distStratum` | **`Ext #1` Thm 1:** all-`q` girth-partition complex (`r₁+r₂+r₃+r₄ = q+1`), forcing top exact distance strata and instantiating `FourCycleDiagIncl` on both `cumBall` and `distStratum` |
| `cycTwoStepRel`, `twoHoleCount`, `acycTwoStepCount`, `qfree4_C21_fourCycleDiagIncl`, `qfree4_M4_fourCycleDiagIncl`, `qfree4_C12_fourCycleDiagIncl`, `qfree4_excess_eq_C21_cohomology`, `qfree4_excess_eq_M4_cohomology`, `qfree3_H0_C12_iff_arc_closed_mul` | **`Ext #1` Thm 2(2–3):** `C_{21}^•` & `M_4^•` exact `ℤ` cohomological excess identities (`- 2 g(D)` and `- 2|N_2^{acyc}| - 2 g(D)` over any field `𝔽`), `C_{12}^•` diagonal inclusion on `QFree(4)`, and exact Gen 2 ↔ Gen 5 dictionary `Z ∈ ker K₁(C_{12}^•(B,B)) ↔ supp(BZ), supp(ZB) ⊆ A` on `QFree(3)` yielding detuned Sylvester kernel pairs |
| `c3free_outNbrs_fas_deficit_bound`, `dOutRegular_acyclicNbr_qfree4_four_arcs_le_sub_holes`, `stronglyConnected_qfree4_gap_connected` | **`Ext #1` Thms 4, 8(1):** `FAS`-deficit Hall bound on `C_3`-free digraphs, `4|A| + 2 g(D) ≤ n(n-1)` on every `d`-out-regular `QFree(4)` digraph with acyclic out-neighborhoods, and universal gap-connectivity of every strongly connected `QFree(4)` digraph |
| `IsComplementaryHost`, `qfree_iff_exists_complementaryHost`, `walk_observation_covariance_decomp`, `walk_observation_refinement_mono` | **`Astra v12` §IV.1 & Eq. 0.1:** exact all-length complementary host characterization `QFree(q) ↔ ∃ a, IsComplementaryHost D q a` (`q ≥ 2`), walk-observation conditional-variance decomposition, and PSD refinement monotonicity |

### 28. `WalkCovarianceAndWitnessBridge.lean` (14 defs, 24 theorems/lemmas — NEW, `§5.24A` `Astra DATG v12 Track A`)
| Theorem / Definition | Summary |
|---|---|
| `walkCovQuadOn`, `walkCovQuad`, `walkCovQuad_eq_sub_between`, `walkCovQuad_eq_pairSum`, `walkCovQuadOn_le_shift`, `walkCovQuad_mono_subset`, `walkCov_routing_load_lower_bound`, `walkCov_two_slot_prefix_bound` | **`Track A` §§1.1–1.2 (Eqs. 1, 3, 4):** fiber variance linked to `walk_observation_covariance_decomp`, exact pair-sum formula, variational shift & subset monotonicity, spectral routing load `L⁻¹` bound, and two-slot prefix routing inequality |
| `markov_weighted_l2_contraction`, `piAdjoint`, `hsPiNormSq`, `hsPiNormSq_piAdjoint`, `piAdjoint_one`, `piAdjoint_add`, `piAdjoint_sub`, `piAdjoint_smul`, `piAdjoint_mul`, `markov_alternating_sixteenth_bound`, `resolvent_skew_factorization` | **`Track A` §§2.2, 4.1 (Eqs. 8, 12):** weighted `L²(π)` Markov contraction, `π`-adjoint Hilbert–Schmidt calculus, universal `1/16` alternating-cycle bound `‖(I - P) T (I - P)‖²_{HS(π)} ≤ 16 ‖T‖²_{HS(π)}`, and invertible finite-time orientation recovery (`Q - Q^*`, `a I + u Q = a R`, `Q(I - u P) = a P`, and exact `1/4` projection loss) |
| `occupancyMean`, `occupancyMeanLen`, `occupancyTraceCov`, `occupancySelfCollision`, `occupancy_collision_eq_sum_sq`, `interior_occupancy_disjoint_packing_bound`, `interior_occupancy_low_trace_bound`, `subsetProb`, `survProb`, `jointOccupancyMean`, `indEnergy`, `occupancy_independent_energy_survival_bound`, `arc_spectral_gap_to_witness_survival`, `arc_head_reward_collision_identity` | **`Track A` §§6.1–6.2, 6.5 (Eqs. 16, 16a, 18, 18b):** exact collision identity `l - tr K = ∑ p_v²`, pairwise-merging disjoint packing bound `1 ≤ ν_dis D_*` & fractional cover bound, low-trace concentration `∃ v, 1 - p_v ≤ tr K / l`, independent-energy survival `1 ≤ P_surv ℰ_ind` & exact chord inequality, arc-gap convexity survival bound, and head-reward identity |
| `parabolicD`, `allQ_parabolic_mask_loss_sandwich`, `huberCellF`, `huberTilt_minimax_cell_form`, `huberTilt_monotone_and_four_lipschitz` | **`Track A` §§8.1–8.2 (Eqs. 23–25):** parabolic mask-loss sandwich `(1 - \|φ\|/2)² d ≤ D̂_φ - D_φ ≤ (1 + \|φ\|/2)² d`, Huber-Tilt cellwise minimax `IsLeast` form, and monotonicity + sharp `4`-Lipschitz mask-loss bound |

### 29. `AnalyticResolventDATG.lean` (5 defs, 16 theorems/lemmas — NEW, `§5.24B` `Ext #3` §§1–4)
| Theorem / Definition | Summary |
|---|---|
| `fredholmTaylorCoeff`, `fredholmTaylorCoeff_eq_zero_of_lt`, `fredholmTaylorCoeff_diag`, `fredholmTaylorCoeff_q3_tail_nonpos`, `fredholmTaylorCoeff_q4_tail_nonpos` | **`Ext #3` Thms 1.1, 1.2(1–2):** universal closed-form Taylor coefficients `b_j^[q](a)`, forward-difference vanishing for `2 ≤ j < q`, diagonal identity `b_q^[q](a) = (qa - 1)^{q-1}`, and all-`j` tail negativity (`j ≥ 6` at `q = 3` on `[1/3, 1/2]`; `j ≥ 8` at `q = 4` on `[1/4, 1/3]`) |
| `lhp_mobius_cubic_identity`, `lhp_mobius_cubic_nonneg`, `rhp_mobius_cubic_lower_bound`, `lhpSurplusCoeff`, `lhpSurplusCoeff_q3_nonneg`, `lhpSurplusCoeff_q4_nonneg` | **`Ext #3` Lem 2.1, Thm 2.2(2), Lem 2.4:** exact LHP Möbius cubic rational positivity identity, 3-line RHP Möbius cubic lower bound `-3 τ y² / (1 - R τ)⁵`, and all-`k` zero-subdivision Bernstein closure for `q = 3` and `q = 4` |
| `frobNormSq`, `frobInner`, `contraction_pow_frobNormSq_anti`, `riccati_allK_hs_lyapunov_nonpos`, `bilateral_accretive_resolvent_congruence` | **`Ext #3` Thms 3.1(3), 3.2:** contraction power Frobenius monotonicity, exact Riccati all-`k` HS Lyapunov identity `≤ 0`, and bilateral accretive resolvent congruence `N + Nᵀ = Invᵀ (M + Mᵀ + 2 z Mᵀ M) Inv` |
| `fractionalityDefect`, `binary_norm_conservation_defect`, `binary_two_sector_resolvent_hs_bound`, `binary_qfree3_three_sector_trace_bound`, `binary_qfree2m_oriented_reachability_compression` | **`Ext #3` Thms 4.1–4.4 (`R4a`–`R4d`):** binary norm conservation & fractionality defect, unconditional all-`R` 2-sector HS bound, `QFree(3)` 3-sector trace-coupling bound, and all-`m` `QFree(2m)` oriented-reachability compression |

### 30. `SimplicialHodgeAndCirculants.lean` (8 defs, 12 theorems/lemmas — NEW, `§5.24C` `Ext #3` §5)
| Theorem / Definition | Summary |
|---|---|
| `cochainNormSq`, `weightedDiv`, `weightedDivNormSq`, `weightedCurlEnergy`, `hodge1Energy`, `weightedTriSum`, `dirTriTrace`, `binary_twoCoboundary_quantization`, `general_graph_hodge_kbs_identity`, `qfree3_dirTriTrace_eq_zero`, `cochainNormSq_orientation_eq_density`, `hodge_spectral_qfree3_obstruction` | **`Ext #3` Thm 5.1:** weighted simplicial Hodge 1-Laplacian energy, binary 2-coboundary quantization `(1/6)‖δ_1 u‖²_W = (1/6) t_3 + (8/3) T_3`, general-graph Hodge–KBS identity, `QFree(3)` zero-trace & density-norm lemmas, and spectral `QFree(3)` obstruction with Eulerian corollary |
| `harmonic_fraction_sandwich_upper`, `harmonic_fraction_sandwich_lower` | **`Ext #3` Thm 5.3:** two-sided harmonic-fraction sandwich (upper ceiling for both binary `QFree(3)` & coupled `DualRowTri`; lower floor for binary `QFree(3)`) |
| `circUpCurlQuad`, `intervalCirculant_harmonic_mode_zero`, `intervalCirculant_v_ortho_h`, `intervalCirculant_twoMode_split_and_fraction`, `intervalCirculant_v_upLaplacian_eigen`, `intervalCirculant_upLaplacian_sos_maximality` | **`Ext #3` Thm 5.4:** exact 2-mode Hodge decomposition of all tight all-`q` interval circulants `C_n^{1..k}` (harmonic `h(s) = s`, curl eigenvector `v(s) = 2k + 1 - 3s` with `H(0) v = (2k + 1) v`, fraction `(3k + 3)/(4k + 2)`), and all-`k` SOS maximality `(2k + 1) ∑ c_s² - circUpCurlQuad k c = (1/3) W_0(c) ≥ 0` via `ZMod (2k + 1)` |

### 31. `RecursiveHostAndTransfer.lean` (38 defs, 43 public theorems/lemmas — NEW, `§5.25A` `V47` §§1 intro, 2, 2.1, 3, 5, 6)
| Theorem / Definition | Summary |
|---|---|
| `IsProbLaw`, `PassesStrictTest`, `HasStrictPosWitness`, `IsMinimalStrictKernel`, `allOnesMat`, `IsMinimalStrictKernel.no_proper_witness`, `passesStrictTest_restrict`, `strictify`, `strictify_not_hasDirectedCycleLe`, `strictify_outDeg`, `strictify_uniform_margin`, `passesStrictTest_imp_literal_counterexample`, `literalAllQCH_iff_no_strict_test_qfree` | **`V47` §1 intro:** canonical strict `b`-test, minimal strict kernel, rational strictification/blowup, and exact equivalence `LiteralAllQCH q ↔` no strict `1/q`-test on finite `QFree(q)` digraphs (`q ≥ 2`) |
| `DigraphHom`, `DigraphHom.id`, `DigraphHom.comp`, `DigraphHom.map_hasWalk`, `DigraphHom.not_hasDirectedCycleLe`, `PassesStrictTest.pushforward`, `outCommon`, `inCommon`, `mem_outCommon`, `mem_inCommon`, `IsMaxCompletePair`, `enlarge_complete_pair`, `MaxPairType`, `maxPairCard`, `bicliqueAdj`, `bicliqueLeft`, `bicliqueRight`, `bicliqueMk`, `bicliqueAdj_adj_iff`, `bicliqueAdj_complete`, `bicliqueAdj_isMax`, `bicliqueLeft_mk`, `bicliqueRight_mk`, `bicliqueAdj_not_hasDirectedCycleLe`, `hom_to_bicliqueAdj`, `ArcType`, `arcCard`, `lineDigraph`, `lineDigraph_hom_iff_bicliqueAdj_hom`, `baseHost`, `baseHost_not_hasDirectedCycleLe`, `hostTowerSigma`, `hostTowerCard`, `hostTower`, `hostTower_not_hasDirectedCycleLe`, `hostTower_hom_succ`, `hostTower_hom_le`, `WalkK`, `walkKCard`, `iterLineDigraph`, `qfree_hom_hostTower_explicit`, `IsHostAntichain`, `minimal_strict_support_biclique_is_antichain`, `exists_minimal_strict_support`, `literalAllQCH_iff_no_strict_test_on_tower_antichains` | **`V47` §§2, 2.1 (`Eq. 3`):** digraph homomorphisms & strict-test pushforward, maximal-biclique right adjoint `R` preserving `QFree(q)`, exact adjunction `Hom(L(F), G) ↔ Hom(F, R(G))`, universal recursive host tower `G_0 = C_{2q+1}^{1,2}, G_{k+1} = R(G_k)`, explicit window bound `F → G_{2(N+3)q}`, and exact reduction of `LiteralAllQCH q` to induced antichains of the host tower |
| `CyclicIntType`, `cyclicIntAdj`, `cyclicIntSub`, `cyclicIntervalHost`, `baseHost_exists_row_le_one`, `baseHost_no_strict_test`, `cyclicIntervalHost_no_strict_test`, `bicliqueAdj_cyclicIntervalHost_hom_succ`, `hostTower_no_strict_test_le_q` | **`V47` §3 (`Eq. 4`):** cyclic-interval hosts `D_l`, base host `G_0` and `D_l` exclusion of strict `1/q`-test, coherent cyclic-hull map `R(D_l) → D_{l+1}` (`2l < 2q + 1`), and **unconditional descent through all depths `k ≤ q`** |
| `fejerT`, `fejerH`, `fejer_disk_ineq`, `complex_matrix_eigen_trace_and_frob`, `qfree_forced_nonreal_mode`, `exists_stationary_law_of_stochastic`, `stationary_walk_phase_error` | **`V47` §5 (`Eqs. 12–13`):** Fejér-like complex unit-disk inequality, Schur/eigenvalue trace-Frobenius identities, **forced nonreal eigenvalue** `λ` with `|arg λ| > π/(2q)` and `|1 - λ| ≤ (2/r)√(8s/r)`, stationary law existence, and phase-observable error identity |
| `parent_lift_score_eq`, `level_transfer_dual_minimax`, `exact_deletion_test`, `private_representative_alternative`, `selector_loss_lower_bound`, `outside_schur_perturbation_impossible`, `complete_pair_score_min_le_one` | **`V47` §6 (`Eqs. 14–21`):** parent lift score identity, dual minimax transfer certificate, exact deletion test via Neumann series, simultaneous private-representative dichotomy, selector loss bound `≥ 1 - bs`, level-maximum outside-vertex Schur perturbation impossibility, and complete-pair score bound `≤ 1` |

### 32. `MinimalDetSignAndWordBound.lean` (6 defs, 16 public theorems/lemmas — NEW, `§5.25B` `V47` §§1.1, 1.2, 4)
| Theorem / Definition | Summary |
|---|---|
| `integral_pow_mul_exp_neg_mul_Ioi_nat`, `integrableOn_pow_mul_exp_neg_mul_Ioi_nat`, `integral_prod_pow_exp_posOrthant`, `minimalStrictKernel_properties`, `minimalStrictKernel_det_sign`, `minimalStrictKernel_I_add_qA_det_sign` | **`V47` §1.1 (`Eq. 1`):** exact Gamma orthant integrals, minimal strict kernel structure (`H = K⁻¹ ≥ 0, L > 0, p > 0, det(K+cJ) = (1+cL) det K`), **Laplace-transform signed-cone proof** of `(-1)^{h+1} det K > 0` (and `K + cJ` for all `c ≥ 0`), and `(-1)^{h+1} det(I + q A) > 0` |
| `cycleCoverCountEven`, `cycleCoverCountOdd`, `minimalStrictSupport_zeroDiag_properties` | **`V47` §1.2 (`Eq. 2`):** zero-diagonal minimal strict support properties (`(-1)^{h+1} det A > 0`, `x = A⁻¹1 > 0`, `p = A⁻ᵀ1 > 0`, `∑ x = ∑ p = L/(1+bL) < 1/b`, strong connectivity, row/column coordinatewise incomparability, and **odd-cycle-count cycle-cover surplus** with every cycle length `≥ q + 1` under `QFree(q)`) |
| `isValidCountMat`, `validCountMats`, `wordCountZm`, `wordIntegralZm`, `wordCountZm_nonneg`, `wordCountZm_eq_wordIntegralZm`, `exists_sub_one_vec_of_rev_no_strict_test`, `wordCountZm_upper_bound`, `wordCountZm_lower_bound`, `explicit_cutoff_gt_log_two`, `wordBound_criterion_equiv_literalAllQCH`, `wordCountZm_cone_prob_identity`, `wordCountZm_small_t_growth_rate` | **`V47` §4 (`Eqs. 5–11`):** exact equality `Eq. 5 = Eq. 8`, upper estimate `Eq. 9` (`h > 0`), lower estimate `Eq. 10`, explicit finite cutoff `Eq. 7` (`> log 2`), **3-way equivalence** between `LiteralAllQCH q`, full `Eq. 6`, and restricted `Eq. 6` (with quantitative factor `> 2` violation), exact cone-probability identity `Eq. 11`, and small-`t` growth rate `∑ log(1 + t x_j)` |

### 33. `WeightedEulerianNineEighths.lean` (5 defs, 16 public theorems/lemmas — NEW, `§5.26A` `V49` §1)
| Theorem / Definition | Summary |
|---|---|
| `orderedNonadjCount`, `nonadjPairCount`, `backwardArcCount`, `two_mul_nonadjPairCount`, `qfree4_exists_liang_xu_order`, `qfree4_subset_exists_liang_xu_order` | **`V49` §1.1 (Self-contained `m = 4` Liang–Xu feedback-arc ordering):** every finite `QFree(4)` oriented digraph (and every induced subset) admits a linear ordering whose backward arc count is at most half its unordered nonadjacent pair count |
| `outNbrNonadjSum`, `eulerian_outNbrNonadjSum_rev`, `eulerian_qfree4_marked_neighborhood_count`, `eulerian_qfree4_orientation_selection_bounds`, `eulerian_qfree4_averaged_selection_bound` | **`V49` §§1.1–1.2 (`Eqs. 1–5`):** marked-neighborhood count `D + n d + 2 M ≤ n(n² - 1)/12` on Eulerian `QFree(4)` digraphs via Moon's identity and `m = 4` Liang–Xu orderings, plus orientation-specific and averaged selected-arc double-counting inequalities |
| `eulerianNineEighthsRho`, `eulerianNineEighthsRho_gt_seven_twentyfifths`, `eulerianNineEighthsRho_lt`, `four_mul_eulerianNineEighthsRho_eq`, `four_mul_eulerianNineEighthsRho_lt_nine_eighths`, `doublyRegular_qfree4_lt_five_eighteenths`, `unweighted_eulerian_qfree4_arcs_lt_rho`, `weightedEulerian_qfree4_quad_le_rho`, `weightedEulerian_qfree4_nine_eighths_bound`, `weightedEulerian_qfree4_nine_eighths_strict_and_diag` | **`V49` §§1.3–1.4:** low-degree correction (`h = 11n/50, b = 15/4`), unconditional doubly `d`-regular `QFree(4)` bound `d < 5n/18`, unweighted Eulerian `|A| < ρ n²`, and **unconditional all-`n` binary weighted-Eulerian `CH(4)` bound** `4 wᵀ A w ≤ (2(120 + √3935)/325)(1 - ‖w‖₂²) < (9/8)(1 - ‖w‖₂²)` (and `4 wᵀ A w + ‖w‖₂² < 9/8`) via `circulantBlowup` |

### 34. `HalfCircleBreachAndWinding.lean` (11 defs, 21 public theorems/lemmas — NEW, `§5.26B` `V48` §§1–4, 6 + `V49` §§2–3)
| Theorem / Definition | Summary |
|---|---|
| `outside_schur_simultaneous_duality`, `outside_schur_single_tie_bound`, `level_maximizer_homomorphism_rigidity` | **`V48` §4 (Thm 4.3(2)–(3)):** simultaneous outside-column Schur duality with old-row slack, single-tie bound, and level-maximizer homomorphism rigidity |
| `common_parent_energy_transfer` | **`V48` §6.2 (Prop 14.1):** common-parent energy transfer identity & forced one-step score loss on maximal-biclique parents |
| `walkTransRaw`, `walkShiftRaw`, `IntervalStateData`, `IntervalStateData.walkTrans`, `IntervalStateData.walkShift`, `IsWalkShift`, `IsWalkHom`, `baseHost_exact_optimum_and_unique_minimizer`, `intervalStateData_not_hasDirectedCycleLe`, `intervalStateData_no_strict_test_and_min_order`, `passesStrictTest_iff_rev`, `hom_hostTower_iff_isWalkHom` | **`V48` §3 & `V49` §2.1:** exact `β(G_0) = 2/(2q+1)` & unique minimizer `C_{2q+1}^{1,2}`, arbitrary-length integer interval state data (`QFree(q)` + no strict `2/(2q+1)`-test + unique min order), reversal invariance of strict tests, and `Hom(F, G_k) ↔ IsWalkHom F G_0 k` |
| `circleStep`, `slideWindow`, `windowStepSum`, `altRectDiff`, `circleStep_bounds`, `circleStep_mod`, `windowStepSum_bounds`, `windowStepSum_mod`, `altRectDiff_dvd_circumference`, `altRectDiff_abs_le_two_mul_tail`, `altRectDiff_eq_zero_of_le_2q_sub_one`, `long_prefix_zero_rect_implies_no_strict_test`, `hostTower_exact_optimum_le_2q_sub_one`, `hostTower_sharpened_word_bound_le_2q_sub_one`, `winding_hitting_set_quantitative_bounds`, `marked_edge_winding_quantitative_bounds` | **`V48` §§1–3, 6.1 & `V49` §§2.2–2.3, 3.2:** alternating-rectangle winding difference `Δ` divisible by `2q+1` with `|Δ| ≤ 2(k - r)`, arbitrary-depth `(q-1)`-prefix vanishing ⇒ `β(F) ≤ 2/(2q+1)` in both orientations, **exact depth `k ≤ 2q - 1` half-circle breach** `β(G_k) = 2/(2q+1)` & sharpened word bound, and simultaneous edge (`δ²/(2(1-b))`) & vertex (`δ/(1-b)`) hitting-set bounds for `z = x, p` |

### 35. `CompressedHostDepthAndCriterion.lean` (10 defs, 7 public theorems/lemmas — NEW, `§5.26C` `V49` §§4–5)
| Theorem / Definition | Summary |
|---|---|
| `coleVishkinStep`, `coleVishkinRounds`, `coleVishkinIter`, `compressedHostRadius`, `compressedHostDepth`, `IsQDistinctWord`, `IsSpacedSelection`, `IsLocalOp`, `IsTransEquiv`, `coleVishkinStep_lt`, `coleVishkinIter_rounds_le_six`, `qfree_hom_hostTower_compressed` | **`V49` §§4.1–4.2 (`Eq. 17`):** Cole–Vishkin 6-coloring reduction (`t(N) = O(1 + log* N)`), local greedy MIS + lower-midpoint thinning, and **compressed universal host embedding** `F → G_{K(q, N)}` at depth `K(q, N) = 2 min{(N+3)q, 3(q+1)(t(N)+10)+2q+1} = O(q(1 + log* N))` |
| `properColorTower`, `lineDigraph_properColor_pullback`, `walkShift_properColor_pullback`, `fixed_depth_non_embeddability` | **`V49` §4.3:** exponential color-tower pullback across iterated line digraphs & **fixed-depth non-embeddability obstruction** on explicit strongly connected `QFree(q)` `r`-subdivided step-`1..(a-1)` circles (`r = ⌈q/2⌉`), forcing `a ≤ B_{⌈k/r⌉}(5)` |
| `restricted_wordBound_compressed_equiv_literalAllQCH` | **`V49` §5 (`Eq. 18`):** exact equivalence between `LiteralAllQCH q` (`q ≥ 3`) and the restricted positive word-counting bound at compressed depth `K(q, N)` on strongly connected induced antichains with `(-1)^{h+1} det A > 0`, row/column incomparability, `Ax = Aᵀy = 1 > 0`, and nonzero `(q-1)`-prefix alternating rectangles + Eq. (14) hitting-set bounds at `δ = 1/(2q+1)` |

### 36. `FourFreeFASAndTwentyEightTwentyFifths.lean` (8 defs, 18 public theorems/lemmas — NEW, `§5.27A` `V54` Slot 5)
| Theorem / Definition | Summary |
|---|---|
| `qfree4CollisionU`, `qfree4CollisionW`, `inducedTwoPathCount`, `qfree4_twoLayer_threeCharge_collision_cancel`, `qfree4_exists_fas_le_third_gaps`, `qfree4_subset_exists_fas_le_third_gaps` | **`V54` §3.1 (Sharp `1/3` `QFree(4)` feedback-arc ordering):** exact 3-charge sum-of-squares collision cancellation on `(U_b, W_b)` plus induced 2-path bonus proving `fas(H) ≤ (1/3) gaps(H)` on **all** finite `QFree(4)` digraphs (and induced subsets), unconditionally improving Liang–Xu (2012)'s `1/2` |
| `dtmU00Count`, `dtmC000Count`, `dtmT000Count`, `tournamentScoreVar`, `eulerian_dtm_exact_complement_conservation`, `eulerian_dtm_unmarked_transitive_identity`, `support_qfree4_circulation_blowup_identity`, `low_rank_skew_spectral_trace_split` | **`V54` §§2, 5:** exact complement `W_B` conservation `D + nd + 2M + 2U_00 + 2C_000 + W_T = n(n²-1)/12`, `2 T_000` unmarked-transitive identity, support-`QFree(4)` circulation blowup identity `4|A(D_Q)| - N(N-1) = Q²(4 ∑ W_e - K(K-1))`, and low-rank skew-spectral trace split `-tr(S_T^{>θn} A²) ≥ D - θ n² d` |
| `eulerianTwentyEightTwentyFifthsRho`, `eulerian_qfree4_orientation_selection_bounds_third`, `eulerian_qfree4_averaged_selection_bound_third`, `doublyRegular_qfree4_lt_nine_add_sqrt3_div_39`, `eulerianTwentyEightTwentyFifthsRho_gt_z0`, `eulerianTwentyEightTwentyFifthsRho_lt_seven_twentyfifths`, `four_mul_eulerianTwentyEightTwentyFifthsRho_eq`, `four_mul_eulerianTwentyEightTwentyFifthsRho_lt_twentyEight_twentyFifths`, `unweighted_eulerian_qfree4_arcs_lt_rho_third`, `weightedEulerian_qfree4_quad_le_rho_third`, `weightedEulerian_qfree4_twentyEight_twentyFifths_bound`, `weightedEulerian_qfree4_twentyEight_twentyFifths_strict_and_diag` | **`V54` §§4.1–4.2 (Upgraded Goal-15 World Records):** doubly `d`-regular `QFree(4)` `d < ((9 + √3)/39) n` (`< 0.275181 n`, beating `5n/18`), exact rational certificate (`h_0 = 11/50, c_0 = 48/13, z_0 = 2797/10000`), and **unconditional all-`n` binary weighted-Eulerian `CH(4)` bound** `4 wᵀ A w ≤ (2(3888 + √2864451)/9975)(1 - ‖w‖₂²) < (28/25)(1 - ‖w‖₂²)` (and `4 wᵀ A w + ‖w‖₂² < 28/25`) |

### 37. `SinkhornMetricScalingAndRHP.lean` (14 defs, 29 public theorems/lemmas — NEW, `§5.27B` `V57` Slot 8)
| Theorem / Definition | Summary |
|---|---|
| `IsStronglyConnected`, `dirDist`, `shannonEntropy`, `klDiv`, `IsProbVec`, `IsRowStochastic`, `IsStationaryFor`, `rwMat`, `geomOutDeg`, `sinkhornPrimalObj`, `sinkhornFreeEnergy`, `sinkhornBenchmark`, `IsSinkhornScaling`, `dirDist_hasWalk`, `dirDist_le_of_hasWalk`, `dirDist_self`, `dirDist_eq_zero_iff`, `dirDist_pos_of_ne`, `dirDist_eq_one_of_adj`, `dirDist_triangle`, `dirDist_add_symm_ge_of_qfree`, `dirDist_le_iff_cumBall_of_ne`, `rwMat_isRowStochastic`, `klDiv_nonneg`, `shannonEntropy_nonneg_and_le_log`, `sinkhornFreeEnergy_ge_of_feasible` | **`V57` Track B (Weighted Entropic Sinkhorn–Schrödinger Metric Scaling):** directed shortest-path distance `dirDist`, dual variational Sinkhorn free energy `Φ_Sink(D, x; β)`, tight-circulant benchmark `B_{q,d}(β) = log(1 + d ∑_{m=1}^q e^{-mβ})`, and basic metric/KL/entropy foundations |
| `sinkhorn_multiplicative_girth_repulsion`, `sinkhorn_primal_dual_kl_identity`, `sinkhorn_variational_eq_neg_log_diag`, `sinkhornFreeEnergy_zero_eq_shannonEntropy`, `sinkhorn_thermodynamic_rate_integral` | **`V57` Track B (`B1`–`B3`):** multiplicative girth repulsion `S_{ij} S_{ji} ≤ S_{ii} S_{jj} e^{-(q+1)β}`, exact primal–dual entropic KL variational identity with zero gauge residue (`Φ_Sink = -∑ x_i log(S_{ii}/x_i)`), `Φ_Sink(D, x; 0) = H(x)`, and exact thermodynamic rate integral (`-Φ'_Sink = ∑ S_{ij} d_D`) |
| `sinkhorn_pi_one_step_floor`, `qfree2_stationary_renyi2_entropy_ge_log_two_d_add_one`, `sinkhorn_abelian_cayley_all_beta`, `diameter2_sinkhorn_pi_all_beta`, `shortcutFree_sinkhorn_pi_all_beta`, `piSinkhorn_majorization_implies_literalAllQCH` | **`V57` Track B (`B4`–`B6`):** universal 1-step floor `log(1 + d_geom(π) e^{-β})`, 3-line unconditional `q = 2` Rényi-2 entropy `H(π) ≥ H_2(π) ≥ log(2d+1)`, all-`β` closures for **all finite Abelian Cayley `QFree(q)` digraphs** (via `kneser_add`), **all strongly connected diameter-2 oriented digraphs** (incl. all irregular tournaments), and **all `q`-shortcut-free `QFree(q)` digraphs**, plus the exact `LiteralAllQCH q` bridge (wired as **Capstone Goal 18**) |
| `frobNormSqC`, `rhp_mobius_cubic_constant_three_bound`, `split_schur_real_imag_budgets`, `schur_rhp_l09_q3_q4_closure`, `four_sector_binary_separation_R4e`, `resolvent_skew_congruence_allR` | **`V57` Track A (`A1`–`A4`):** 3-line calculus-free constant-3 RHP Möbius cubic lemma (`Rx ≤ 1/36` & global `C = 24, p = 5`), split Schur real/imaginary budgets, upgraded `1.67×`–`4.44×` RHP closure of `L09` (`q = 3, 4`), four-sector binary separation `R4e`, and universal all-`R` skew congruence `R4f` |

### 38. `NerveCollapseSpinAndJetCocycle.lean` (22 defs, 21 public theorems/lemmas — NEW, `§5.27C` `V50`–`V53` Slots 1–4)
| Theorem / Definition | Summary |
|---|---|
| `nerveIncidence`, `bicliquePairAdj`, `nerveDigraph`, `conceptMinAntichain`, `conceptMaxAntichain`, `hostFwdMask`, `hostBwdMask`, `rotaMobius_biclique_nerve_factorization`, `biclique_nerve_parent_hom`, `biclique_nerve_euler_mass_and_even_floor`, `alternating_inv_card_sum`, `barycentric_nerve_nonneg`, `conceptLattice_minimal_antichain_collapse`, `depth_2q_no_full_to_full_arc` | **`V50` (Slot 1):** Rota–Möbius biclique-nerve zero-loss factorization `A = B̃_U J_ω B̃_Tᵀ`, parent homomorphism `β(ℱ) ≤ β(G)`, Euler mass `χ_{p,x} = s` & even-simplex floor `≥ 1/b_- - s`, exact raw barycentric nonnegativity `c̃_u ≥ 0` (`‖c̃_-‖_1 = 0`), Dedekind–MacNeille concept-lattice minimal-antichain collapse, and all-`q` `G_{2q}` No Full-to-Full Arc (`F^+ → F^-` empty) |
| `periodicWindow`, `closedWalkStepSum`, `closedWalkWind`, `circleWrap`, `walkKOfFin`, `spinTwistedOp`, `walkPrefix`, `periodicWindow_shift`, `periodicWindow_mod`, `circleWrap_eq_sub`, `closedWalkStepSum_eq_mul_wrap`, `qfree_closed_walk_winding_one_le_2q`, `spinTwisted_doubleGirth_trace_annihilation`, `spinTwisted_rulingSet_trace_annihilation_2q_add_one`, `spinTwisted_one_not_eigenvalue_of_odd_winding`, `bockstein_descends_iff_prefix_rect_zero` | **`V51` (Slot 2):** universal winding-1 lock (`q + 1 ≤ m ≤ 2q`), exact double-girth trace annihilation `tr(P^m) + tr(P̂_♭^m) = 0` (`1 ≤ m ≤ 2q`), **`(2q + 1)`-ruling-set upgrade** (`1 ≤ m ≤ 2q + 1`), repaired Wielandt Perron exclusion `1 ∉ Spec(P̂_♭)` from any odd-winding cycle, and constructive 6-line integral/`ℤ_2` Bockstein persistent cohomology descent equivalence |
| `PartialOutMap`, `outMapDom`, `iterateOutMap`, `IsOutForest`, `OutForestSet`, `restrictOutMap`, `IsCycleUnionOutMap`, `matrix_det_one_sub_eq_outForest_sum`, `tutteMacMahon_outForest_mvPolynomial_identity`, `ptSlice_bernstein_girth_q_lock` | **`V52` (Slot 3):** elementary 15-line cycle-reversal involution proof of the denominator-free `MvPolynomial` Tutte–MacMahon boson–fermion out-forest identity `det(I - W diag(z))`, plus the univariate `P_t`-slice Bernstein identity with exact girth-`q` binomial lock `τ_k = C(h, k)` (`0 ≤ k ≤ q`) |
| `periodicWindowCount`, `rJet_integral_cocycle_depth_obstruction`, `exact_causal_barrier_zero_rect` | **`V53` (Slot 4):** **`r`-Jet Integral Cocycle Depth-Obstruction Theorem** (`k ≤ r + q` forces `wind_c` to factor through an integral 1-cocycle on `L^r(F)`, so any `(r + 1)`-marginal-matching surplus refutes `L^k(F) → G_0` with zero enumeration of `G_k`), and 8-line proof of the Exact Causal Barrier `5.1+` |

### 39. `FourRegPBAndSharpWindowDAG.lean` (6 defs, 19 public theorems/lemmas — NEW, `§5.27D` `V55`–`V56` Slots 6–7)
| Theorem / Definition | Summary |
|---|---|
| `backWalkVertexSets`, `IsFracTransversal`, `IsFracMatching`, `HallPredAt`, `backwardWalkHypergraph_fractionalTransversal_le_ball`, `k2_hypergraph_transversal_iff_hallPred`, `multiRoot_reverseFragment_expectation_identity`, `dRegular_qfree_exterior_bound`, `fourRegular_qfree2_hallPred`, `fourRegular_qfree3_unweighted_pb3_and_ch4`, `deltaOutGe3_qfree4_fourBall_ge_twelve`, `threeRegular_qfree4_weighted_pb4_ch5_gBar8`, `fourRegular_qfree4_unweighted_pb4_and_ch5` | **`V55` (Slot 6 — Breaking Past `d = 3` in `PB(k)`):** backward `k`-walk hypergraph `k τ^* ≤ |B_k^-|` (Bellman–Ford LP), exact `k = 2` `HallPred` equivalence, multi-root reverse-fragment expectation identity + Eulerian cut-balance cancellation, general `d`-regular `QFree(k)` exterior bound `(3d-2)(k+1) ≤ d|T| + 2da`, all-`n` `4`-regular `QFree(2)` `HallPred`, all-`n` `4`-regular `QFree(3)` unweighted `PB(3)` & `CH(4)`, pointwise `δ^+ ≥ 3` `QFree(4)` `|B_4^+(u)| ≥ 12` (giving weighted `3`-regular `PB(4)`, `CH(5)`, `Gbar_8`), and all-`n` `4`-regular `QFree(4)` unweighted `PB(4)` & `CH(5)` |
| `excavatedEnvelope`, `bandDAG`, `excavated_target_envelope_eq`, `excavated_beats_bandDAG_allQ`, `betaTilted_excavated_transport_implies_sharpWindow_PE`, `height3_weighted_dag_PE_allQ`, `height4_weighted_dag_sharpWindow_PE_allQ`, `weighted_ttFree_minDeg_bound`, `weighted_ttFree_qfree4_meqc2_and_ch4`, `unweighted_bandDAG_sharpWindow_PE_allQ`, `directedCycle_uniformFlow_nonpos_energy`, `seriesChain_cyclic_PE_lift` | **`V56` (Slot 7 — Excavated Sharp-Window Transport & Arbitrary-Height DAG/TT-Free Closures):** excavated target envelope & exact `Band_d(2d)` gap `2(q-4)²/(q(3q-8)) > 0`, finite-knot `β`-tilted excavated signed-transport sufficiency (`Thm 3A*`), 4-line height-3 (`∀ q ≥ 3`) & 6-line height-4 (`∀ q ≥ 4, |\phi| ∈ [\phi_{\min}(q), 2]`) weighted DAG closures, 5-line universal weighted TT-free min-degree bound & `QFree(4)` `M-EQC2`/`CH(4)`, closed-form arbitrary-height unweighted `Band_d(N)` closure (`∀ q ≥ 4, d ≥ 1, N ≥ 1`), single-cycle AM–GM bound, and arbitrary-height series-chain cyclic `PE` lift |

### 40. `Capstone.lean` (§6 Live Open Goals — 18 exact `done` lines)
1. `LiteralCH3_via_SharpCubicWall` (original §6 Goal 1)
2. `LiteralCH3_via_MinimalWeightedCE` (original §6 Goal 2)
3. `LiteralAllQCH_via_FredholmBinomial` (original §6 Goal 3)
4. `LiteralAllQCH_via_StrictSubsetGrowthK` (original §6 Goal 4)
5. `WeightedEulerianCH4_via_UnweightedEQC2` *(reduces Weighted-Eulerian & Regular `CH(4)` to unweighted Eulerian `2|A| ≤ |H_2|` on `QFree(4)`)*
6. `LiteralCH3_via_Mavg3` *(reduces unrestricted `LiteralCH3` to `∀ D : QFree(3), ∀ x ∈ Δ_n, ∃ i, (M_avg^(3) x)_i ≤ 0`)*
7. `WeightedEulerianCH4_and_CH3_QFree4_via_Ehalf` *(§5.16 — reduces both Weighted-Eulerian `CH(4)` and unrestricted `CH(3)` on `QFree(4)` to `v(E_{1/2}) ≤ 0`)*
8. `WeightedEulerianCH4_via_SylvesterJacobian` *(NEW §5.17 — reduces Weighted-Eulerian & Regular `CH(4)` to an injective Sylvester Jacobian `(P, Q) ↦ P Y + X Q` on Eulerian `QFree(4)`)*
9. `LiteralAllQCH_via_GBar` *(NEW §5.17 — reduces unrestricted `LiteralAllQCH q` (`q ≥ 3`) to `(q - 1)^2` clipping on strictly primal vectors of `Gbar_q`, with minimax dual & clipping bridge wired inside)*
10. `LiteralAllQCH_via_UnweightedPBK` *(NEW §5.17 — reduces unrestricted `LiteralAllQCH k ∧ LiteralAllQCH (k + 1)` (`k ≥ 2`) to pure unweighted `∃ v, k * (E.outNbrs v).card ≤ (E.kInBall k v).card` on `QFree(k)`)*
11. `LiteralCH3_via_SingleVertexBalance` *(NEW §5.17 — reduces unrestricted `LiteralCH3` to ruling out an unweighted `QFree(3)` digraph with `M(3/2) 1 = 2 e_r`)*
12. `LiteralCH3_and_CH4_via_SignedBisectionCut` *(NEW §5.17 — reduces unrestricted `LiteralCH3 ∧ LiteralAllQCH 4` to the signed-energy bisection cut on `QFree(3)` and `QFree(4)`)*
13. `LiteralCH3_and_CH4_via_ParabolicEnvelope` *(NEW §5.18 — reduces unrestricted `LiteralCH3 ∧ LiteralAllQCH 4` directly to `ParabolicEnvelopeHolds D w` on `QFree(3)` and `QFree(4)`, zero cyclic lift and zero `det M(1) ≠ 0`!)*
14. `WeightedEulerianCH4_via_CombinatorialBHall` *(NEW §5.19 — reduces Weighted-Eulerian & Regular `CH(4)` to pure combinatorial `BHallHolds E`, `∀ W ⊆ H_2(E), |F_P(W)| + |F_Q(W)| ≤ |W|`, zero matrices or determinants!)*
15. `WeightedEulerianCH4_via_TournamentTriangleMarking` *(NEW §5.22 — reduces Weighted-Eulerian & Regular `CH(4)` to pure balance-free, girth-free tournament directed-triangle marking `∀ T A, IsTriangleFreeMarking T A → 4 ∑ min(d_A^+, d_A^-) ≤ n(n - 1)`!)*
16. `LiteralAllQCH_via_PositiveWordBound` *(NEW §5.25 — reduces unrestricted `LiteralAllQCH q` (`q ≥ 3`) to the explicit finite positive word-counting inequality `wordCountZm A t m * (1 + t)^{q(m+1)} ≤ 1` on strongly connected induced antichains `A` of size `h ≤ N` in `G_{2(N+3)q}` obeying `(-1)^{h+1} det A > 0`, at `t = 1/(2N+1)`, `m = 64(2N+1)^3 ⌈log₂(2N+1)⌉`!)*
17. `LiteralAllQCH_via_CompressedRestrictedWordBound` *(NEW §5.26 — reduces unrestricted `LiteralAllQCH q` (`q ≥ 3`) to the restricted positive word-counting bound at compressed depth `K(q, N) = O(q(1 + log* N))` with positive `A x = Aᵀ y = 1`, row/column incomparability, and nonzero `(q - 1)`-prefix alternating-rectangle + hitting-set conditions at `δ = 1/(2q+1)`!)*
18. `LiteralAllQCH_via_PiSinkhornMajorization` *(NEW §5.27 — reduces unrestricted `LiteralAllQCH q` (`q ≥ 3`) to `π`-weighted entropic Sinkhorn–Schrödinger free-energy majorization `log(1 + d ∑_{m=1}^q e^{-mβ}) ≤ Φ_Sink(D, π; β)` for all strongly connected `QFree(q)` digraphs of minimum out-degree `≥ d` and all `β ≥ 0`, smoothly interpolating between Caccetta–Häggkvist at `β = 0` and Stationary Seymour Second Neighborhood at `β → ∞`!)*

## Local External-`.olean` Verification Recipe (Zero `.olean` in OneDrive)

On Windows Git Bash (strictly **one** `lean` process at a time, `;`-separated Windows `LEAN_PATH`):

```bash
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p /c/Users/briel/ch-datg-oleans/LeanCH/DATG
for MOD in Core HodgeAndFredholm OAIAndMinimalCE GapComplex AllQTower AllQOAIAndL02 CayleyPBAndL03 HalfRadius AutoReversalL02 MEQC2AndLinialShoshani SkewPencilAndDeletion MultiRootBounds ClosureReductions AllQComplementaryGames AllQPowerBall SylvesterKonigHall ParabolicAndPKER BHallAndDetuning InRegularPKERAndIsotonePE SixRegularCH4AndBHall IrregularPKERAndStrongPE VertexTransitiveBHallAndCommutant ThreeRegAllKPBAndIntervalPE GeneralReductionsAndTransfer TournamentFlagAndHodge AllQComplementaryPencil GirthPartitionCohomology WalkCovarianceAndWitnessBridge AnalyticResolventDATG SimplicialHodgeAndCirculants RecursiveHostAndTransfer MinimalDetSignAndWordBound WeightedEulerianNineEighths HalfCircleBreachAndWinding CompressedHostDepthAndCriterion FourFreeFASAndTwentyEightTwentyFifths SinkhornMetricScalingAndRHP NerveCollapseSpinAndJetCocycle FourRegPBAndSharpWindowDAG; do
  lake env bash -c "export LEAN_PATH=\"C:/Users/briel/ch-datg-oleans;\${LEAN_PATH}\"; lean -R . -o \"C:/Users/briel/ch-datg-oleans/LeanCH/DATG/${MOD}.olean\" \"LeanCH/DATG/${MOD}.lean\""
done
# Verify §6 open goals (fails strictly at the 18 `done` lines):
lake env bash -c 'export LEAN_PATH="C:/Users/briel/ch-datg-oleans;${LEAN_PATH}"; lean -R . "LeanCH/DATG/Capstone.lean"'
```
