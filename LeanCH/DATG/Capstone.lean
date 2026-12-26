/-
  LeanCH/DATG/Capstone.lean
  Curated Living DATG Caccetta–Häggkvist Capstone.

  Re-exports the entire modularized `DATG.Capstone` theorem library (69 zero-warning
  library modules) and organizes the top-level interface into two clean layers:
    • `§6A. Master Unconditional DATG & Caccetta–Häggkvist Achievements` (100% PROVED,
      0 `done`, 0 `sorry`, axioms strictly within `[propext, Classical.choice, Quot.sound]`).
    • `§6B. Curated Non-Redundant Live CH Closure Gates` (EXACTLY 18 orthogonal, 100%
      unrefuted `done` gates grouped into 3 Frontiers).

  ==============================================================================
  FULL 69-MODULE LIBRARY CATALOG (`namespace DATG.Capstone`, 100% PROVED)
  ==============================================================================
  1.  `LeanCH.DATG.Core`                        — §§1–4 canonical defs, closure bridges, Turn 56 engine, `DATG_CH3_MasterFrontier`
  2.  `LeanCH.DATG.HodgeAndFredholm`            — §§5.1–5.5 minimal CE bridges, sharp cubic walls, universal resolvent accretivity
  3.  `LeanCH.DATG.OAIAndMinimalCE`             — §§5.6–5.8 direct OAI Seymour bridge, coffee drop, saturated-prime-minimal CE
  4.  `LeanCH.DATG.GapComplex`                  — §§5.9–5.11 half-codomain kernel, bilateral equalizer, 4-vector gap complex
  5.  `LeanCH.DATG.AllQTower`                   — §5.12 all-`q` homological tower, distance strata, coupling cone, median span
  6.  `LeanCH.DATG.AllQOAIAndL02`               — §5.13 all-`k` `OAI(k)` `SubsetDeficit`/`StrictSubsetGrowth`, `L02(q)` theorems
  7.  `LeanCH.DATG.CayleyPBAndL03`              — §5.14 Abelian Cayley, `QFree(m)` `OAI(k)`, `PB(2)`, `L03(q)`
  8.  `LeanCH.DATG.HalfRadius`                  — §5.15 half-radius `v10-B1`/`v10-B2` & `q=3` `M_avg^(3)` bridge
  9.  `LeanCH.DATG.AutoReversalL02`             — §5.16 auto-reversal all-`q` gap-packing `L02(q)` & `CH(q)` closure
  10. `LeanCH.DATG.MEQC2AndLinialShoshani`      — §5.16 `EQC(2) ⇔ M-EQC2`, Linial–Shoshani poset cut, `5`-regular `CH(4)`, `E_{1/2}`
  11. `LeanCH.DATG.SkewPencilAndDeletion`       — §5.16 2D pencil `M(c,s)`, `C_DD` Fisher strip, arbitrary arc deletion (`c ≥ 1`)
  12. `LeanCH.DATG.MultiRootBounds`             — §5.16 `MR-1`–`MR-6` multi-root bounds, Jacobsthal floors, `d ≤ 9` `CH(4)`
  13. `LeanCH.DATG.ClosureReductions`           — §5.17 pure-`CH` closure bridges (`E_1`, signed bisection cut, single-vertex `M(c)1=2e_r`, Sylvester Jacobian, `C_DD`/tournament `M-EQC2`)
  14. `LeanCH.DATG.AllQComplementaryGames`      — §5.17 all-`q` `Gbar_q`, `M_comp^(q,r)`, `(q-1)^2` clipping, Kneser Abelian Cayley, dyadic-sum VT, `Δ⁺≤2`, `lexSub`
  15. `LeanCH.DATG.AllQPowerBall`               — §5.17 all-`k` `PB(k)` blowup equivalence, DD row elimination, 2-regular pointwise ball growth & weighted `CH(k)`/`CH(k+1)`, `k`-unambiguous, `N+`
  16. `LeanCH.DATG.SylvesterKonigHall`          — §5.18 unique-monomial Leibniz, König–Hall support-cut identity, all-rank Gap A closure, reachability-refined overlap exclusion, complete-flag non-spanning
  17. `LeanCH.DATG.ParabolicAndPKER`            — §5.18 `PKER(c)` unification & closures, cut-minimization `G3-6A`, Parabolic Envelope `PE` & height-3 DAGs, all-`k` `δ⁺ ≥ 2` ball growth `G3-1`
  18. `LeanCH.DATG.BHallAndDetuning`            — §5.19 pure combinatorial `B-HALL`/`BM-HALL`, unconditional TT-free `M-EQC2`, Eulerian rectangle `B-HALL`, `Lemma D2`, single-scalar detuning all-rank TT-free closure
  19. `LeanCH.DATG.InRegularPKERAndIsotonePE`   — §5.19 `d`-in-regular `QFree(d)` `PKER(c)`, all-`d` `2d` 2-ball & `d=3, k=3` `9` 3-ball closures, weak-order/star/`θ=2`/weighted `P_4` `PE`
  20. `LeanCH.DATG.SixRegularCH4AndBHall`       — §5.20 `d`-regular `QFree(d-2)` `EQC(2)` & unconditional `6`-regular `CH(4)` (`n ≥ 25`), `HallPred`/`HallSucc ⇒ B-HALL`, Kneser Abelian Cayley `B-HALL`/`EQC(2)`, poset/tournament/reg `B-HALL`
  21. `LeanCH.DATG.IrregularPKERAndStrongPE`    — §5.20 irregular & beyond-girth `PKER(Q, c)` and Strong-Quadratic Sion Push-Down `S2-C1b++` on `Gen(⊕, ⊔, N[·])`
  22. `LeanCH.DATG.VertexTransitiveBHallAndCommutant` — §5.21 universal VT oriented `HallSucc`/`HallPred`/`B-HALL`/`EQC(2)`, all-group Cayley Hall, uniform half-nonarc TT-free `BM-HALL`, all-rank/all-char nilpotent-chain & Eulerian commutant closure
  23. `LeanCH.DATG.ThreeRegAllKPBAndIntervalPE` — §5.21 all-`k` 3-regular `QFree(k)` unweighted `PB(k)`, `StrongQuadSionPE` & full `PE` on all finite interval orders (incl. Ferrers `F_m`) and weighted crowns `Crown_m`
  24. `LeanCH.DATG.GeneralReductionsAndTransfer` — §5.22 circulant-blowup diagonal recovery, tournament directed-triangle-marking equivalence, universal sharp minimum-fragment ball transfer, rectangle moment-preservation kernel obstruction
  25. `LeanCH.DATG.TournamentFlagAndHodge`      — §5.23A directed flag-complex simplicial Hodge split, Moon identity, Eulerian DTM conservation, unconditional `2/√3` weighted-Eulerian `CH(4)` & `n ≤ 7` closure, Huber-tilt `TT_n`, fractional balance lift
  26. `LeanCH.DATG.AllQComplementaryPencil`     — §5.23B all-`q` complementary pencil `M^{(q,r)}(λ)` & left endpoint `G̲_q^{(r)}`, 4-way parabolic–clipping–cut-min–tilted-cut equivalence, growing-height DAG `PE(q)`, simultaneous signed transport
  27. `LeanCH.DATG.GirthPartitionCohomology`    — §5.23C all-`q` girth-partition complex `FourCycleDiagIncl`, exact `QFree(4)` cohomological excess (`C_{21}^•`, `M_4^•`), `FAS`-deficit Hall bound, gap-connectivity, complementary hosts, walk variance
  28. `LeanCH.DATG.WalkCovarianceAndWitnessBridge` — §5.24A walk covariance pair-sum, routing load `L⁻¹`, `1/16` alternating-cycle bound, finite-time orientation recovery, covariance-to-witness bridge, parabolic & Huber-Tilt mask-loss bounds
  29. `LeanCH.DATG.AnalyticResolventDATG`       — §5.24B universal Fredholm Taylor coefficients `b_j^[q](a)` & tail negativity, LHP/RHP Möbius cubic positivity, Riccati all-`k` HS Lyapunov, bilateral accretive congruence, binary separation `R4a`–`R4d`
  30. `LeanCH.DATG.SimplicialHodgeAndCirculants` — §5.24C weighted simplicial Hodge 1-Laplacian, binary 2-coboundary quantization, Hodge–KBS law, spectral `QFree(3)` obstruction, harmonic-fraction sandwich, exact 2-mode Hodge split & SOS maximality of tight circulants
  31. `LeanCH.DATG.RecursiveHostAndTransfer`    — §5.25A strictification, maximal-biclique right adjoint `R` & universal recursive host tower `G_k`, `F → G_{2(N+3)q}`, unconditional descent `k ≤ q`, forced nonreal `O(1/q)` mode, deletion/Schur obstruction
  32. `LeanCH.DATG.MinimalDetSignAndWordBound`  — §5.25B minimal-support determinant sign `(-1)^{h+1} det K > 0`, odd cycle-cover surplus, positive word-counting criterion `Z_m(A, t)` equivalence (`> 2` quantitative factor), cone-probability identity
  33. `LeanCH.DATG.WeightedEulerianNineEighths` — §5.26A `m = 4` Liang–Xu feedback-arc ordering, marked-neighborhood count, doubly `d`-regular `d < 5n/18`, unconditional binary weighted-Eulerian `CH(4)` `< 9/8`
  34. `LeanCH.DATG.HalfCircleBreachAndWinding`  — §5.26B simultaneous outside-column Schur duality, common-parent energy transfer, exact depth `k ≤ 2q - 1` half-circle breach `β(G_k) = 2/(2q+1)` & `C_{2q+1}^{1,2}`, `(q-1)`-prefix winding obstruction & hitting-set bounds
  35. `LeanCH.DATG.CompressedHostDepthAndCriterion` — §5.26C Cole–Vishkin compressed `O(q(1 + log* N))` universal host embedding `F → G_{K(q,N)}`, fixed-depth non-embeddability `a ≤ B_{⌈k/r⌉}(5)`, restricted compressed-depth word-bound equivalence
  36. `LeanCH.DATG.FourFreeFASAndTwentyEightTwentyFifths` — §5.27A sharp `1/3` `QFree(4)` feedback-arc ordering, exact complement conservation, support-`QFree(4)` circulation blowup, doubly `d`-regular `d < ((9+√3)/39)n`, weighted-Eulerian `CH(4)` `< 28/25`
  37. `LeanCH.DATG.SinkhornMetricScalingAndRHP` — §5.27B `π`-weighted entropic Sinkhorn–Schrödinger metric scaling (girth repulsion, primal–dual KL identity, thermodynamic rate integral, `q=2` Rényi-2, Abelian Cayley/diam-2/`q`-shortcut-free) and constant-3 RHP Möbius / `L09` / `R4e`–`R4f`
  38. `LeanCH.DATG.NerveCollapseSpinAndJetCocycle` — §5.27C Grothendieck–Čech biclique nerve & Rota–Möbius factorization, concept-lattice collapse, `G_{2q}` no full-to-full arc, spin-twisted `(2q+1)` trace annihilation & Bockstein, Tutte–MacMahon out-forest identity, `$r$-Jet Integral Cocycle` obstruction
  39. `LeanCH.DATG.FourRegPBAndSharpWindowDAG`  — §5.27D backward `k`-walk hypergraph Bellman–Ford LP, all-`n` `4`-regular `QFree(2..4)` `HallPred`/`PB(3..4)`/`CH(4..5)` & weighted `3`-regular `PB(4)`, `β`-tilted excavated sharp-window transport, height-3/4 DAG & TT-free & `Band_d(N)` & cyclic `PE` lifts
  40. `LeanCH.DATG.SinkhornPFAndAllGroupCayley` — §5.28A canonical Gibbs–Perron free energy `Φ_max(D; β)` & variational/KL foundations, Universal Fixed-Marginal No-Go & Osborne uniqueness, ALL finite Cayley groups (Abelian & non-Abelian) all-`q` all-`β` closure, Out-Clone Deficit Lemma & all `δ⁺ ≥ 2` closure, Universal Stationary In-Degree Law + Bilateral Half-Girth Theorem + 5-line entropic proof of unrestricted non-Eulerian TT-free `CH(3)` & `CH(4)`, non-stationary `q`-permutation-transportable closure
  41. `LeanCH.DATG.MengerCycleFlowerAndRegularPB` — §5.28B Bellman–Ford layer-cake & König–Ore/Menger cycle-flower integral packing, ALL finite vertex-transitive `QFree(k)` exact `ν = τ^* = d` & full all-`q` `CH(q)` closure, universal `δ⁺ ≥ 2` two-cycle flower & `2`-regular integral packing, unrestricted `δ⁻ ≤ 4` & all-`n` `5`-regular `HallPred`, Universal `2|E|` High-Vertex Theorem, pointwise `δ⁺ ≥ 3` `|B_5^+| ≥ 15` & all-`n` `4`-regular `PB(5)`/`CH(6)`, 10-line irregular weighted Shannon `(2.1)` & Adaptive-`θ` Rényi-2 tournament closure
  42. `LeanCH.DATG.HostTowerShatterAndAllQRJet` — §5.28C universal all-`q` all-`k` host-tower potential telescoping law & bilateral partition floor, 12-line all-`q` all-`a` depth-`2q` step-circle obstruction `F_a(q) ⊄ G_{2q}(q)`, exact 3-way `$r$-Jet` integral cocycle ↔ `$r$-sync` interval equivalence & width-to-depth trimming, all-`q` interval-host non-singleton depth-1 DAG law, component-collapsed & one-sided closure biclique nerves, exact line-digraph one-step obstruction, and coupled double-girth Bernstein binomial lock
  43. `LeanCH.DATG.DoublyRegStripAndPairwiseC3` — §5.28D unconditional doubly `d`-regular `CH(4)` world record (`d < ((1641 + √424328)/8442)(n - 1)` clean & `d < ((3057849 + √1504609155885)/15778698)(n - 1)` sharp), Pairwise-3-Cycle Pigeonhole ⇒ Weighted-Eulerian `CH(4)` bridge & 12-line Kneser–Hall exact 2-factor bijection on all odd Abelian Cayley tournaments, 2-line TU Integral Layering equivalence, Cyclic Coboundary Collapse (`Cob-FHT`) & Universal 1-Factor Coboundary Theorem, Zero-Potential & Rank-1 Tensor multiscale composition, and Scale-Invariant Quicksort 2-Cochain
  44. `LeanCH.DATG.NonAbelianCayleyHodgeTutte`  — §5.29A 10-line non-Abelian Kemperman–Wehn unique-representation theorem & 4-line universal asymmetric product-set bound closing Gate 12 on ALL finite Cayley tournaments (Abelian & non-Abelian, zero Feit–Thompson!), exact operator unification `Δ_1^{cyc} = (1/2) D_{G_T} + A_{G_T}`, exact Hodge–Tutte / `MASTER-12` Balinski–Nemhauser–Trotter strong duality & half-integral `Conj Half-HT` bridge (Gate 14), weighted unequal-block rank-1 corner-matching tensor composition, vertex-decoupled `B_v` deficiency `⌊(n-5)/6⌋` closing ALL regular `n ≤ 9` tournaments, `c_3^w`-ratio `≤ 2` / Skew-Hadamard closure, and Bipartisan `TT_k` expansion
  45. `LeanCH.DATG.CondensationCommutationAndDelay` — §5.29B poset-enriched lax/oplax functoriality of `R_act` (`Φ_π ≤ Ψ_π`), all-`r` exact condensation commutation `β(R_act^r(H)) = max_c β(R_act^r(H[C_c]))`, Iterated Line-Digraph Delay Theorem (`β(L^r(F)) = 1/g`, `R_act^j(L^m(F)) ≅ L^{m-j}(F)` jumping to `β(F)` at `j = m`), general triangular condensation mass-concentration `(A1.2)`, valid 3-cycle-free `T_1`-bound cut, and dual bilinear potential law `qᵀ Ψ_f ≤ xᵀ Φ_f`
  46. `LeanCH.DATG.StrongConnThresholdAndFourRegAllQ` — §5.29C bidirectional complementarity `κ⁺ = κ⁻`, all-arc `M = M_↓ ⊔ M_∂` submodularity drop, sharp punctured-atom floor `|R_v| ≥ 2(d - b) + 2`, ALL-`d` sharp `(d - 2)`-strong-connectivity threshold (`∃ v, d ≤ κ⁻(v)`), all-`k` strongly connected `δ⁺, δ⁻ ≥ 3` integral packing / `PB(k)` / `CH(q)`, UNCONDITIONAL ALL-`n`, ALL-`q` DOUBLY `4`-REGULAR `CH(q)` (`∀ q ≥ 2`!), general-`d` narrow-window reduction & `RegularMaxTauStarHolds` bridge (Gate 7), exact Jacobi–Resolvent determinantal characterization of `κ⁻(v)` over arbitrary fields incl. `𝔽_2`, Bilateral Half-Girth Cauchy–Schwarz even-`q` bridge, 4-line `(2 + √2) δ⁺ + 1` floor, multi-class closures (`δ⁺ ≤ 3` `QFree(6)`), and UNCONDITIONAL ALL-`n` UNRESTRICTED NON-EULERIAN `CH(4)` FOR ALL `δ⁺ ≤ 5`
  47. `LeanCH.DATG.PerronMetricSnellAndShannonSub` — §5.29D Perron-tilted positive-definite quasi-metric `d̃_β` & universal girth ceiling `ρ(K(β)) ≤ (n+1)/2 + ((n-1)/2) e^{-(q+1)β}`, 5 unconditional all-`q` all-`β` Gibbs–Perron closures (ALL vertex-transitive `QFree(q)`, circular DAG-grading / continuum `Greedy-Cap-TT`, `k = 1` cyclic-block `W_d^{(L)}`, diameter-`q` shortcut-free, lexicographic lifting), 4-line `QFree(3)` `PB(2) ⇒ LiteralCH3` bridge, all-`k` exact Snell-envelope Rényi-`α` stopping duality & subtree-BFS equivalence, exact 6-term Wald–Shannon stopped Markov balance & TT-confusion annihilation, 6-line zero-calculus `(2 + log 2) δ_w⁺` acyclic-`I_D` `QFree(3)` bound, 5-line heterogeneous substitution closure of Uniform-Time Shannon `(2.1)` & all-`k` `PB(k)`, and `PrimeNonTTFreeQFree3PB2Holds ⇒ LiteralCH3` bridge
  48. `LeanCH.DATG.BirkhoffLeakageAndReverseExpansion` — §5.30A exact Transitive-Leakage Cancellation Identity, Global Non-Regular Conservation & Regular Centered-Leakage `MASTER-LEAK`, `Cob_0` Slack Elimination & Automatic Doubly-Stochastic `W_{c_3} ∈ F(T)`, 2-line `c_3^{min} ≥ (n+1)/6` & 3-line `L^1`-Deviation / `tr(S^4)` Spectral Regular Closure, Regular Blowup & Rotational `Tilted-Birkhoff-Cob` Rank-1 Tensor Composition closing ALL `T_{2m+1}^{rot}[TT_k]`, Generic Reverse `B_x`-Expansion, Dual All-`k` Closed-Form Closure of `T_{3k+2}^{noD}` (BOTH Gate 13 `G_T` FPM & Gate 14 Uniform Coboundary!), and Minimal-Violator Double-Coverage (`N_1(I*) = ∅`) + Strict Reverse Super-Hall
  49. `LeanCH.DATG.DoublyRegMengerAndCutFlux`    — §5.30B doubly-regular `Eul D21` impossibility & Circular DAG-Grading (`BHG-PF`/`B6-PF` all `q, β`), 5-Line Jensen Explicit-`Q` Closure of ALL `k = 1` doubly-regular cyclic-block blowups (all `q ≥ 2, β ≥ 0`), 6-Line Far-Set Menger Superadditivity (`∀ k ≥ 2`) closing `max ν = max τ* = d` on all 6-block rings `G_{6d-6}^{(d)}` & `G^{(k,p)}`, Non-SC Bidirectional `CH(q)` (`δ^± ≥ 3, 4`), 5-Line Eulerian Cut-Flux Quadratic (`q = 3`: `s ≤ d/√5` strong / `((1+√6)/5) d` weak; `q = 4`: `s ≤ (6√2 - 8) d`), TT-Defect Concavity (`c_max ≤ (2/(3√3)) d` at `q = 3, 4` with arbitrary TTs), Complete Analytic All-`q`, All-`m` Odd-Level Self-Dual Orbit Vanishing (`Thm B`), Line-Digraph Nonnegative Bimodule Obstruction (`Thm C2`), & Zero-Float Motzkin Rational Leaf Certificate Soundness
  50. `LeanCH.DATG.TwinCompletedBHGAndRegularHubs` — §5.30C Twin-Completed Bilateral Half-Girth Operator `Ω_q^{twin}(D)` (`UNIF-TWIN-q` / `Conj BHG-TWIN`) & one-sided `Ω_q^+`, 1-line ceiling & reversal invariance, 2-line ALL-`q` `UNIF-TWIN-q ⇒ LiteralAllQCH q` (NEW Gate 2) & 3-line zero-spectral even-`q` Cauchy–Schwarz `Conj BHG-TWIN ⇒ LiteralAllQCH (2r)` bridges, Exact Circulant-Blowup Equivalence, 5-Line Linear-Ramp `MASTER-Q` Closure of ALL Shifted-Hole Cyclic Blowups `C_L^{1..k}[H_0, ..., H_{L-1}]` (`∀ q ≥ 2, k ≥ 1, L ≥ kq + 1`), 4-Line Uniform-Rayleigh Non-Eulerian `δ⁺ = 5` `CH(4)` (no SC needed!), General-`δ⁺` Exact Twin–Codegree–TT–Variance Cancellation Laws, & ALL-`δ⁺` (`d ≥ 5`) Regular-Hub Uniform-Rayleigh Closure of Unrestricted Non-Eulerian `CH(4)`
  51. `LeanCH.DATG.BipEscDualityAndOddCyclePE`  — §5.30D Root-Excavated `(BIP-ESC-2)` definition & soundness `(BIP-ESC-2) ⇒ PB(2) ⇒ LiteralCH3` (Gate 9), Exact `θ`- & `α`-Invariant Canonical Hall–Isotonic Duality + Heterogeneous Substitution Additivity, 3-Line Connectivity-to-Escaping-Hall closing ALL `d`-in-connected `d`-regular & prime-order/primitive VT digraphs at Rényi-`∞`, Exact Sawtooth Secular Law & 1-Line Unit-Circle Nonvanishing `q = 3, β = 0` `H(π)` Sawtooth Immunity, Golden-Square `(3+√5)/2` / Acyclic-`O_D` `3.0000` / Upgraded Acyclic-`I_D` `√5 + log φ` / 5-Line Zero-Calculus Motzkin–Straus Cyclic-`I_D` `5/2 + 1/(2k)` (`11/4` at `k = 2`), `QFree(2)` `SVB-3` Structural Rigidity, `QFree(3)` Zero-Mask-Loss FAS-Opening `PE` Restoration, 3-Line Weighted `C_4` & 12-Line Weighted `C_5` Full `PE`, Lexicographic Nonpositive-Core `PE` Lift, Exact 3-Orbit `M(c)` Dual on ALL `D21(m, h)`, Corrected `(SSG-EXACT-FIXED)` with `-|B|`, 10-Line Cyclic-Block Blowup `¬SSG(q)` Closure, & Universal `δ^± ≥ 2` `SSG(k)` Exclusion
  52. `LeanCH.DATG.Slot7C1AndCyclicQuadPE`      — §5.31A 15-Line Unconditional Proof of `Conj Slot7-C1` (ALL `n`, `w ≥ 0`, `s ≥ 1`) & Full `PE` (`θ ∈ [-2, 2]`, `v(M(c)) ≤ 0` `∀ c > 1/2`) on EVERY weighted cycle `C_L` (`L ≥ 3`), EVERY weighted `TT-free` cyclic digraph, EVERY arbitrary-height `TT-free` DAG, `(2SDD)` dense-TT cyclic digraphs, & ALL dense-TT cyclic `QFree(3)` towers `C_4[B_0..B_3]` / `P_3[B_0..B_2]` (`B_a ∈ StrongQuadSionPE`), Exact `-3` KL `SVB-3` & Second-Order Union-Overlap Circulation + `QFree(2)` `SVB-3` rigidity, Zero-Calculus Full `3.0000` `LiteralCH3` Closure for locally `TT-free` `I_D, O_D`, No-`n`-Floor + 2-Level Submodular Atom Peeling closing ALL SC `d`-regular `QFree(3)` with `κ ≥ d - 2` at Rényi-`∞`, & Unconditional `H(π) ≥ log(3δ⁺ + 1)` on ALL arbitrary-size `H[TT_{s_a}]` blowups
  53. `LeanCH.DATG.DoublyRegCutBernsteinAndRMS` — §5.31B Unified Half-Girth Sum `(UHG-q)` + Degree-Capped FAS-Gap Ceiling + `QFree(3)` Arc-Coupled Cross-Flux Continuous Exact-`ℚ` Bernstein All-`d` Strong (`0.6404d` / `0.6149d` / `0.5694d`) & Weak (`0.8165d` / `0.7977d`) Cut Jumps, Complete-Join Far-Set Menger Reduction, 3-Line `ℓ_2`/RMS Upgrades of BOTH TT-Defect Concavity & Off-Arc Twin–TT–Codegree Cancellation (all `q ≥ 2, 3`), 1-Line Cyclic-Shift `B_v` Bijection closing ALL 1-triangle flips `T_{2r+1}^{(a,b,c)}` (`∀ r ≥ 1`) & linear-`k` disjoint flips, Closed-Form `Tilted-Birkhoff-Cob` (`β = 1`) closures of `T_{2r+1}^{(2,r-1,r)}` & `T_{2r+1}^{(3,r-1,r-1)}`, `G_T` FPM `Δ^±(I*) ≥ 3, |I*| ≥ 9` & Dual Min-`c_3`-Sum Criterion, 3-Way Median-Hinge SCC Condensation, & 3-Line Bilinear Rank-1 Tensor Lift
  54. `LeanCH.DATG.AnalyticAllQShatterAndOddTwin3` — §5.31C 8-Line Analytic All-`q` Proof of `β(G_k(q)) = 2/(2q+1)` (`∀ q ≥ 2, 0 ≤ k ≤ 2q-1`) via uniform `R^{2q-1}`-orbit dual, **COMPLETE ZERO-GAP ANALYTIC ALL-`q` DEPTH-`2q` SINGLE-ORBIT SHATTER** (`β(G_{2q}(q) \ O_{2q}^*) = 2/(2q+1)` for EVERY `q ≥ 2`!), 6-Line `UNIF-PLUS-3` Disjointness Law (sharp Mantel-variance `n ≥ 4d + Var(d^-)/d` on TT-free & `Var(d^-) ≥ d(d-1)/2`), 5-Line `UNIF-4-on-QF3` `Q_4`/Variance Law, & All-`d` Arbitrary-Cyclic-`Z_j` `UNIF-TWIN-3` Hub Closures
  55. `LeanCH.DATG.MasterDNNAndPureLinearCH3`   — §5.31D All-`q` Blowup-Invariant `(MASTER-DNN)` Conic Theory (`PSD ∩ NN` duality, 4-line blowup congruence, `ZERO-MASK-LAW` & closed-neighborhood cliques, **100% Symbolic All-`q` (`∀ q ≥ 3`) Rank-1 Closure of `F_q`**, `ALL-Q-PEEL` + Nonnegative Gram–Bessel, **Zero-PSD Pure-Linear `HIGH-GIRTH-MQ`**, `LEX-SUBSTITUTION-INVARIANCE`, `PORT-BRIDGE-GLUE` — wired as **NEW Gate 2**!), All-`d` Non-Eulerian `CH(4)` `IN-TWIN-CANCEL`, Irregular-Hub Arc-Density `θ_v ≤ (7d-3)/(12d)`, 7-Line `(N2-MAJ)` All-`d`/All-`r` `TT ⊔ K`, `(FRAC-BALL2-EXACT)`, & 5-Line Caro–Wei All-Overlap `H_2`-Independent Multi-Hub Closure, Pure-Linear `MASTER-Q-4on3` Conditional Bridge & Positive Subclasses (`8/9`, `10/9`, Eulerian TT-free, `C_{3d+1}^{1..d}`, Substitution Lift) + 10-Line Gap-I-Free All-`θ_v ∈ [0, 1]` `SYM-QF3-HUB-ID` Irregular 4-Cycle Hub Closure
  56. `LeanCH.DATG.OperadAndTightTwinEquiv` — heterogeneous substitution, weighted and dual games, minimal failure and tight twins
  57. `LeanCH.DATG.PositiveIntertwinersAndMovableDiag` — positive root transport, fractional packing and movable diagonals
  58. `LeanCH.DATG.DirectedHomologyReturnAndForcedPassage` — cochains, geodesic passage, even returns, voltage covers and channel entropy
  59. `LeanCH.DATG.CircularNerveAndDoubleCoverMatroid` — circular nerves, rooted double covers, positive turns and period repair
  60. `LeanCH.DATG.TripleCoverRigidityAndCalibratedDiag` — `δ⁺ ≥ 3` pointwise `3k`-ball bound, rigid diameter-`q` minimal binary failure, calibrated-diagonal equivalence
  61. `LeanCH.DATG.FundamentalCatCyclicLayerAndPathMass` — no-arc-absorption, acyclic group lifts, sink-gate gluing, cyclic `ZMod h` layers, `pathLambda` decay criterion
  62. `LeanCH.DATG.SymbolicReesPooledTreesAndRankTwoSheaf` — clone Waldschmidt/packing game equality, pooled tree families, rank-two certified sheaves
  63. `LeanCH.DATG.MoserExcessIntertwinerAndCircularRow` — Moser excess descent balance, finite-kernel circular rows, Sinkhorn doubly-stochastic game scaling
  64. `LeanCH.DATG.BallPinTowerTwoOrbitAndCapacityCH` — ball-pin columns, Abelian two-orbit action CH, operator-moment test, last-exit capacity & modulus packing
  65. `LeanCH.DATG.ReverseGeodesicWidthAndQuiverCH` — small-order `n ≤ q+2`, subcubic `Δ ≤ 3`, width trees, reverse-chain packings, non-wild quiver representations
  66. `LeanCH.DATG.ShearerLLLRootedAcyclicAndBraceRackCH` — Shearer cycle-conflict & sink weights, forward-compression no-null-plane, dichromatic `feedbackNumber ≤ 1`, brace/rack trace tests
  67. `LeanCH.DATG.CutMetricQuiverMutationAndOverlapCH` — discounted `κ`-capacity, admissible quiver switches & tropical cluster signs, alternating Hall, orbital threshold, fractional overlap covers
  68. `LeanCH.DATG.GroupFreeFreimanAndCascadedPrefix` — §5.37 Group-Free Zero-Excess Directed Freiman–Plünnecke & sink-chain fiber SOS, `101`-free VC-2 weighted CH & tight classification, unconditional `q = 2` bilateral stopping modularity, deterministic `L`-step geometric cascaded prefix-cut identities & terminal-sample reuse, exact sharp strong-`QFree(q)` trap excess `M_T` & `T^*_{q,r}`
  69. `LeanCH.DATG.UnrestrictedGate2AndB1Rigidity` — §5.37 Construction A incidence-packing difference-square Gram closing unrestricted Gate 2 `(MASTER-DNN)` on ALL sinkless `((q+1)/2+1)`-shortcut-free `QFree(q)` digraphs & rank-0 predecessor-rerouting closure of positive-indegree junctions, exact equivalence of unrestricted all-`q` CH to absence of unsaturated prime connected constant-indegree `B1` equal-share exceptions (NEW Gate 18), exact `J_q` rim-trace cancellation `2(q+ρ)+C_1 = q C_q`, & pairwise mode-locking quotient homomorphism `G_* → G` preserving `QFree(q)`

  ==============================================================================
  CURATED GATE RETIREMENT & DISPROVED LEDGER (100% PRESERVED IN LIBRARY MODULES!)
  ==============================================================================
  To keep `Capstone.lean` razor-sharp, non-redundant, and 100% free of refuted
  conjectures, the following 10 former `done` gates were retired from §6B (plus
  two disproved candidates documented below; every underlying reduction
  theorem and proved positive subclass remains 100% proved and intact in its
  library module):
    1. `LiteralAllQCH_via_PiSinkhornMajorization` (`SinkhornMetricScalingAndRHP.lean`)
       — REFUTED for all `q ≥ 4` by ladder blowups (and for `q = 2, 3` at `β > 0`
       by Nyquist–Fourier sawtooth blowups `S_q`).
    2. `LiteralAllQCH_via_GibbsPerronSinkhorn` (`SinkhornPFAndAllGroupCayley.lean`)
       — REFUTED in unrestricted non-regular form for all `q ≥ 2` by Nyquist–Fourier
       sawtooth blowups `S_q = C_{2q+1}^{1,2}[C_{s_r}^{1..a_r}]`, while ALL proved
       positive subclasses remain 100% intact in Modules 40, 47, 49, & 53! Replaced in
       Frontier I by `LiteralAllQCH_via_MasterDNN` (Gate 2), `LiteralAllQCH_via_UnifTwinQ`
       (Gate 3), and `RegularAllQCH_via_MaxTauStar` (Gate 8).
    3. `WeightedEulerianCH4_via_HalfIntegralHodgeTutte` (`NonAbelianCayleyHodgeTutte.lean`)
       — RETIRED: ALL FOUR TIERS (`PairwiseC3Pigeonhole`, Unbounded `HT`, Continuous `HT`,
       and 3-Level `HalfIntegralHodgeTutteHolds`) are FORMALLY DISPROVED in exact zero-float
       rational arithmetic on unweighted `T_{11}^{noD}[TT_{2M}]` (`M = 450, N = 9,900`, excess
       `+24.8380`; `M = 500, N = 11,000`, excess `+331.8800`), while ALL proved positive
       subclasses (ALL finite Cayley tournaments, ALL regular `n ≤ 9`, ALL 1-triangle &
       linear-`k` disjoint flips, ALL `T_{3k+2}^{noD}`, `L¹`/`tr(S⁴)` spectral closures, etc.)
       remain 100% intact in Modules 43, 44, 48, & 53! Crucially, surviving Gate 15
       (`WeightedEulerianCH4_via_IntegralLayering` / `Tilted-Birkhoff-Cob`, 3-cycle-clique `≤ 1`)
       CRUSHES those exact same `T_{11,17,23}^{noD}[S_a]` killers unconditionally for ALL `K ≥ 1`
       and ANY inner `S_a` (`0.943709, 0.924308, 0.888953 < 1`)!
    4. `LiteralCH3_via_PrimeQFree3PB2` (`PerronMetricSnellAndShannonSub.lean`)
       — Upgraded & sharpened in Frontier II to `LiteralCH3_via_BipEsc2` (Gate 9,
       root-excavated `(BIP-ESC-2) ⇒ PB(2) ⇒ LiteralCH3`; Module 47 remains 100% intact!).
    5. `LiteralCH3_via_SharpCubicWall` (`HodgeAndFredholm.lean`)
       — Frozen cubic-only frontier; superseded by Frontiers I–II.
    6. `LiteralAllQCH_via_PositiveWordBound` (`MinimalDetSignAndWordBound.lean`)
       — Strictly subsumed by compressed `O(q(1 + log* N))` depth
       `LiteralAllQCH_via_CompressedRestrictedWordBound` (Gate 1).
    7. `LiteralCH3_and_CH4_via_SignedBisectionCut` (`ClosureReductions.lean`)
       — Strictly subsumed by `LiteralCH3_and_CH4_via_ParabolicEnvelope` (Gate 10).
    8. `WeightedEulerianCH4_via_UnweightedEQC2` (`HalfRadius.lean`),
       `WeightedEulerianCH4_via_SylvesterJacobian` (`ClosureReductions.lean`), and
       `WeightedEulerianCH4_and_CH3_QFree4_via_Ehalf` (`MEQC2AndLinialShoshani.lean`)
       — Consolidated into Frontier III's 3 surviving orthogonal gates (Gates 14–16).
    • *Disproved Pure-Linear Candidate (NOT installed in §6B):* `Conj MASTER-Q-4on3`
      (`MasterDNNAndPureLinearCH3.lean`) is FORMALLY DISPROVED in exact zero-float integer
      arithmetic on an infinite strongly connected `QFree(3)` family `H_g` (`g ≥ 4`) obeying
      `c^*_{4|3}(H_g; Ω_4^{twin}) ≤ (452g - 45)/(459g - 66) < 1`, giving `1763/1770 ≈ 0.996045 < 1`
      at `1,106` vertices (`g = 4`, killing all 4 masks & `B_1 + Q_4`, plus `2233/2235 < 1` at
      `2,954` vertices with acyclic height-2 neighborhoods). Its dual `X` has `X_{vv} = 0 < X_{iv} = Y`
      (violently non-PSD!), proving that the PSD + nonnegative-clique coupling in **Live Gate 2
      (`LiteralAllQCH_via_MasterDNN`)** is strictly load-bearing! All proved theorems in Module 55
      (sound conditional bridge `masterQ4on3_implies_literalCH3`, universal `8/9` & `10/9` floors,
      Eulerian TT-free, `C_{3d+1}^{1..d}`, substitution lift, and Gap-I-free all-`θ_v ∈ [0,1]`
      `SYM-QF3-HUB-ID`) remain 100% proved and intact!

    • The universal `OneProtectedMaximumHolds q` at ε = 1/n is false for every q ≥ 2.
      Delete one marked join arc between two depth-h tight substitutions in a
      (q+1)-cycle. For h ≥ 3 both orientations have a unique maximizing root,
      with ε* < 4q²(q+1)^(-2h-1) < 1/n. These prime, two-sided irregular examples
      have proper short-walk-closed sets and equalizer mass strictly above one.
      Module 57 proves the conditional `oneProtectedMaximum_implies_literalAllQCH`.
      The counterexample is described in Part V of the monograph. The refuted
      premise is not an open goal.

    • *Disproved Forward-Supported Strengthening (`D98` / `DATG 108` — NOT installed in §6B):*
      The forward-supported restriction `B3` of `(MASTER-DNN)` (`supp(Q) ⊆ B^+_{⌈q/2⌉}`)
      is FORMALLY DISPROVED for every `q ≥ 5` on diameter-4 affine-plane junctions, where
      `c_F < 1 ≤ c_P ≤ c_D`. Crucially, **unrestricted Live Gate 2 (`LiteralAllQCH_via_MasterDNN`)**
      remains 100% INTACT and is now unconditionally closed via Construction A incidence-packing
      difference-square Gram on ALL sinkless `((q+1)/2 + 1)`-shortcut-free `QFree(q)` digraphs
      (and at PSD rank 0 on all positive-indegree shortcut-free junctions) in Module 69!

  See `LeanCH/DATG/CATALOG.md` for the full module index, import DAG, and theorem map.
  Running `lean` on this file intentionally fails EXACTLY at the eighteen `done` open-goal
  lines in §6B (0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `maxHeartbeats` bumps).
-/
import LeanCH.DATG.Core
import LeanCH.DATG.HodgeAndFredholm
import LeanCH.DATG.OAIAndMinimalCE
import LeanCH.DATG.GapComplex
import LeanCH.DATG.AllQTower
import LeanCH.DATG.AllQOAIAndL02
import LeanCH.DATG.CayleyPBAndL03
import LeanCH.DATG.HalfRadius
import LeanCH.DATG.AutoReversalL02
import LeanCH.DATG.MEQC2AndLinialShoshani
import LeanCH.DATG.SkewPencilAndDeletion
import LeanCH.DATG.MultiRootBounds
import LeanCH.DATG.ClosureReductions
import LeanCH.DATG.AllQComplementaryGames
import LeanCH.DATG.AllQPowerBall
import LeanCH.DATG.SylvesterKonigHall
import LeanCH.DATG.ParabolicAndPKER
import LeanCH.DATG.BHallAndDetuning
import LeanCH.DATG.InRegularPKERAndIsotonePE
import LeanCH.DATG.SixRegularCH4AndBHall
import LeanCH.DATG.IrregularPKERAndStrongPE
import LeanCH.DATG.VertexTransitiveBHallAndCommutant
import LeanCH.DATG.ThreeRegAllKPBAndIntervalPE
import LeanCH.DATG.GeneralReductionsAndTransfer
import LeanCH.DATG.TournamentFlagAndHodge
import LeanCH.DATG.AllQComplementaryPencil
import LeanCH.DATG.GirthPartitionCohomology
import LeanCH.DATG.WalkCovarianceAndWitnessBridge
import LeanCH.DATG.AnalyticResolventDATG
import LeanCH.DATG.SimplicialHodgeAndCirculants
import LeanCH.DATG.RecursiveHostAndTransfer
import LeanCH.DATG.MinimalDetSignAndWordBound
import LeanCH.DATG.WeightedEulerianNineEighths
import LeanCH.DATG.HalfCircleBreachAndWinding
import LeanCH.DATG.CompressedHostDepthAndCriterion
import LeanCH.DATG.FourFreeFASAndTwentyEightTwentyFifths
import LeanCH.DATG.SinkhornMetricScalingAndRHP
import LeanCH.DATG.NerveCollapseSpinAndJetCocycle
import LeanCH.DATG.FourRegPBAndSharpWindowDAG
import LeanCH.DATG.SinkhornPFAndAllGroupCayley
import LeanCH.DATG.MengerCycleFlowerAndRegularPB
import LeanCH.DATG.HostTowerShatterAndAllQRJet
import LeanCH.DATG.DoublyRegStripAndPairwiseC3
import LeanCH.DATG.NonAbelianCayleyHodgeTutte
import LeanCH.DATG.CondensationCommutationAndDelay
import LeanCH.DATG.StrongConnThresholdAndFourRegAllQ
import LeanCH.DATG.PerronMetricSnellAndShannonSub
import LeanCH.DATG.BirkhoffLeakageAndReverseExpansion
import LeanCH.DATG.DoublyRegMengerAndCutFlux
import LeanCH.DATG.TwinCompletedBHGAndRegularHubs
import LeanCH.DATG.BipEscDualityAndOddCyclePE
import LeanCH.DATG.Slot7C1AndCyclicQuadPE
import LeanCH.DATG.DoublyRegCutBernsteinAndRMS
import LeanCH.DATG.AnalyticAllQShatterAndOddTwin3
import LeanCH.DATG.MasterDNNAndPureLinearCH3
import LeanCH.DATG.OperadAndTightTwinEquiv
import LeanCH.DATG.PositiveIntertwinersAndMovableDiag
import LeanCH.DATG.DirectedHomologyReturnAndForcedPassage
import LeanCH.DATG.CircularNerveAndDoubleCoverMatroid
import LeanCH.DATG.TripleCoverRigidityAndCalibratedDiag
import LeanCH.DATG.FundamentalCatCyclicLayerAndPathMass
import LeanCH.DATG.SymbolicReesPooledTreesAndRankTwoSheaf
import LeanCH.DATG.MoserExcessIntertwinerAndCircularRow
import LeanCH.DATG.BallPinTowerTwoOrbitAndCapacityCH
import LeanCH.DATG.ReverseGeodesicWidthAndQuiverCH
import LeanCH.DATG.ShearerLLLRootedAcyclicAndBraceRackCH
import LeanCH.DATG.CutMetricQuiverMutationAndOverlapCH
import LeanCH.DATG.GroupFreeFreimanAndCascadedPrefix
import LeanCH.DATG.UnrestrictedGate2AndB1Rigidity

open scoped BigOperators Topology
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §6A. Master Unconditional DATG & Caccetta–Häggkvist Achievements
         (100% PROVED — ZERO `done`, ZERO `sorry`, ZERO custom axioms!)
    ========================================================================== -/

/-- A fractional packing at a root uses the interiors of shortest returns.
Each vertex pays at most its mass, and the packed weight must cover the
incoming mass at the root. Different roots may use different packings. -/
def RootedFirstReturnPacking {n : ℕ} (q : ℕ) (D : OrientedDigraph n)
    (p : Fin n → ℝ) (r : Fin n) : Prop :=
  ∃ (t : ℕ) (C : Fin t → Finset (Fin n)) (a : Fin t → ℝ),
    (∀ i, r ∈ C i ∧ PassageCycle D univ (C i) (q + 1)) ∧
    (∀ i, 0 ≤ a i) ∧ (∑ j ∈ D.inNbrs r, p j) ≤ ∑ i, a i ∧
    ∀ j, j ≠ r → (∑ i, if j ∈ C i then a i else 0) ≤ p j

/-- In a shortest positive return of length q+1 there are at least q
vertices other than the root. Sum their capacities, then dualize. -/
theorem rootedFirstReturnPacking_weightedCH {n q : ℕ} {D : OrientedDigraph n}
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (h : ∀ r, RootedFirstReturnPacking q D p r) : WeightedBinaryCH q D := by
  apply hasCHDualCert_implies_weightedBinaryCH
  refine ⟨p, hp, hm, ?_⟩
  intro r
  obtain ⟨t, C, a, hC, ha, hmass, hcap⟩ := h r
  have size (i : Fin t) : q ≤ ((C i).erase r).card := by
    obtain ⟨hr, c⟩ := hC i
    have step : ∀ x, ∃ y, x ∈ C i → y ∈ C i ∧ D.adj x y = true := by
      intro x
      by_cases hx : x ∈ C i
      · cases c.rotate hx with
        | cons _ e tail => exact ⟨_, fun _ => ⟨tail.start, e⟩⟩
      · exact ⟨x, fun h' => (hx h').elim⟩
    choose s hs using step
    have hc := c.card_bound s (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2)
    rw [card_erase_of_mem hr]
    omega
  have bound : (q : ℝ) * ∑ j ∈ D.inNbrs r, p j ≤ ∑ j ∈ univ.erase r, p j := by
    calc
      _ ≤ (q : ℝ) * ∑ i, a i := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
      _ ≤ ∑ i, ∑ j ∈ univ.erase r, if j ∈ C i then a i else 0 := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        have he : ((univ.erase r).filter fun j => j ∈ C i) = (C i).erase r := by
          ext j
          simp
        rw [← sum_filter, he, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size i)) (ha i)
      _ ≤ _ := by
        rw [sum_comm]
        exact sum_le_sum fun j hj => hcap j (mem_erase.mp hj).1
  rw [sum_erase_eq_sub (mem_univ r), hm] at bound
  linarith only [bound]

/-- The library predicate excludes simultaneous in- and out-twins.
At the universal cutoff even equality of the open out-rows alone is equivalent. -/
theorem literalAllQCH_iff_tightOpenOutTwinFree {q : ℕ} (hq : 2 ≤ q) :
    LiteralAllQCH q ↔ ∀ (n d : ℕ), 0 < d → n = q * d + 1 → ∀ D : OrientedDigraph n,
      DATGStrong D → ¬ D.hasDirectedCycleLe q → D.Outregular d → ¬ HasOpenOutTwin D := by
  constructor
  · rintro hl n d _ hn D _ hf hd ⟨u, v, huv, he⟩
    exact literalAllQCH_tight_no_out_domination hq hl hn hd hf ⟨u, v, huv, he.subset⟩
  · intro h
    apply (literalAllQCH_iff_tightTwinFree hq).mpr
    rintro n d hd hn D hs hf hr ⟨u, v, huv, he, _⟩
    exact h n d hd hn D hs hf hr ⟨u, v, huv, he⟩

/-- All structural restrictions and both equalizers belong to the same witness. -/
theorem simultaneousMinimalBinaryFailure {q : ℕ} (hq : 2 ≤ q) (h : ¬ LiteralAllQCH q) :
    ∃ (n : ℕ) (D : OrientedDigraph n), MinimalBinaryFailure q D ∧
      DATGStrong D ∧ BinaryPrime D ∧
      (∀ d, ¬ D.Outregular d) ∧ (∀ d, ¬ (binaryReverse D).Outregular d) ∧
      ¬ HasOutDomination D ∧ ¬ HasOutDomination (binaryReverse D) ∧
      ∃ x y, PositiveBinaryEqualizer q D x ∧ PositiveBinaryEqualizer q (binaryReverse D) y ∧
        (∑ i, x i) = ∑ i, y i ∧ (∑ i, x i) < 1 := by
  obtain ⟨n, D, hm, ho, hi⟩ := exists_irregular_minimalBinaryFailure hq h
  obtain ⟨hout, hin⟩ := minimalBinaryFailure_antichains hq hm
  obtain ⟨x, hx, ex, hx1⟩ := minimalBinaryFailure_equalizer hm
  obtain ⟨y, hy, ey, _⟩ := minimalBinaryFailure_equalizer (minimalBinaryFailure_reverse hm)
  have px : PositiveBinaryEqualizer q D x := ⟨hx, ex⟩
  have py : PositiveBinaryEqualizer q (binaryReverse D) y := ⟨hy, ey⟩
  exact ⟨n, D, hm, minimalBinaryFailure_strong hm, minimalBinaryFailure_prime hm,
    ho, hi, hout, hin, x, y, px, py, binaryEqualizer_mass px py, hx1⟩

/-- **Master Unconditional All-`q` DATG Showcase (100% PROVED):**
    Bundles the strongest unconditional all-`n` / all-`q` theorems proved across the
    59-module DATG library:
    1. **All finite vertex-transitive `QFree(k)` digraphs & Prime/Primitive VT Escaping-Hall:**
       exact integral `k`-path packing `ν = τ^* = d`, unweighted `PB(k)` (`∀ k ≥ 1`), full all-`q`
       `CH(q)` (`∀ q ≥ 2`), full all-`q`, all-`β ≥ 0` uniform Sinkhorn & Gibbs–Perron closure,
       AND **Connectivity-to-Escaping-Hall Rényi-`∞` `(BIP-ESC-2)` closure** on all prime-order /
       primitive VT digraphs.
    2. **All finite Cayley groups, all `δ⁺ ≥ 2`, `k = 1` Doubly-Regular Cyclic-Block Blowups,
       & Linear-Ramp `MASTER-Q` Shifted-Hole Cyclic Blowups `C_L^{1..k}[H_0, ..., H_{L-1}]`:**
       full all-`q`, all-`β ≥ 0` Gibbs–Perron majorization on all finite Cayley groups, `δ⁺ ≥ 2`,
       and `k = 1` doubly-regular cyclic-block blowups (5-line Jensen explicit `Q_Ω`), PLUS exact
       Linear-Ramp `MASTER-Q` `UNIF-TWIN-q` & `CH(q)` closure on ALL `C_L^{1..k}[H_0, ..., H_{L-1}]`
       (`∀ q ≥ 2, k ≥ 1, L ≥ kq + 1`).
    3. **Sharp `(d - 2)`-Strong-Connectivity Threshold, All-`k` SC `δ⁺, δ⁻ ≥ 3` Packing,
       `3`-Regular `PB(k)`, & Cyclic-Block Blowup `¬SSG(q)` Closure:**
       `κ_strong ≥ d - 2 ⇒ ∃ v, κ⁻(v) ≥ d` (all `d ≥ 2`), exact integral `3`-path packing / `PB(k)`
       / all-`q` `CH(q)` for all SC `δ⁺, δ⁻ ≥ 3`, doubly `3`-regular all-`k` unweighted `PB(k)`,
       AND 10-line `¬StrictSubsetGrowthK q` closure of ALL cyclic-block blowups `C_{mq+1}^{1..m}[B]`.
    4. **UNCONDITIONAL ALL-`n`, ALL-`q` DOUBLY `4`-REGULAR `CH(q)` (`∀ q ≥ 2`!):**
       `4 * q + 1 ≤ n` for EVERY finite nonempty doubly `4`-regular `QFree(q)` digraph,
       plus `4`-regular `QFree(2..5)` `HallPred`/`PB(3..5)`.
    5. **All-`r` Exact Condensation Commutation, Complete Analytic All-`q` Depth-`≤ 2q-1` Proof,
       COMPLETE ZERO-GAP ANALYTIC ALL-`q` DEPTH-`2q` SINGLE-ORBIT SHATTER (`∀ q ≥ 2`!),
       Analytic Odd-Level Self-Dual Orbit Vanishing (`Thm B`), & `δ⁺ ≥ 3` `QFree(6)` (`19 ≤ n`):**
       `β(R_act^r(H)) = max_c β(R_act^r(H[C_c]))`, 8-line analytic `β(G_k(q)) = 2/(2q+1)` (`k ≤ 2q-1`),
       **exact analytic `β(G_{2q}(q) \ O_{2q}^*) = 2/(2q+1)` for EVERY `q ≥ 2`**, zero self-dual
       dihedral orbits in `G_{2m+1}(q)` (`∀ q ≥ 2, m ≥ 0`), and unrestricted `δ⁺ ≥ 3` `QFree(6)` (`19 ≤ n`).
    6. **All-`q` `(MASTER-DNN)` Symbolic Closures, Zero-PSD High-Girth Pure-Linear `MASTER-Q`,
       & 3-Line `ℓ_2`/RMS Off-Arc Twin–TT–Codegree Cancellation (`∀ q ≥ 2, 3`):**
       100% symbolic all-`q` (`∀ q ≥ 3`) Rank-1 `(MASTER-DNN)` closure of `F_q`, universal recursive
       lexicographic substitution invariance preserving exact PSD rank, zero-PSD pure-linear
       `HIGH-GIRTH-MQ` (`∀ q ≥ 2`), and 3-line `ℓ_2`/RMS off-arc twin–TT–codegree cancellation.
    7. Substitution, weighted and dual equivalences, tight twins and simultaneous minimal failure.
    8. Root transport, fractional row packing and movable-diagonal certificates.
    9. Positive cochains, local geodesics, forced passage, rooted first returns,
       noncyclic voltage covers and free-input channel entropy.
    10. Circular nerves, two-trace packing, positive turns and period repair. -/
theorem DATG_MasterUnconditional_AllQ :
    -- (1) All finite vertex-transitive `QFree(k)` + Prime/Primitive VT Escaping-Hall at Rényi-`∞`
    ((∀ {n d k : ℕ}, 1 ≤ k → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe k →
      (∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
        (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) →
      (∀ v : Fin n, (D.outNbrs v).card = d ∧ (D.inNbrs v).card = d) →
      ∀ v : Fin n,
        revHamidouneConn D v = d ∧
        (∃ P : Finset (Finset (Fin n)), P ⊆ backWalkVertexSets D k v ∧
          (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧ P.card = d) ∧
        (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
          (d : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u) ∧
        k * d ≤ (D.kInBall k v).card ∧
        k * d ≤ (D.kOutBall k v).card) ∧
     (∀ {n d q : ℕ}, 0 < n → 2 ≤ q → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      (∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
        (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) →
      (∀ v : Fin n, (D.outNbrs v).card = d ∧ (D.inNbrs v).card = d) →
      q * d + 1 ≤ n) ∧
     (∀ {n d q : ℕ}, 0 < n → 1 ≤ q → ∀ (D : OrientedDigraph n) (hsc : IsStronglyConnected D),
      ¬D.hasDirectedCycleLe q →
      (∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
        (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) →
      (∀ v : Fin n, (D.outNbrs v).card = d ∧ (D.inNbrs v).card = d) →
      ∀ {β : ℝ}, 0 ≤ β →
        let unif : Fin n → ℝ := fun _ => 1 / (n : ℝ)
        sinkhornBenchmark q (d : ℝ) β ≤ sinkhornFreeEnergy D hsc unif β ∧
        sinkhornBenchmark q (d : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β) ∧
     (∀ {n d : ℕ} (D : OrientedDigraph n), D.DoublyRegular d →
      (∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
        (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) →
      (∀ A : Finset (Fin n), 2 ≤ A.card → A.card < n →
        (∀ σ : Equiv.Perm (Fin n), (∀ a b, D.adj (σ a) (σ b) = D.adj a b) →
          A.image σ = A ∨ Disjoint A (A.image σ)) → False) →
      (∀ Y : Finset (Fin n), Y.Nonempty → Y ∪ revBdry D Y ≠ Finset.univ → d ≤ (revBdry D Y).card) ∧
      (∀ v : Fin n, HallPredAt D v ∧ 2 * d ≤ (D.kInBall 2 v).card ∧ BipEsc2At D (fun _ => 1) v))) ∧
    -- (2) Cayley groups, `δ⁺ ≥ 2`, `k = 1` doubly-reg Jensen `Q_Ω`, & Linear-Ramp `MASTER-Q` `C_L^{1..k}[H]`
    ((∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] {q : ℕ}, 2 ≤ q →
      ∀ (S : Finset G), (∀ k : ℕ, 1 ≤ k → k ≤ q → (1 : G) ∉ iterProdSet S k) →
      ∀ (h1 : (1 : G) ∉ S) (hanti : ∀ s ∈ S, s⁻¹ ∉ S)
        (hsc : IsStronglyConnected (cayleyDigraph S h1 hanti)) {β : ℝ}, 0 ≤ β →
        let D := cayleyDigraph S h1 hanti
        let unif : Fin (Fintype.card G) → ℝ := fun _ => 1 / (Fintype.card G : ℝ)
        sinkhornBenchmark q (S.card : ℝ) β ≤ sinkhornFreeEnergy D hsc unif β ∧
        sinkhornBenchmark q (S.card : ℝ) β ≤ gibbsPerronFreeEnergy D hsc β) ∧
     (∀ {n q : ℕ}, 0 < n → 1 ≤ q → ∀ (D : OrientedDigraph n) (hsc : IsStronglyConnected D),
      ¬D.hasDirectedCycleLe q → (∀ v : Fin n, 2 ≤ D.outDeg v) →
      ∀ {β : ℝ}, 0 ≤ β → sinkhornBenchmark q 2 β ≤ gibbsPerronFreeEnergy D hsc β) ∧
     (∀ {n q d p0 p1 : ℕ}, 0 < n → 2 ≤ q → 1 ≤ d → 1 ≤ p0 → 1 ≤ p1 →
      ∀ (D : OrientedDigraph n) (hsc : IsStronglyConnected D), ¬D.hasDirectedCycleLe q →
      ∀ (parity : Fin n → Bool),
      p0 + p1 - d ≤ p0 → p0 + p1 - d ≤ p1 → d ≤ p0 + p1 →
      ((Finset.univ.filter fun u : Fin n => parity u = false).card * (p0 + p1) = n * p0 ∧
       (Finset.univ.filter fun u : Fin n => parity u = true).card * (p0 + p1) = n * p1) →
      (∀ m : ℕ, 1 ≤ m → m ≤ q → m % 2 = 1 →
        (∀ u : Fin n, (Finset.univ.filter fun v : Fin n => dirDist D hsc u v = m).card = d) ∧
        (∀ v : Fin n, (Finset.univ.filter fun u : Fin n => dirDist D hsc u v = m).card = d)) →
      (∀ m : ℕ, 1 ≤ m → m ≤ q → m % 2 = 0 →
        (∀ u : Fin n, (Finset.univ.filter fun v : Fin n => dirDist D hsc u v = m).card =
          if parity u = false then 2 * p0 - (p0 + p1 - d) else 2 * p1 - (p0 + p1 - d)) ∧
        (∀ v : Fin n, (Finset.univ.filter fun u : Fin n => dirDist D hsc u v = m).card =
          if parity v = false then 2 * p0 - (p0 + p1 - d) else 2 * p1 - (p0 + p1 - d)) ∧
        (∀ u v : Fin n, dirDist D hsc u v = m → parity u = parity v)) →
      (∃ QΩ : Matrix (Fin n) (Fin n) ℝ,
        IsRowStochastic QΩ ∧ (∀ j : Fin n, ∑ i : Fin n, QΩ i j = 1) ∧
        (∀ i j : Fin n, QΩ i j ≠ 0 → bhgMat D q i j = 1) ∧
        Real.log ((q * d + 1 : ℕ) : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (QΩ i)) ∧
      (∀ {β : ℝ}, 0 ≤ β →
        sinkhornBenchmark q (d : ℝ) β ≤ sinkhornFreeEnergy D hsc (fun _ => 1 / (n : ℝ)) β ∧
        sinkhornFreeEnergy D hsc (fun _ => 1 / (n : ℝ)) β ≤ gibbsPerronFreeEnergy D hsc β)) ∧
     (∀ {q k L : ℕ} (_hq : 2 ≤ q) (_hk : 1 ≤ k) (_hL : k * q + 1 ≤ L),
      let H := circulantDigraph L k (by nlinarith)
      (∃ Q : Matrix (Fin L) (Fin L) ℝ,
        (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j : Fin L, Q i j = 1) ∧
        ∀ i j : Fin L,
          (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) i j +
          (Q * ((1 : Matrix (Fin L) (Fin L) ℝ) + (q : ℝ) • H.adjMat)) j i =
          omegaTwin H q i j + omegaTwin H q j i) ∧
      (∀ (s : Fin L → ℕ), (∀ i, 1 ≤ s i) →
        ∀ (F : ∀ i : Fin L, OrientedDigraph (s i)),
        (∀ i : Fin L, ∃ a : Fin (s i), q * ((F i).outNbrs a).card + 1 ≤ s i) →
        let G := blockBlowupDigraph H s F
        let N := Fintype.card (Σ i : Fin L, Fin (s i))
        ∀ d : ℕ, (∀ u : Fin N, d ≤ (G.outNbrs u).card) →
          (((q * d + 1) * N : ℕ) : ℝ) ≤ ∑ u : Fin N, ∑ v : Fin N, omegaTwin G q u v ∧
          q * d + 1 ≤ N))) ∧
    -- (3) Sharp `(d - 2)`-SC threshold, SC `δ⁺, δ⁻ ≥ 3` packing, `3`-reg `PB(k)`, & cyclic-block `¬SSG(q)`
    ((∀ {n d : ℕ}, 0 < n → 2 ≤ d → ∀ (D : OrientedDigraph n), IsStronglyConnectedK D (d - 2) →
      (∀ v : Fin n, d ≤ (D.outNbrs v).card) → (∀ v : Fin n, d ≤ (D.inNbrs v).card) →
      ∃ v : Fin n, d ≤ revHamidouneConn D v) ∧
     (∀ {n k : ℕ}, 0 < n → 1 ≤ k → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe k →
      IsStronglyConnectedK D 1 →
      (∀ v : Fin n, 3 ≤ (D.outNbrs v).card) → (∀ v : Fin n, 3 ≤ (D.inNbrs v).card) →
      (∃ v : Fin n, 3 ≤ revHamidouneConn D v ∧
        (∃ P : Finset (Finset (Fin n)), P ⊆ backWalkVertexSets D k v ∧
          (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧ 3 ≤ P.card) ∧
        (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
          (3 : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u) ∧
        3 * k ≤ (D.kInBall k v).card) ∧
      (2 ≤ k → 3 * k + 1 ≤ n)) ∧
     (∀ {n k : ℕ}, 0 < n → 2 ≤ k → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe k →
      D.DoublyRegular 3 → ∃ v : Fin n, k * (D.outNbrs v).card ≤ (D.kInBall k v).card) ∧
     (∀ {n q m : ℕ}, 2 ≤ q → 1 ≤ m → ∀ (D : OrientedDigraph n) (proj : Fin n → Fin (m * q + 1)),
      Function.Surjective proj →
      (∀ u v : Fin n, proj u ≠ proj v →
        (D.adj u v = true ↔
          1 ≤ ((proj v).val + (m * q + 1) - (proj u).val) % (m * q + 1) ∧
          ((proj v).val + (m * q + 1) - (proj u).val) % (m * q + 1) ≤ m)) →
      (∀ r : Fin (m * q + 1),
        (∀ u v : Fin n, proj u = r → proj v = r → D.adj u v = false) ∨
        (∀ v : Fin n, proj v = r → ∃ u : Fin n, proj u = r ∧ D.adj u v = true)) →
      ¬StrictSubsetGrowthK q D)) ∧
    -- (4) UNCONDITIONAL ALL-`n`, ALL-`q` DOUBLY `4`-REGULAR `CH(q)` (`∀ q ≥ 2`!) & `QFree(2..5)` `HallPred`/`PB(3..5)`
    ((∀ {n q : ℕ}, 0 < n → 2 ≤ q → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
      D.DoublyRegular 4 → 4 * q + 1 ≤ n) ∧
     (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 2 →
      D.DoublyRegular 4 → ∃ v : Fin n, HallPredAt D v ∧ 8 ≤ (D.kInBall 2 v).card) ∧
     (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 → D.DoublyRegular 4 →
      (∃ u : Fin n, 12 ≤ (D.kOutBall 3 u).card) ∧ (∃ v : Fin n, 12 ≤ (D.kInBall 3 v).card)) ∧
     (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 → D.DoublyRegular 4 →
      (∃ u : Fin n, 16 ≤ (D.kOutBall 4 u).card) ∧ (∃ v : Fin n, 16 ≤ (D.kInBall 4 v).card)) ∧
     (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 5 → D.DoublyRegular 4 →
      (∃ u : Fin n, 20 ≤ (D.kOutBall 5 u).card) ∧ (∃ v : Fin n, 20 ≤ (D.kInBall 5 v).card))) ∧
    -- (5) All-`r` Condensation Commutation, Analytic All-`q` `k ≤ 2q-1` & Depth-`2q` Shatter, Odd Self-Dual Vanishing, & `δ⁺ ≥ 3` `QFree(6)`
    ((∀ {n m : ℕ} (hm : 0 < m) (H : OrientedDigraph n) (f : Fin n → Fin m), IsTopoSCCMap H f →
      ∀ r : ℕ, 1 ≤ r →
        digraphBeta (activeHostIter r ⟨n, H⟩).2 =
          (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
            (fun c => digraphBeta (activeHostIter r ⟨(Finset.univ.filter fun u => f u = c).card,
              inducedSub H (Finset.univ.filter fun u => f u = c)⟩).2)) ∧
     (∀ {q : ℕ}, 2 ≤ q →
      (∀ k : ℕ, k ≤ 2 * q - 1 → digraphBeta (activeHostTower q k).2 = (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ)) ∧
      (∃ Ostar : Finset (Fin (activeHostTower q (2 * q)).1),
        Ostar.card = 2 * q + 1 ∧
        digraphBeta (inducedSub (activeHostTower q (2 * q)).2 (Finset.univ \ Ostar)) =
          (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ))) ∧
     (∀ {q : ℕ}, 2 ≤ q → ∀ m : ℕ,
      (∀ w : Fin (activeHostTower q (2 * m + 1)).1, hostRev q (2 * m + 1) w ≠ w) ∧
      (∀ v : Fin (activeHostTower q (2 * m + 1)).1,
        ¬∃ s : ℕ, s < 2 * q + 1 ∧ hostRev q (2 * m + 1) v = (hostRot q (2 * m + 1))^[s] v)) ∧
     (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 6 →
      (∀ v : Fin n, 3 ≤ (D.outNbrs v).card) → 19 ≤ n)) ∧
    -- (6) All-`q` `(MASTER-DNN)` Symbolic `F_q` & Substitution Invariance, Zero-PSD `HIGH-GIRTH-MQ`, & 3-Line `ℓ_2`/RMS Off-Arc Twin–TT
    ((∀ {q : ℕ} (hq : 3 ≤ q),
      let H := fqWitnessDigraph q hq
      ¬H.hasDirectedCycleLe q ∧ HasMasterDNNCertOfRank H q 1 1) ∧
     (∀ {m q : ℕ} (_hq : 2 ≤ q) (H : OrientedDigraph m), (∀ i : Fin m, (H.outNbrs i).Nonempty) →
      ∀ (s : Fin m → ℕ), (∀ i, 1 ≤ s i) →
      ∀ (F : ∀ i : Fin m, OrientedDigraph (s i)) (p : ∀ i : Fin m, Fin (s i) → ℝ),
      (∀ i y, 0 ≤ p i y) → (∀ i, ∑ y : Fin (s i), p i y = 1) →
      (∀ i (y : Fin (s i)), p i y + (q : ℝ) * ∑ x : Fin (s i), p i x * (F i).adjMat x y ≤ 1) →
      let G := blockBlowupDigraph H s F
      (∀ {c : ℝ}, HasMasterDNNCert H q c → HasMasterDNNCert G q c) ∧
      (∀ {r : ℕ} {c : ℝ}, HasMasterDNNCertOfRank H q r c → HasMasterDNNCertOfRank G q r c)) ∧
     (∀ {m q : ℕ} (_hq : 2 ≤ q) (H : OrientedDigraph m) (σm σp : Fin m → Fin m),
      (∀ i : Fin m, H.adj (σm i) i = true) → (∀ i : Fin m, H.adj i (σp i) = true) →
      (∀ i : Fin m,
        (∀ t < (q + 1) / 2, σm i ≠ σp^[t] i) ∧
        (∀ t1 < (q + 1) / 2, ∀ t2 < (q + 1) / 2, t1 ≠ t2 → σp^[t1] i ≠ σp^[t2] i)) →
      (∀ i j : Fin m,
        (H.adj (σm i) j = true → ∀ t < (q + 1) / 2, H.adj (σp^[t] i) j = false) ∧
        (∀ t1 < (q + 1) / 2, ∀ t2 < (q + 1) / 2, t1 ≠ t2 → H.adj (σp^[t1] i) j = true → H.adj (σp^[t2] i) j = false) ∧
        (H.adj (σm i) j = true → j ≠ σm i ∧ ∀ t < (q + 1) / 2, j = σp^[t] i → t = 0) ∧
        (∀ t < (q + 1) / 2, H.adj (σp^[t] i) j = true → j ≠ σm i ∧ ∀ s < (q + 1) / 2, j = σp^[s] i → s = t + 1)) →
      (∀ i j : Fin m, i ≠ j → H.adj i j = false → H.adj j i = false → σm i ≠ σm j →
        let hit (a b : Fin m) : Prop :=
          b = σm a ∨ (∃ t < (q + 1) / 2, b = σp^[t] a) ∨ H.adj (σm a) b = true ∨ (∃ t < (q + 1) / 2, H.adj (σp^[t] a) b = true)
        ¬(hit i j ∧ hit j i)) →
      (∀ i j : Fin m, H.adj i j = true → i ≠ σm j →
        ¬(i = σm j ∨ (∃ t < (q + 1) / 2, i = σp^[t] j) ∨ H.adj (σm j) i = true ∨ (∃ t < (q + 1) / 2, H.adj (σp^[t] j) i = true))) →
      HasMasterDNNCertOfRank H q 0 1) ∧
     (∀ {n q d : ℕ}, 0 < n → 2 ≤ d → ∀ (D : OrientedDigraph n), D.DoublyRegular d →
      let coOut (u v : Fin n) : ℕ := (Finset.univ.filter fun w : Fin n => D.adj u w = true ∧ D.adj v w = true).card
      let offPair (u v : Fin n) : Prop := u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false
      let sumAll : ℝ := ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (coOut u v : ℝ) else 0
      let sumSqAll : ℝ := ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (coOut u v : ℝ) ^ 2 else 0
      let sumOff : ℝ := ∑ u : Fin n, ∑ v : Fin n, if offPair u v then (coOut u v : ℝ) else 0
      let sumSqOff : ℝ := ∑ u : Fin n, ∑ v : Fin n, if offPair u v then (coOut u v : ℝ) ^ 2 else 0
      let totalOm : ℝ := ∑ u : Fin n, ∑ v : Fin n, bhgTwinMat D q u v
      (2 ≤ q → 0 < sumSqAll → sumSqAll / sumAll ≤ ((d : ℝ) - 1) / (q : ℝ) →
        (n : ℝ) * ((q : ℝ) * (d : ℝ) + 1) ≤ totalOm ∧ q * d + 1 ≤ n) ∧
      (3 ≤ q → 0 < sumSqOff →
        sumSqOff / sumOff ≤ (sumOff / ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) * ((d : ℝ) - 1) / ((q : ℝ) - 2) →
        (n : ℝ) * ((q : ℝ) * (d : ℝ) + 1) ≤ totalOm ∧ q * d + 1 ≤ n))) ∧
    -- (7) Heterogeneous substitution, duality and one simultaneous obstruction.
    ((∀ {m q : ℕ} {s : Fin m → ℕ} (G : OrientedDigraph m) (H : ∀ i, OrientedDigraph (s i)),
        (∀ i, 0 < s i) → ((¬ (lexSubstDigraph G H).hasDirectedCycleLe q) ↔
          (¬ G.hasDirectedCycleLe q) ∧ ∀ i, ¬ (H i).hasDirectedCycleLe q)) ∧
     (∀ {m q : ℕ} {s : Fin m → ℕ} (G : OrientedDigraph m) (H : ∀ i, OrientedDigraph (s i)),
        WeightedBinaryCH q G → (∀ i, WeightedBinaryCH q (H i)) →
          WeightedBinaryCH q (lexSubstDigraph G H)) ∧
     (∀ {n q : ℕ} (D : OrientedDigraph n), WeightedBinaryCH q D ↔ HasCHDualCert q D) ∧
     (∀ {q : ℕ}, 2 ≤ q →
        (LiteralAllQCH q ↔ ∀ n, 0 < n → ∀ D : OrientedDigraph n,
          ¬ D.hasDirectedCycleLe q → WeightedBinaryCH q D) ∧
        (LiteralAllQCH q ↔ TightTwinFree q) ∧
        (LiteralAllQCH q ↔ ∀ (n d : ℕ), 0 < d → n = q * d + 1 →
          ∀ D : OrientedDigraph n, DATGStrong D → ¬ D.hasDirectedCycleLe q →
            D.Outregular d → ¬ HasOpenOutTwin D) ∧
        (¬ LiteralAllQCH q → ∃ (n : ℕ) (D : OrientedDigraph n), MinimalBinaryFailure q D ∧
          DATGStrong D ∧ BinaryPrime D ∧
          (∀ d, ¬ D.Outregular d) ∧ (∀ d, ¬ (binaryReverse D).Outregular d) ∧
          ¬ HasOutDomination D ∧ ¬ HasOutDomination (binaryReverse D) ∧
          ∃ x y, PositiveBinaryEqualizer q D x ∧ PositiveBinaryEqualizer q (binaryReverse D) y ∧
            (∑ i, x i) = ∑ i, y i ∧ (∑ i, x i) < 1))) ∧
    -- (8) Root transport, fractional row packings and movable diagonals.
    ((∀ {n q : ℕ} {D : OrientedDigraph n} (r : Fin n),
        (∀ i, ∃ L, PositiveRootIntertwiner D r i L) → ¬ D.hasDirectedCycleLe q →
        q * D.outDeg r + 1 ≤ n ∧ HasCHDualCert q D ∧ WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {T : Matrix (Fin n) (Fin n) ℝ},
        0 < n → FractionalRowPacking q D T → WeightedBinaryCH q D) ∧
     (∀ {m n q : ℕ} {D : OrientedDigraph n} {R : Finset (Fin m)} {P : Matrix R R ℝ}
        {cell : Fin n → Fin m} {ε : ℝ} {u : R → Fin n → ℝ} {B : Matrix R (Fin m) ℝ},
        MovableDiagCert q D cell R u B P ε 1 → HasCHDualCert q D ∧ WeightedBinaryCH q D)) ∧
    -- (9) Directed cochains, passage, first returns, voltage covers and free inputs.
    ((∀ {n q : ℕ} (D : OrientedDigraph n), 0 < n → 2 ≤ q → ¬ D.hasDirectedCycleLe q →
        (∀ {α}, PositiveShortcutCochain q D α → WeightedBinCH q D) ∧
        (∀ {α}, HasSuperadditiveArcField q D α → WeightedBinCH q D) ∧
        ((∀ e, ¬ Relation.TransGen (allArcPrecedence q D) e e) → WeightedBinCH q D) ∧
        (UniqueLocalGeodesics q D → WeightedBinCH q D)) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n}, 0 < n → ¬ D.hasDirectedCycleLe q →
        HasForcedGeodesicPassage D → WeightedBinCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {p : Fin n → ℝ}, (∀ i, 0 ≤ p i) →
        (∑ i, p i) = 1 → (∀ r, RootedFirstReturnPacking q D p r) → WeightedBinaryCH q D) ∧
     (∀ {V Γ : Type} [Fintype V] [Group Γ] [Fintype Γ] {n q : ℕ}, 0 < n →
        ∀ D : OrientedDigraph n, ¬ D.hasDirectedCycleLe q → ¬ IsCyclic Γ →
        ∀ (G : V → V → Prop) (α : V → V → Γ) (e : V × Γ ≃ Fin n),
          (∀ x y, D.adj (e x) (e y) = true ↔ voltageLift G Γ α x y) → WeightedBinCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n}, 2 ≤ q →
        HasFreeInputEntropyGap q D → WeightedBinCH q D)) ∧
    -- (10) Circular nerves, double covers, positive turns and period repair.
    ((∀ {n q : ℕ} {D : OrientedDigraph n}, 0 < n → ¬ D.hasDirectedCycleLe q →
        CircularSuccessorNerve D → BinaryWeightedCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n}, 2 ≤ q → ¬ D.hasDirectedCycleLe q →
        ∀ (r : Fin n) (a : Fin n → ℕ),
          (∀ x ∈ rootedTraceCenters q D r, 2 ≤ ∑ y ∈ D.outNbrs x, a y) → 2 * q ≤ ∑ y, a y) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n}, 0 < n → 2 ≤ q → ¬ D.hasDirectedCycleLe q →
        (∀ r, TwoMaximalTracesAt q D r) → BinaryWeightedCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {φ : Fin n → ℝ}, 0 < n → 2 ≤ q →
        ¬ D.hasDirectedCycleLe q → PositiveSmallTurn q D φ → BinaryWeightedCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {π : Fin n → ℝ}, IsDATGPeriod D π →
        ∀ (r : Fin n → ℝ) {C : ℝ}, 0 < C → (∀ i, 0 ≤ r i ∧ r i ≤ π i) →
        (∑ i, r i) ≤ (∑ i, π i) - C →
        (∀ v, max 0 ((1 + (q : ℝ) * D.outDeg v) * π v - C) ≤ q * ∑ i ∈ D.inNbrs v, r i) →
        BinaryWeightedCH q D)) :=
  ⟨⟨fun hk D hfree hvt hdeg v => vertexTransitive_qfree_allK_integral_packing_and_pbK hk D hfree hvt hdeg v,
    fun hn hq D hfree hvt hdeg => vertexTransitive_qfree_allQ_CH hn hq D hfree hvt hdeg,
    fun hn hq D hsc hfree hvt hdeg => fun hβ => vertexTransitive_allQ_gibbsPerron_closure hn hq D hsc hfree hvt hdeg hβ,
    fun D hreg hvt hPrim => primeOrder_or_primitive_vt_escapingHall_renyiInfty D hreg hvt hPrim⟩,
   ⟨fun hq S hfree h1 hanti hsc => fun hβ => sinkhorn_nonabelian_cayley_all_beta hq S hfree h1 hanti hsc hβ,
    fun hn hq D hsc hfree hdeg => fun hβ => deltaOutGe2_allQ_gibbsPerron_closure hn hq D hsc hfree hdeg hβ,
    fun hn hq hd hp0 hp1 D hsc hfree par h0 h1 hle hcnt hodd heven =>
      doublyReg_k1_cyclicBlowup_explicitQ_allQ_allBeta hn hq hd hp0 hp1 D hsc hfree par h0 h1 hle hcnt hodd heven,
    fun hq hk hL => linearRamp_masterQ_shiftedHole_cyclicBlowup_allQ hq hk hL⟩,
   ⟨fun hn hd D hsc hO hI => strongConn_ge_d_sub_two_exists_revHamidouneConn_ge_d hn hd D hsc hO hI,
    fun hn hk D hfree hsc hO hI => stronglyConnected_minDeg3_allK_integral_packing_pbK_and_chQ hn hk D hfree hsc hO hI,
    fun hn hk D hfree hreg => threeRegular_qfreeK_unweighted_pbK hn hk D hfree hreg,
    fun hq hm D proj hsurj hcross hblock => not_ssg_of_cyclicBlockBlowup_allQ hq hm D proj hsurj hcross hblock⟩,
   ⟨fun hn hq D hfree hreg => fourRegular_allQ_CH_unconditional hn hq D hfree hreg,
    fun hn D hfree hreg => fourRegular_qfree2_hallPred hn D hfree hreg,
    fourRegular_qfree3_unweighted_pb3_and_ch4.1,
    fourRegular_qfree4_unweighted_pb4_and_ch5.1,
    fourRegular_qfree5_pb5_and_ch6.1⟩,
   ⟨fun hm H f hf r hr => activeHost_allR_condensation_commutation hm H f hf r hr,
    fun hq => ⟨(hostTower_exact_beta_le_2q_sub_one_analytic hq).2,
      let ⟨Ostar, _, hcard, _, _, _, _, _, _, _, _, hbeta⟩ := hostTower_depth2q_singleOrbit_shatter_allQ hq
      ⟨Ostar, hcard, hbeta⟩⟩,
    fun hq m => hostTower_odd_no_selfDual_orbit hq m,
    bhg_unconditional_multi_class_closures.2.2.1⟩,
   ⟨fun hq => let h := masterDNN_allQ_rank1_Fq_closure hq; ⟨h.1, h.2.2.2⟩,
    fun hq H hHmin s hs F p hp_nn hp_sum hp_ch =>
      masterDNN_lexicographicSubstitutionInvariance hq H hHmin s hs F p hp_nn hp_sum hp_ch,
    fun hq H σm σp hσm hσp hP_inj hP_noColl hAntiHit hArcBack =>
      masterQ_allQ_highGirth_pureLinear hq H σm σp hσm hσp hP_inj hP_noColl hAntiHit hArcBack,
    fun hn hd D hreg => let h := doublyReg_rms_offArc_twin_tt hn hd D hreg; ⟨h.2.2.1, h.2.2.2.2⟩⟩,
   ⟨fun G H hs => lexSubstDigraph_qfree_iff G H hs,
    fun G H hg hh => lexSubstDigraph_weightedBinaryCH G H hg hh,
    fun D => weightedBinaryCH_iff_hasCHDualCert (D := D),
    fun hq => ⟨literalAllQCH_iff_weightedBinaryCH hq, literalAllQCH_iff_tightTwinFree hq,
      literalAllQCH_iff_tightOpenOutTwinFree hq, simultaneousMinimalBinaryFailure hq⟩⟩,
   ⟨fun r h hf => positiveRootIntertwiners_weightedCH r h hf,
    fun hn ht => fractionalPacking_weightedBinaryCH hn ht,
    fun h => movableDiag_weightedBinaryCH h⟩,
   ⟨fun _ hn hq hf => ⟨fun ha => shortcutCochain_weightedBinCH hn hq hf ha,
      fun ha => superadditive_weightedBinCH hn hq hf ha,
      fun ha => acyclicPrecedence_weightedBinCH hn hq hf ha,
      fun hg => uniqueLocalGeodesics_weightedBinCH hn hq hg hf⟩,
    fun hn hf hp => forcedGeodesicPassage_implies_weightedCH hn hf hp,
    fun hp hm h => rootedFirstReturnPacking_weightedCH hp hm h,
    fun hn D hf hΓ G α e he => noncyclicVoltageCover_implies_weightedCH hn D hf hΓ G α e he,
    fun hq h => channelEntropy_implies_weightedCH hq h⟩,
   ⟨fun hn hf hc => circularNerve_implies_weightedCH hn hf hc,
    fun hq hf r a h => rootedTrace_tau_two hq hf r a h,
    fun hn hq hf ht => twoMaximalTraces_implies_weightedCH hn hq hf ht,
    fun hn hq hf ht => positiveSmallTurn_implies_weightedCH hn hq hf ht,
    by
      intro n q D π hπ r C hc hr hm hpay
      exact periodRepair_implies_weightedCH hπ r (C := C) hc hr hm hpay⟩⟩

/-- **Master Unconditional `CH(3)` & `CH(4)` Showcase (100% PROVED):**
    Bundles the strongest unconditional `CH(3)` and `CH(4)` records proved across the
    59-module DATG library:
    1. **Unrestricted Non-Eulerian `CH(4)` & Odd-`q` `UNIF-TWIN-3` / `SYM-QF3-HUB-ID` Closures:**
       ALL `δ⁺ ≤ 5` `CH(4)`, ALL `d ≥ 5` regular-hub & irregular-hub (`θ_v ≤ (7d-3)/(12d)`) `CH(4)`,
       7-line `(N2-MAJ)` ALL-`d`/ALL-`r` `TT ⊔ K`, 5-line Caro–Wei all-overlap `H_2`-independent
       multi-hub `CH(4)`, 6-line `UNIF-PLUS-3` Mantel-variance & 5-line `UNIF-4-on-QF3` `Q_4`/variance
       laws, 10-line Gap-I-free ALL-`θ_v ∈ [0,1]` `SYM-QF3-HUB-ID` irregular 4-cycle hub closure,
       & unrestricted TT-free `CH(3)` & `CH(4)`.
    2. **Frontier III All-`n` Tournament Closures:**
       ALL Finite Cayley Tournaments (Abelian & Non-Abelian, ZERO Feit–Thompson!), ALL Regular
       `n ≤ 9` Tournaments, `L¹`-Deviation / `tr(S⁴)` Spectral Regular Closure, Dual All-`k` Exact
       Closure of `T_{3k+2}^{noD}`, **ALL 1-Triangle Flips `T_{2r+1}^{(a,b,c)}` (`∀ r ≥ 1`)**,
       AND **Closed-Form `Tilted-Birkhoff-Cob` (`β = 1`) Closures of `T_{2r+1}^{(2,r-1,r)}` &
       `T_{2r+1}^{(3,r-1,r-1)}`**!
    3. **Full `PE` (`Conj Slot7-C1` + Cycles + TT-Free + Cyclic `C_4[B]` Towers) & Full `3.0000`
       Beyond-`TT-Free` `QFree(3)` Closures:**
       **15-line Unconditional `Conj Slot7-C1` & Full `PE` on ALL weighted cycles `C_L` (`L ≥ 3`),
       ALL weighted `TT-free` digraphs, & ALL dense-TT cyclic `C_4[B_0..B_3]` towers**,
       **Zero-Calculus Full `3.0000` `LiteralCH3` for locally `TT-free` `I_D, O_D`**,
       **SC `d`-regular `QFree(3)` with `κ ≥ d - 2` at Rényi-`∞`**,
       **Unconditional `H(π) ≥ log(3δ⁺ + 1)` on ALL `H[TT_{s_a}]` blowups**,
       Golden-Square / Acyclic-`O_D` / `√5 + log φ` / Motzkin–Straus `5/2 + 1/(2k)`, & Heterogeneous
       Substitution Closure of Uniform-Time Shannon `(2.1)` & All-`k` `PB(k)`.
    4. **Continuous Exact-`ℚ` Bernstein All-`d` Strong (`0.6404d`/`0.6149d`/`0.5694d`) & Weak
       (`0.8165d`/`0.7977d`) Cut Jumps, 3-Line `ℓ_2`/RMS TT-Defect Concavity**,
       `5`-regular `QFree(2)` `HallPred`, & `6`-regular `CH(4)` (`n ≥ 25`).
    5. **Doubly `d`-regular `CH(4)` world record** (`< 0.271535(n - 1)` sharp & `< 0.271548(n - 1)`
       clean), plus **Weighted-Eulerian `CH(4)` `< 28 / 25`**.
    6. **`CH(3)` Master Frontier (`a ≥ (9 - √33) / 8 ≈ 0.342702`)** & minimal weighted
       equalizer gap ceiling **`δ < 0.0023880349`**. -/
theorem DATG_MasterUnconditional_CH3_and_CH4 :
    -- (1) Unrestricted non-Eulerian `CH(4)` (`δ⁺ ≤ 5` & all-`d ≥ 5` regular-hub) + TT-free `CH(3)`/`CH(4)`
    ((∀ {n d : ℕ}, 0 < n → d ≤ 5 → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      (∀ v : Fin n, d ≤ (D.outNbrs v).card) → 4 * d + 1 ≤ n) ∧
     (∀ {n d : ℕ}, 0 < n → 5 ≤ d → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      (∀ v : Fin n, (D.outNbrs v).card = d) →
      let Vminus : Finset (Fin n) := Finset.univ.filter fun v => (D.kOutBall 2 v).card < 2 * d
      let rDef (v : Fin n) : ℕ := 2 * d - (D.kOutBall 2 v).card
      let Zset (v : Fin n) : Finset (Fin n) := D.kOutBall 2 v \ D.outNbrs v
      let Hubs : Finset (Finset (Fin n)) := Vminus.image D.outNbrs
      (∀ v ∈ Vminus,
        (∀ w ∈ D.outNbrs v, (D.outNbrs w ∩ D.outNbrs v).card = rDef v) ∧
        (∀ w ∈ D.outNbrs v, D.outNbrs w \ D.outNbrs v = Zset v) ∧
        (∀ a ∈ D.outNbrs v, ∀ b ∈ D.outNbrs v,
          ∃ t : ℕ, ∃ p : Fin (t + 1) → Fin n, p 0 = a ∧ p (Fin.last t) = b ∧
            (∀ i, p i ∈ D.outNbrs v) ∧ (∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true))) →
      ((∀ v ∈ Vminus, ∀ w ∈ D.outNbrs v,
          D.outNbrs w ∩ D.outNbrs v =
            (D.outNbrs w).filter fun x => d - rDef v ≤ (D.outNbrs x ∩ D.outNbrs w).card) ∧
       (∀ C1 ∈ Hubs, ∀ C2 ∈ Hubs, C1 ≠ C2 → Disjoint C1 C2)) ∧
      ((∀ v ∈ Vminus, ∃ zstar ∈ Zset v, ∀ z ∈ Zset v, D.adj zstar z = false) →
        (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j ∧
        4 * d + 1 ≤ n) ∧
      ((∀ v ∈ Vminus,
          4 * rDef v + 1 ≤ d ∧ 2 * d ≤ 9 * rDef v + 1 ∧
          (∃ zstar ∈ Zset v, 4 * (D.outNbrs zstar ∩ Zset v).card + 1 ≤ (Zset v).card) ∧
          (∀ w ∈ D.outNbrs v, rDef v ≤ ((D.kOutBall 2 w \ D.outNbrs w) ∩ D.outNbrs v).card)) →
        (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j ∧
        4 * d + 1 ≤ n)) ∧
     (∀ {n d : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      IsTTFree D → (∀ v : Fin n, d ≤ D.outDeg v) → 3 * d + 1 ≤ n) ∧
     (∀ {n d : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      IsTTFree D → (∀ v : Fin n, d ≤ D.outDeg v) → 4 * d + 1 ≤ n) ∧
     (∀ {n d : ℕ}, 5 ≤ d → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      (∀ u : Fin n, (D.outNbrs u).card = d) → ∀ (v : Fin n),
      let Cv : Finset (Fin n) := D.outNbrs v
      let Zv : Finset (Fin n) := D.kOutBall 2 v \ Cv
      let eCv : ℕ := ∑ x ∈ Cv, (D.outNbrs x ∩ Cv).card
      (∀ x ∈ Cv, Zv ⊆ D.kOutBall 2 x) →
      (∀ U : Finset (Fin n), U ⊆ Zv → U.Nonempty → ∃ z ∈ U, 4 * (D.outNbrs z ∩ U).card + 1 ≤ U.card) →
      ∀ rv : ℕ, 1 ≤ rv → 4 * rv + 1 ≤ d → Zv.card = d - rv →
        24 * eCv ≤ (d - 1) * (7 * d - 3) → ((rv * (rv + 1) : ℕ) : ℝ) ≤ hubPhi4 D d Cv) ∧
     (∀ {n d : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      (∀ u ∈ Finset.univ.filter fun v : Fin n => (D.kOutBall 2 v).card < 2 * d,
        ∀ w ∈ Finset.univ.filter fun v : Fin n => (D.kOutBall 2 v).card < 2 * d, w ∉ D.kOutBall 2 u) →
      let Vminus : Finset (Fin n) := Finset.univ.filter fun v => (D.kOutBall 2 v).card < 2 * d
      let rv (v : Fin n) : ℕ := 2 * d - (D.kOutBall 2 v).card
      (∀ v ∈ Vminus, ((rv v * (rv v + 1) : ℕ) : ℝ) ≤ hubPhi4 D d (D.outNbrs v)) →
      (((4 * d + 1) * n : ℕ) : ℝ) ≤ ∑ x : Fin n, ∑ y : Fin n, omegaTwin D 4 x y ∧ 4 * d + 1 ≤ n) ∧
     (∀ {n d : ℕ}, 0 < n → 1 ≤ d → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      (∀ v : Fin n, (D.outNbrs v).card = d) →
      let T3 : ℝ := (transTriCount D : ℝ)
      let Vin : ℝ := ∑ v : Fin n, (((D.inNbrs v).card : ℝ) - (d : ℝ)) ^ 2
      let omP : ℝ := ∑ i : Fin n, ∑ j : Fin n, omegaPlus D 3 i j
      (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * T3 / (d : ℝ) ≤ omP ∧
      (transTriCount D = 0 → (4 * (d : ℝ)) + Vin / ((n : ℝ) * (d : ℝ)) ≤ (n : ℝ))) ∧
     (∀ {n d : ℕ}, 0 < n → 1 ≤ d → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      (∀ v : Fin n, (D.outNbrs v).card = d) →
      let Vin : ℝ := ∑ v : Fin n, (((D.inNbrs v).card : ℝ) - (d : ℝ)) ^ 2
      let Q4 : ℝ := (q4OppPairCount D : ℝ)
      let om4 : ℝ := ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j
      (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) + Vin / (d : ℝ) - Q4 ≤ om4 ∧
      (¬D.hasDirectedCycleLe 4 → (((3 * d + 2) * n : ℕ) : ℝ) + Vin / (d : ℝ) ≤ om4 ∧ 3 * d + 2 ≤ n)) ∧
     (∀ {n d : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      (∀ u : Fin n, (D.outNbrs u).card = d) →
      ∀ (v : Fin n) (rv : ℕ), 1 ≤ rv → 3 * rv + 1 ≤ d →
      let Cv : Finset (Fin n) := D.outNbrs v
      let Zv : Finset (Fin n) := D.kOutBall 2 v \ Cv
      Zv.card = d - rv →
      (∀ x ∈ Cv, Zv ⊆ D.kOutBall 2 x) →
      (∀ z ∈ Zv, ∀ x ∈ Cv, D.adj z x = false) →
      (∀ x ∈ Cv, Disjoint ((D.kOutBall 2 x \ D.outNbrs x) ∩ (D.kInBall 2 x \ D.inNbrs x)) Zv) →
      (∀ U : Finset (Fin n), U ⊆ Zv → U.Nonempty → ∃ z ∈ U, 3 * (D.outNbrs z ∩ U).card + 1 ≤ U.card) →
      (∀ x ∈ Cv, ∃ y ∈ D.outNbrs x ∩ Cv, 3 * (D.outNbrs y ∩ (D.outNbrs x ∩ Cv)).card + 1 ≤ (D.outNbrs x ∩ Cv).card) →
      ((rv : ℝ) + 1) ^ 2 / 4 < symQF3HubPhi D d Cv)) ∧
    -- (2) Cayley & regular `n ≤ 9` tournaments, `L¹`/`tr(S⁴)` spectral regular closure, & dual all-`k` `T_{3k+2}^{noD}`
    ((∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] (S : Finset G), IsMulTournamentConnSet S →
      (∃ π : Equiv.Perm { s : G // s ∈ S }, ∀ s : { s : G // s ∈ S }, (s.1 * (π s).1)⁻¹ ∈ S) ∧
      (∀ A : G → G → ℝ,
        (∀ x y z : G, x⁻¹ * y ∈ S → y⁻¹ * z ∈ S → z⁻¹ * x ∈ S → A x y + A y z ≤ 1) →
        ∑ x : G, ∑ s ∈ S, A x (x * s) ≤ ((Fintype.card G * (Fintype.card G - 1) : ℕ) : ℝ) / 4)) ∧
     (∀ {n r : ℕ} (T : OrientedDigraph n), IsTournament T → T.DoublyRegular r → n = 2 * r + 1 → n ≤ 9 →
      (∀ v : Fin n, ∃ π : { x : Fin n // x ∈ T.inNbrs v } ≃ { y : Fin n // y ∈ T.outNbrs v },
        ∀ x, T.adj (π x).1 x.1 = true) ∧
      (∀ A : Fin n → Fin n → ℝ,
        (∀ u v w, T.adj u v = true → T.adj v w = true → T.adj w u = true → A u v + A v w ≤ 1) →
        ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) ≤
          ((n * (n - 1) : ℕ) : ℝ) / 4)) ∧
     (∀ {n r : ℕ} (T : OrientedDigraph n), IsTournament T → T.DoublyRegular r → n = 2 * r + 1 → 1 ≤ r →
      let c3bar : ℝ := ((r + 1 : ℕ) : ℝ) / 2
      let mR : ℝ := ((n * (n - 1) : ℕ) : ℝ) / 2
      (∀ c3min : ℕ, 1 ≤ c3min → (∀ u v, T.adj u v = true → c3min ≤ tournamentC3Count T u v) →
        n + 1 ≤ 6 * c3min →
        let w : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 2 / (3 * (c3min : ℝ)) else 0
        IsTiltedRowColBalanced T (2 * (r : ℝ) / (3 * (c3min : ℝ))) (fun _ => 0) w ∧
        (∀ u v, 0 ≤ w u v) ∧
        (∀ u v, T.adj u v = true → 2 ≤ cyclicCoboundaryLaplacian T w u v) ∧
        cyclicCoboundaryDualVal T w (fun _ => 0) ≤ mR) ∧
      (let wUnif : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 4 / (3 * ((r + 1 : ℕ) : ℝ)) else 0
       IsTiltedRowColBalanced T (4 * (r : ℝ) / (3 * ((r + 1 : ℕ) : ℝ))) (fun _ => 0) wUnif ∧
       (∀ u v, 0 ≤ wUnif u v) ∧
       cyclicCoboundaryDualVal T wUnif (fun _ => 0) =
         (2 / 3 : ℝ) * mR + (1 / c3bar) * (∑ u : Fin n, ∑ v : Fin n,
           if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ∧
       ((∑ u : Fin n, ∑ v : Fin n,
           if T.adj u v = true then |(tournamentC3Count T u v : ℝ) - c3bar| else 0) ≤ (1 / 3 : ℝ) * c3bar * mR →
         cyclicCoboundaryDualVal T wUnif (fun _ => 0) ≤ mR)) ∧
      (let S := skewAdjMat T
       32 * (∑ u : Fin n, ∑ v : Fin n,
           if T.adj u v = true then ((tournamentC3Count T u v : ℝ) - c3bar) ^ 2 else 0) =
         Matrix.trace (S ^ 4) - (n : ℝ) ^ 2 * ((n : ℝ) - 1) ∧
       (Matrix.trace (S ^ 4) ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + ((n : ℝ) + 1) ^ 2 / 9) →
         let wUnif : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 4 / (3 * ((r + 1 : ℕ) : ℝ)) else 0
         cyclicCoboundaryDualVal T wUnif (fun _ => 0) ≤ mR))) ∧
     (∀ m : ℕ,
      let T := t3k2NoD m
      let k : ℕ := 2 * m + 3
      let n : ℕ := 6 * m + 11
      ((∃ y : ArcPair T → ArcPair T → ℝ,
        (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
        (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧
        (∀ e, ∑ f : ArcPair T, y e f = 1)) ∧
       (∀ A : Fin n → Fin n → ℝ,
        (∀ u v w : Fin n, T.adj u v = true → T.adj v w = true → T.adj w u = true → A u v + A v w ≤ 1) →
        ∑ u : Fin n, ∑ v : Fin n, (if T.adj u v = true then A u v else 0) ≤ ((n * (n - 1) : ℕ) : ℝ) / 4)) ∧
      (let wUnif : Fin n → Fin n → ℝ := fun u v => if T.adj u v = true then 2 / (3 * (k : ℝ)) else 0
       (∀ u v, 0 ≤ wUnif u v) ∧
       cyclicCoboundaryDualVal T wUnif (fun _ => 0) =
         ((n * (n - 1) : ℕ) : ℝ) / 2 - ((m + 1 : ℕ) : ℝ) / (k : ℝ) ∧
       cyclicCoboundaryDualVal T wUnif (fun _ => 0) < ((n * (n - 1) : ℕ) : ℝ) / 2)) ∧
     (∀ (r : ℕ) (u0 u1 u2 : Fin (2 * r + 1))
      (h01 : (rotTournament r).adj u0 u1 = true)
      (h12 : (rotTournament r).adj u1 u2 = true)
      (h20 : (rotTournament r).adj u2 u0 = true),
      let T := flipDir3Cycle (rotTournament r) u0 u1 u2 h01 h12 h20
      (∀ v : Fin (2 * r + 1), ∃ Mv : Fin (2 * r + 1) → Fin (2 * r + 1),
        (∀ x ∈ T.inNbrs v, Mv x ∈ T.outNbrs v ∧ T.adj (Mv x) x = true) ∧
        Set.InjOn Mv (T.inNbrs v) ∧
        (∀ y ∈ T.outNbrs v, ∃ x ∈ T.inNbrs v, Mv x = y)) ∧
      (∃ y : ArcPair T → ArcPair T → ℝ,
        (∀ e f, 0 ≤ y e f) ∧ (∀ e f, y e f = y f e) ∧
        (∀ e f, ¬pairwiseC3Adj T e f → y e f = 0) ∧
        (∀ e : ArcPair T, ∑ f : ArcPair T, y e f = 1))) ∧
     (∀ (r : ℕ) (hr : 3 ≤ r),
      let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩
      let v2 : Fin n := ⟨2, by omega⟩
      let vr1 : Fin n := ⟨r + 1, by omega⟩
      have h02 : (rotTournament r).adj v0 v2 = true := by
        simp only [rotTournament, decide_eq_true_eq, v0, v2]
        rw [show 2 + (2 * r + 1) - 0 = 2 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have h2r1 : (rotTournament r).adj v2 vr1 = true := by
        simp only [rotTournament, decide_eq_true_eq, v2, vr1]
        rw [show r + 1 + (2 * r + 1) - 2 = (r - 1) + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hr10 : (rotTournament r).adj vr1 v0 = true := by
        simp only [rotTournament, decide_eq_true_eq, vr1, v0]
        rw [show 0 + (2 * r + 1) - (r + 1) = r by omega, Nat.mod_eq_of_lt (by omega)]; omega
      let T := flipDir3Cycle (rotTournament r) v0 v2 vr1 h02 h2r1 hr10
      ∃ w : Fin n → Fin n → ℝ,
        IsBirkhoffTournamentFlow T w ∧
        cyclicCoboundaryDualVal T w (fun _ => 0) = ((n * (n - 1) : ℕ) : ℝ) / 2) ∧
     (∀ (r : ℕ) (hr : 4 ≤ r),
      let n := 2 * r + 1
      let v0 : Fin n := ⟨0, by omega⟩
      let v3 : Fin n := ⟨3, by omega⟩
      let vr2 : Fin n := ⟨r + 2, by omega⟩
      have h03 : (rotTournament r).adj v0 v3 = true := by
        simp only [rotTournament, decide_eq_true_eq, v0, v3]
        rw [show 3 + (2 * r + 1) - 0 = 3 + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have h3r2 : (rotTournament r).adj v3 vr2 = true := by
        simp only [rotTournament, decide_eq_true_eq, v3, vr2]
        rw [show r + 2 + (2 * r + 1) - 3 = (r - 1) + (2 * r + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hr20 : (rotTournament r).adj vr2 v0 = true := by
        simp only [rotTournament, decide_eq_true_eq, vr2, v0]
        rw [show 0 + (2 * r + 1) - (r + 2) = r - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
      let T := flipDir3Cycle (rotTournament r) v0 v3 vr2 h03 h3r2 hr20
      ∃ (w : Fin n → Fin n → ℝ) (θ : Fin n → ℝ),
        (∀ x y, 0 ≤ w x y) ∧ (∀ x, -1 ≤ θ x ∧ θ x ≤ 1) ∧
        IsTiltedRowColBalanced T 1 θ w ∧
        cyclicCoboundaryDualVal T w θ ≤ ((n * (n - 1) : ℕ) : ℝ) / 2)) ∧
    -- (3) Golden-Square / Acyclic-`O_D` / `√5+log φ` / Motzkin–Straus `5/2+1/(2k)`, hetero subst, & weighted `C_5` Full `PE`
    (((∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
        ∀ (w : Fin n → ℝ), (∀ u, 0 < w u) → ∀ (d : ℝ), 0 < d →
        (∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v) →
        ∃ v₀ : Fin n, w v₀ + ((3 + Real.sqrt 5) / 2) * d < ∑ u, w u) ∧
      (∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
        ∀ (w : Fin n → ℝ), (∀ u, 0 ≤ w u) → ∀ (d : ℝ) (v z₀ : Fin n),
        d ≤ ∑ u ∈ D.outNbrs v, w u → d ≤ ∑ u ∈ D.inNbrs v, w u → d ≤ ∑ u ∈ D.outNbrs z₀, w u →
        z₀ ∈ D.outNbrs v → (∀ z' ∈ D.outNbrs v, D.adj z₀ z' = false) →
        w v + 3 * d ≤ ∑ u, w u) ∧
      (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
        ∀ (w ψ : Fin n → ℝ), (∀ u, 0 < w u) → (∀ u, 0 < ψ u) →
        (∀ v, (∑ u ∈ D.outNbrs v, w u) * ψ v = ∑ u ∈ D.inNbrs v, w u * ψ u) →
        ∀ (d : ℝ), 0 < d → (∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v) →
        ∀ (vstar : Fin n), (∀ u, ψ u ≤ ψ vstar) →
        (∃ ord : Fin n → ℕ, ∀ x ∈ D.inNbrs vstar, ∀ y ∈ D.inNbrs vstar, D.adj x y = true → ord x < ord y) →
        w vstar + (Real.sqrt 5 + Real.log ((1 + Real.sqrt 5) / 2)) * d ≤ ∑ u, w u) ∧
      (∀ {n k : ℕ}, 0 < n → 1 ≤ k → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
        ∀ (w ψ : Fin n → ℝ), (∀ u, 0 < w u) → (∀ u, 0 < ψ u) →
        (∀ v, (∑ u ∈ D.outNbrs v, w u) * ψ v = ∑ u ∈ D.inNbrs v, w u * ψ u) →
        ∀ (d : ℝ), 0 < d → (∀ u, d ≤ ∑ v ∈ D.outNbrs u, w v) →
        ∀ (vstar : Fin n), (∀ u, ψ u ≤ ψ vstar) →
        (∀ S : Finset (Fin n), S ⊆ D.inNbrs vstar →
          (∀ x ∈ S, ∀ y ∈ S, x ≠ y → D.adj x y = true ∨ D.adj y x = true) → S.card ≤ k) →
        w vstar + (5 / 2 + 1 / (2 * (k : ℝ))) * d ≤ ∑ u, w u)) ∧
     (∀ {n m k : ℕ}, 1 ≤ k → ∀ (D : OrientedDigraph n) (H : OrientedDigraph m) (proj : Fin n → Fin m),
      IsHeteroSubstitution D H proj → ¬H.hasDirectedCycleLe k →
      ∀ (w : Fin n → ℝ), (∀ u, 0 < w u) →
      let fiber (a : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
      let W (a : Fin m) : ℝ := ∑ u ∈ fiber a, w u
      let wF (a : Fin m) : Fin (fiber a).card → ℝ := fun i => w ((fiber a).equivFin.symm i).1
      ((HasWeightedShannon21 H k W ∧ ∀ a : Fin m, HasWeightedShannon21 (fiberDigraph D proj a) k (wF a)) →
        HasWeightedShannon21 D k w) ∧
      ((HasWeightedPBK H k W ∧ ∀ a : Fin m, HasWeightedPBK (fiberDigraph D proj a) k (wF a)) →
        HasWeightedPBK D k w)) ∧
     (∀ (w : Fin 5 → ℝ), (∀ i, 0 ≤ w i) → ParabolicEnvelopeHolds c5Digraph w) ∧
     (∀ {n : ℕ} (D : OrientedDigraph n),
      (∀ x u v : Fin n, D.adj x u = true → D.adj u v = true → D.adj x v = false) →
      ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → ParabolicEnvelopeHolds D w) ∧
     (∀ (L : ℕ) (hL : 3 ≤ L) (w : Fin L → ℝ), (∀ i, 0 ≤ w i) →
      ParabolicEnvelopeHolds (dirCycleDigraph L hL) w) ∧
     (∀ {n : ℕ} (D : OrientedDigraph n) (proj : Fin n → Fin 4),
      IsHeteroSubstitution D c4CycleDigraph proj →
      (∀ a : Fin 4, (fiberDigraph D proj a).IsTransitive) →
      (∀ a : Fin 4, StrongQuadSionPE (fiberDigraph D proj a) ∧ StrongQuadSionPE (fiberDigraph D proj a).rev) →
      ∀ (w : Fin n → ℝ), (∀ u, 0 ≤ w u) → ParabolicEnvelopeHolds D w) ∧
     (∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      ∀ (w : Fin n → ℝ), (∀ u, 0 < w u) → ∀ {d : ℝ}, 0 < d → (∀ u, d ≤ wOutDeg D w u) →
      ∀ (π : Fin n → ℝ), (∀ u, 0 < π u) →
      (∀ v : Fin n, ∑ u : Fin n, (if D.adj u v = true then π u * w v / wOutDeg D w u else 0) = π v) →
      ∀ (vstar : Fin n),
      (∀ u : Fin n, π u / (w u * wOutDeg D w u) ≤ π vstar / (w vstar * wOutDeg D w vstar)) →
      (∀ a ∈ D.inNbrs vstar, ∀ b ∈ D.inNbrs vstar, ∀ c ∈ D.inNbrs vstar,
        D.adj a b = true → D.adj b c = true → D.adj a c = false) →
      (∀ a ∈ D.outNbrs vstar, ∀ b ∈ D.outNbrs vstar, ∀ c ∈ D.outNbrs vstar,
        D.adj a b = true → D.adj b c = true → D.adj a c = false) →
      3 * d + (1 / 2 : ℝ) * w vstar ≤ ∑ u : Fin n, w u) ∧
     (∀ {n d : ℕ}, 0 < n → 1 ≤ d → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      IsStronglyConnected D → (∀ u : Fin n, D.outDeg u = d) → (∀ u : Fin n, (D.inNbrs u).card = d) →
      (∀ U : Finset (Fin n), IsStrictInFragment D U → d - 2 ≤ (inBdry D U).card) →
      (∃ v : Fin n, ∀ X ⊆ D.inNbrs v, X.card ≤ (X.biUnion D.inNbrs ∩ strictTwoInShell D v).card) ∨
      (∃ v : Fin n, ∀ X ⊆ D.rev.inNbrs v, X.card ≤ (X.biUnion D.rev.inNbrs ∩ strictTwoInShell D.rev v).card)) ∧
     (∀ {n m : ℕ}, 0 < m → ∀ (D : OrientedDigraph n) (H : OrientedDigraph m) (proj : Fin n → Fin m),
      IsHeteroSubstitution D H proj → ¬H.hasDirectedCycleLe 3 →
      (∀ a b c : Fin m, H.adj a b = true → H.adj b c = true → H.adj a c = false) →
      (∀ a : Fin m, 1 ≤ H.outDeg a) →
      (∀ a : Fin m, ∃ e : Fin (Finset.univ.filter fun u : Fin n => proj u = a).card ≃
          Fin (Finset.univ.filter fun u : Fin n => proj u = a).card,
        ∀ i j, (fiberDigraph D proj a).adj i j = decide ((e i).val < (e j).val)) →
      ∀ (f : Fin m → ℝ), (∀ a, 0 < f a) → (∑ a, f a = 1) →
      (∀ b : Fin m,
        let fiber (a : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => proj u = a
        let s_sz (a : Fin m) : ℕ := (fiber a).card
        let D_ext (a : Fin m) : ℕ := ∑ c ∈ H.outNbrs a, s_sz c
        ∑ a : Fin m, (if H.adj a b = true then f a * (s_sz b : ℝ) / (D_ext a : ℝ) else 0) = f b) →
      ∀ (δ : ℕ), 1 ≤ δ →
      (∀ a : Fin m, δ ≤ ∑ c ∈ H.outNbrs a, (Finset.univ.filter fun u : Fin n => proj u = c).card) →
      ∃ π : Fin n → ℝ, (∀ u, 0 < π u) ∧ (∑ u, π u = 1) ∧ IsStationaryFor π (rwMat D) ∧
        Real.log (3 * (δ : ℝ) + 1) ≤ shannonEntropy π)) ∧
    -- (4) Continuous Exact-`ℚ` Bernstein Strong/Weak Cut Jumps, 3-Line `ℓ_2`/RMS TT-Concavity, `5`-reg `HallPred`, & `6`-reg `CH(4)`
    ((∀ {n d s : ℕ}, 1 ≤ d → ∀ (D : OrientedDigraph n), D.DoublyRegular d →
      ∀ (X S Y : Finset (Fin n)), X.Nonempty → Y.Nonempty → S.card = s →
      Disjoint X S → Disjoint X Y → Disjoint S Y → X ∪ S ∪ Y = Finset.univ →
      (∀ y ∈ Y, ∀ x ∈ X, D.adj y x = false) →
      (¬D.hasDirectedCycleLe 3 → (s : ℝ) ≤ (6404 / 10000 : ℝ) * (d : ℝ) → 3 * d + 1 ≤ n) ∧
      (¬D.hasDirectedCycleLe 4 → (s : ℝ) ≤ (6149 / 10000 : ℝ) * (d : ℝ) → 4 * d + 1 ≤ n) ∧
      (¬D.hasDirectedCycleLe 5 → (s : ℝ) ≤ (5694 / 10000 : ℝ) * (d : ℝ) → 5 * d + 1 ≤ n) ∧
      ((∀ x ∈ X, ∀ y ∈ Y, D.adj x y = false) →
        (¬D.hasDirectedCycleLe 3 → (s : ℝ) ≤ (8165 / 10000 : ℝ) * (d : ℝ) → 3 * d + 1 ≤ n) ∧
        (¬D.hasDirectedCycleLe 4 → (s : ℝ) ≤ (7977 / 10000 : ℝ) * (d : ℝ) → 4 * d + 1 ≤ n))) ∧
     (∀ {n q d : ℕ}, 0 < n → 1 ≤ d → (q = 3 ∨ q = 4) →
      ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q → D.DoublyRegular d →
      let a2 : Fin n → Fin n → ℕ := fun i j => (Finset.univ.filter fun k : Fin n => D.adj i k = true ∧ D.adj k j = true).card
      let τTT : ℝ := (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (a2 i j : ℝ) else 0) / ((n : ℝ) * (d : ℝ) ^ 2)
      let cRMS : ℝ := (∑ i : Fin n, ∑ j : Fin n, (a2 i j : ℝ) ^ 2) / ((n : ℝ) * (d : ℝ) ^ 2)
      phiTT τTT ≤ Real.log ((d : ℝ) / cRMS) →
      ∃ QΩ : Matrix (Fin n) (Fin n) ℝ, IsRowStochastic QΩ ∧ (∀ j : Fin n, ∑ i : Fin n, QΩ i j = 1) ∧
        (∀ i j : Fin n, QΩ i j ≠ 0 → bhgMat D q i j = 1) ∧
        Real.log ((q * d + 1 : ℕ) : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, shannonEntropy (QΩ i)) ∧
     (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), D.DoublyRegular 5 →
      ∃ v : Fin n, HallPredAt D v ∧ 10 ≤ (D.kInBall 2 v).card) ∧
     (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      D.DoublyRegular 6 → 25 ≤ n)) ∧
    -- (5) Doubly `d`-regular `CH(4)` world record (sharp & clean) & Weighted-Eulerian `CH(4)` `< 28 / 25`
    ((∀ {n d : ℕ}, 2 ≤ n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      D.DoublyRegular d →
        (d : ℝ) < ((3057849 + Real.sqrt 1504609155885) / 15778698) * ((n : ℝ) - 1)) ∧
     (∀ {n d : ℕ}, 2 ≤ n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      D.DoublyRegular d →
        (d : ℝ) < ((1641 + Real.sqrt 424328) / 8442) * ((n : ℝ) - 1)) ∧
     (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ (w : Fin n → ℝ), (∀ i : Fin n, 0 ≤ w i) → (∑ i : Fin n, w i = 1) →
      (∀ i : Fin n, ∑ j ∈ D.outNbrs i, w j = ∑ j ∈ D.inNbrs i, w j) →
      4 * (∑ i : Fin n, ∑ j : Fin n, w i * D.adjMat i j * w j) ≤
        (2 * (3888 + Real.sqrt 2864451) / 9975) * (1 - ∑ i : Fin n, (w i) ^ 2))) ∧
    -- (6) `CH(3)` Master Frontier (`a ≥ (9 - √33) / 8`) & minimal equalizer `δ < 0.0023880349`
    ((∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → HasMinScore C x a → (9 - Real.sqrt 33) / 8 ≤ a → SharpCubicHolds C x a) ∧
     (∀ {n : ℕ} {D : OrientedDigraph n} {q x : Fin n → ℝ},
      MinimalWeightedCH3CE n D q →
      (∀ i : Fin n, q i + 3 * ∑ j ∈ D.outNbrs i, q j = 1) →
      (∀ i : Fin n, x i + 3 * ∑ j ∈ D.inNbrs i, x j = 1) →
      (∑ i : Fin n, q i) = (∑ i : Fin n, x i) →
      let δ : ℝ := 1 / (∑ i : Fin n, q i) - 1
      δ < 23880349 / 1000000000 ∧ (1000000000 : ℝ) / 1023880349 < ∑ i : Fin n, q i)) :=
  ⟨⟨fun hn hd5 D hfree hminOut => unrestricted_nonEulerian_CH4_delta_le_5 hn hd5 D hfree hminOut,
    fun hn hd5 D hfree hreg hhub => omegaTwin_allDelta_regularHub_ch4_closure hn hd5 D hfree hreg hhub,
    fun hn D hfree htt hdeg => ttFree_unrestricted_ch3_entropic hn D hfree htt hdeg,
    fun hn D hfree htt hdeg => ttFree_unrestricted_ch4_entropic hn D hfree htt hdeg,
    fun hd5 D hfree hreg v hFull hCH rv hrv1 h4r hZv he =>
      ((unifTwin4_inTwinCancel_and_irregHub_arcDensity hd5 D hfree hreg v).2 hFull hCH).2.2 rv hrv1 h4r hZv he,
    fun hn D hfree hH2ind hHub => (unifTwin4_caroWei_allOverlap_H2Indep hn D hfree hH2ind).2 hHub,
    fun hn hd D hfree hreg =>
      let h := unifPlus3_disjointness_law_ttFree_and_variance hn hd D hfree hreg
      ⟨h.1, fun htt => (h.2.2.1 htt).2⟩,
    fun hn hd D hfree hreg =>
      let h := unif4OnQF3_Q4_variance_law hn hd D hfree hreg
      ⟨h.2.1, h.2.2.1⟩,
    fun D hfree hreg v rv hrv1 h3r hZv hFull hNoBack hNoQ4Z hCH_Z hCH_C =>
      let ⟨h1, h2, h3⟩ := symQF3_irregHub_allTheta_and_fracHub_closures.2.1 D hfree hreg v rv hrv1 h3r hZv hFull hNoBack hNoQ4Z hCH_Z hCH_C
      lt_of_lt_of_le h3 (h2.trans h1)⟩,
   ⟨fun S hT => let h := nonabelian_cayley_tournament_twoFactor_and_gate12_closure S hT; ⟨h.2.1, h.2.2⟩,
    fun T hT hreg hn hn9 => regular_tournament_le9_oneFactor_and_gate12_closure T hT hreg hn hn9,
    fun T hT hreg hn hr => regular_unif_c3min_L1_and_trS4_spectral_closure T hT hreg hn hr,
    fun m => t3k2NoD_dual_closedForm_GT_FPM_and_unifCob m,
    fun r u0 u1 u2 h01 h12 h20 => nearRotational_explicit_Bv_perfectMatching_all1Flips r u0 u1 u2 h01 h12 h20,
    fun r hr => tiltedBirkhoff_beta1_closure_T2r1_2r1r r hr,
    fun r hr =>
      let ⟨w, θ, hw, hθ, hbal, _, hle⟩ := tiltedBirkhoff_beta1_closure_T2r1_3r1r1 r hr
      ⟨w, θ, hw, hθ, hbal, hle⟩⟩,
   ⟨weighted_qfree3_goldenSquare_acyclicOD_acyclicID_and_motzkinStraus,
    fun hk D H proj hsub hHfree w hw => heterogeneous_substitution_shannon21_and_pbK_closure hk D H proj hsub hHfree w hw,
    fun w hw => parabolicEnvelope_all_weighted_C5 w hw,
    fun D htt w hw => parabolicEnvelope_all_weighted_ttFree D htt w hw,
    fun L hL w hw => parabolicEnvelope_all_weighted_cycles L hL w hw,
    fun D proj hsub htrans hSQ w hw => parabolicEnvelope_all_weighted_C4_strongQuadSionPE_towers D proj hsub htrans hSQ w hw,
    weighted_qfree3_local_ttfree_IO_full_3_0,
    fun hn hd D hfree hsc hro hri hkap => all_kappa_ge_d_minus_2_regular_QFree3_HallPred hn hd D hfree hsc hro hri hkap,
    fun hm D H proj hsub hHfree hHtt hHdeg hfib f hf hfs hfstat δ hδ1 hδle =>
      q3_beta0_hpi_TT_blowups_of_TTfree hm D H proj hsub hHfree hHtt hHdeg hfib f hf hfs hfstat δ hδ1 hδle⟩,
   ⟨fun hd D hreg X S Y hX hY hS hd1 hd2 hd3 huniv hno =>
      ⟨fun hf3 hs => doublyReg_strongCut_q3_06404 hd D hf3 hreg X S Y hX hY hS hd1 hd2 hd3 huniv hno hs,
       (doublyReg_strongCut_uhg_q4_and_q5 hd D hreg X S Y hX hY hS hd1 hd2 hd3 huniv hno).1,
       (doublyReg_strongCut_uhg_q4_and_q5 hd D hreg X S Y hX hY hS hd1 hd2 hd3 huniv hno).2,
       fun hnoXY => doublyReg_weakCut_q3_08165_and_q4_07977 hd D hreg X S Y hX hY hS hd1 hd2 hd3 huniv hno hnoXY⟩,
    fun hn hd hq D hfree hreg hbd => ((doublyReg_rms_tt_defect_concavity hn hd hq D hfree hreg).2 hbd).2,
    fun hn D hreg => fiveRegular_qfree2_hallPred hn D hreg,
    fun hn D hfree hreg => six_regular_CH4_unconditional hn D hfree hreg⟩,
   ⟨fun hn D hfree hreg => doublyRegular_qfree4_strip_world_record_sharp hn D hfree hreg,
    fun hn D hfree hreg => doublyRegular_qfree4_strip_world_record_clean hn D hfree hreg,
    fun hn D hfree w hw_nn hw_sum heul =>
      weightedEulerian_qfree4_twentyEight_twentyFifths_bound hn D hfree w hw_nn hw_sum heul⟩,
   ⟨DATG_CH3_MasterFrontier.1,
    fun hMin hq_eq hx_eq hqx_sum =>
      minimal_weighted_CE_delta_lt_0023880349 hMin hq_eq hx_eq hqx_sum⟩⟩

/-- **Stage `§5.37` Master Unconditional All-`q` DATG Showcase (Modules 60–69, 100% PROVED):**
    Wires in the flagship unconditional all-`q` achievements across ALL ten newly linked
    library modules (`Modules 60–69`):
    1. **Module 60 (`TripleCoverRigidityAndCalibratedDiag`):** `δ⁺ ≥ 3` pointwise `3k`-ball
       expansion (`k ≤ q`), rigid diameter-`q` minimal binary failure, & calibrated-diagonal
       equivalence (`WeightedBinaryCH ↔ 1 ≤ ∑ x ↔ ∀ᶠ ρ ∈ 𝓝[>] 0, HasCalibratedDiag`).
    2. **Module 61 (`FundamentalCatCyclicLayerAndPathMass`):** no-arc-absorption, acyclic
       group lifts, sink-gate gluing, cyclic `ZMod h` layers (`q < 2h`), & `pathLambda` decay.
    3. **Module 62 (`SymbolicReesPooledTreesAndRankTwoSheaf`):** clone Waldschmidt/packing
       game equality, pooled tree families, & rank-two certified sheaves.
    4. **Module 63 (`MoserExcessIntertwinerAndCircularRow`):** Moser excess descent balance,
       finite-kernel circular rows, & Sinkhorn doubly-stochastic game scaling.
    5. **Module 64 (`BallPinTowerTwoOrbitAndCapacityCH`):** ball-pin columns, Abelian
       two-orbit action CH, operator-moment test, & last-exit / modulus-packing capacity.
    6. **Module 65 (`ReverseGeodesicWidthAndQuiverCH`):** small-order `n ≤ q + 2`, subcubic
       `Δ ≤ 3`, width trees, reverse-chain packings, & non-wild quiver representations.
    7. **Module 66 (`ShearerLLLRootedAcyclicAndBraceRackCH`):** Shearer cycle-conflict &
       sink-weight CH, forward-compression no-null-plane, dichromatic `feedbackNumber ≤ 1`,
       & local-circle / rack trace tests.
    8. **Module 67 (`CutMetricQuiverMutationAndOverlapCH`):** discounted `κ`-capacity,
       admissible quiver switches & tropical cluster signs, alternating Hall, orbital
       threshold, & fractional overlap covers.
    9. **Module 68 (`GroupFreeFreimanAndCascadedPrefix`):** 15-line Group-Free Zero-Excess
       Directed Freiman–Plünnecke & sink-chain fiber SOS, `101`-free VC-2 weighted CH &
       positive-tight classification, unconditional `q = 2` bilateral stopping modularity &
       `(q+1)`-cycle one-sided partition, deterministic `L`-step geometric cascaded prefix
       cuts & terminal-sample reuse, & exact sharp strong-`QFree(q)` trap excess `M_T` / `T^*_{q,r}`.
    10. **Module 69 (`UnrestrictedGate2AndB1Rigidity`):** Construction A incidence-packing
        difference-square Gram closing unrestricted Gate 2 `(MASTER-DNN)` on ALL sinkless
        `((q+1)/2 + 1)`-shortcut-free `QFree(q)` digraphs (plus rank-0 predecessor-rerouting
        on all positive-indegree shortcut-free junctions), exact equivalence of unrestricted
        all-`q` CH to absence of unsaturated prime connected constant-indegree `B1` equal-share
        exceptions (Gate 18), exact `J_q` rim-trace cancellation `2(q+ρ)+C_1 = q C_q`, &
        pairwise mode-locking quotient homomorphism `G_* → G` preserving `QFree(q)`. -/
theorem DATG_MasterUnconditional_Stage537_AllQ :
    -- (1) Module 60: `δ⁺ ≥ 3` `3k`-ball, rigid minimal failure, calibrated-diagonal equivalence
    ((∀ {n q k : ℕ} {D : OrientedDigraph n}, 3 ≤ q → k ≤ q → ¬D.hasDirectedCycleLe q →
        (∀ x, 3 ≤ (D.outNbrs x).card) → ∀ r : Fin n, 3 * k ≤ (D.kOutBall k r).card) ∧
     (∀ {q : ℕ}, 2 ≤ q → ¬LiteralAllQCH q →
        ∃ (m : ℕ) (E : OrientedDigraph m), MinimalBinaryFailure q E ∧
          (∀ x y, ∃ k ≤ q, E.hasWalk k x y) ∧ (∃ x y, ∀ k < q, ¬E.hasWalk k x y) ∧
          E.hasDirectedCycleLe (q + 1) ∧
          ∀ x y, E.adj x y = true →
            E.hasWalk q y x ∧ (∀ k < q, ¬E.hasWalk k y x) ∧ E.hasWalk (q + 1) x x) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {x y : Fin n → ℝ} [Nonempty (Fin n)],
        2 ≤ q → PositiveBinaryEqualizer q D x → PositiveBinaryEqualizer q (binaryReverse D) y →
        (WeightedBinaryCH q D ↔ 1 ≤ ∑ i, x i) ∧
        (WeightedBinaryCH q D ↔ ∃ ρ, HasCalibratedDiag q D x ρ 1) ∧
        (WeightedBinaryCH q D ↔ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), HasCalibratedDiag q D x ρ 1))) ∧
    -- (2) Module 61: no-arc-absorption, acyclic group lifts, sink-gate gluing, cyclic layers, `pathLambda`
    ((∀ {n q : ℕ} {D : OrientedDigraph n}, 0 < n → 2 ≤ q → ¬D.hasDirectedCycleLe q →
        NoArcAbsorption q D → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {G : Type} [Group G] (a : Fin n × Fin n → G),
        0 < n → 2 ≤ q → ¬D.hasDirectedCycleLe q →
        (∀ p r, ShortcutWordEq q D p r → (p.map a).prod = (r.map a).prod) →
        (∀ x p, DirectedEdgeWord D x p x → p ≠ [] → ∀ s : G, s * (p.map a).prod ≠ s) →
        WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {ι : Type} [Fintype ι]
        (S : Finset (Fin n)) (z : Fin n) (U : ι → Finset (Fin n)),
        z ∈ S → (∀ i, Disjoint S (U i)) →
        Set.PairwiseDisjoint (↑(univ : Finset ι) : Set ι) U →
        D.outNbrs z ⊆ univ.biUnion U →
        (∀ i, ∀ x ∈ U i, D.outNbrs x ⊆ S ∪ U i) →
        (∀ i, ∀ x ∈ U i, ∀ y ∈ S, D.adj x y = true → D.adj x z = true) →
        (∀ i, WeightedBinaryCH q (binaryInduce D fun j => ((insert z (U i)).equivFin.symm j).val)) →
        WeightedBinaryCH q D) ∧
     (∀ {n h q : ℕ} {D : OrientedDigraph n}, 0 < n → 2 ≤ q → q < 2 * h →
        ¬D.hasDirectedCycleLe q → ∀ (c : Fin n → ZMod h),
        (∀ x y, D.adj x y = true → c y = c x + 1) → WeightedBinaryCH q D) ∧
     (∀ {n q g h : ℕ} {D : OrientedDigraph n}, 0 < n → 2 ≤ q → q < g →
        ¬D.hasDirectedCycleLe (g - 1) → 1 ≤ h →
        pathLambda D h ≤ ((1 - 1 / (g : ℝ)) / q) ^ h → WeightedBinaryCH q D)) ∧
    -- (3) Module 62: clone Waldschmidt/packing game, pooled trees, rank-two sheaves
    ((∀ {n : ℕ} (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n),
        cloneWaldschmidt q D = q / pathGameValue q D hn ∧
        clonePackingValue q D = q / pathGameValue q D hn) ∧
     (∀ {n q t : ℕ} {D : OrientedDigraph n} {ι : Type} [Fintype ι] [Nonempty ι],
        PooledTreeFamily q t D ι → 0 < t → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n}, RankTwoCertified q D → ¬D.hasDirectedCycleLe q →
        WeightedBinaryCH q D)) ∧
    -- (4) Module 63: Moser excess balance, circular rows, Sinkhorn game scaling
    ((∀ {n q : ℕ} {D : OrientedDigraph n} (hn : 0 < n), 2 ≤ q →
        (∀ μ, PathProbability μ → MoserExcess.descentMass D μ ≤ (∑ x, μ x * MoserExcess.L D μ x) +
          1 / ((q : ℝ) - 1) * ∑ x, μ x * MoserExcess.gameSlack q D μ x) →
        WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} (hn : 0 < n), ¬D.hasDirectedCycleLe q →
        FiniteKernel.CircularRows D → WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {u b : Fin n → ℝ} (hn : 0 < n),
        (∀ i, 0 < u i) → (∀ i, 0 < b i) →
        Matrix.diagonal u * SinkhornGame.score q D * Matrix.diagonal b ∈ doublyStochastic ℝ (Fin n) →
        1 ≤ SinkhornGame.lower q D u b → WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1)) ∧
    -- (5) Module 64: ball-pin, Abelian two-orbit, operator-moment, last-exit & modulus-packing
    ((∀ {n q : ℕ} {D : OrientedDigraph n} {last : Bool} {p : Fin n → ℝ},
        ¬D.hasDirectedCycleLe q → 2 ≤ q → PathProbability p →
        (∀ y, 0 ≤ BallPin.column D q last p y) → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {A : Type} [CommGroup A] [Fintype A]
        (σ : TwoOrbit.Action A D), 2 ≤ q → ¬D.hasDirectedCycleLe q → ∀ x y : Fin n,
        Disjoint (TwoOrbit.orbit σ x) (TwoOrbit.orbit σ y) →
        TwoOrbit.orbit σ x ∪ TwoOrbit.orbit σ y = univ → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {G : Type} [Group G] [Fintype G]
        (σ : TwoOrbit.Action G D), 0 < n → 2 ≤ q → ¬D.hasDirectedCycleLe q →
        (∀ S : Finset (Fin n), S.Nonempty → (∀ g i, i ∈ S ↔ σ.perm g i ∈ S) →
          ∀ (e : Fin S.card ≃ S) (w : Fin S.card → ℝ), (∀ i, 0 < w i) →
            let H := binaryInduce D fun i => (e i).val
            (∀ i, binaryRowScore q H w i = 1) →
            OperatorMoment.diagonalTest q H w ∨ OperatorMoment.unitaryTest q H w) →
        WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {I : Type} [Fintype I]
        (E : I → ReturnClock.Electrodes D) (a : I → ℝ),
        (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
        (∀ y, ∑ i, a i / (E i).cap *
          ((E i).corrected {y} + (q : ℝ) * (E i).corrected (D.inNbrs y)) ≤ 1) →
        WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {p : ℝ} {I : Type} [Fintype I]
        (B : ReturnClock.ModulusPacking D I p),
        (∀ y, ∑ i, B.b i * ((q : ℝ) * ((B.carrier i ∩ D.inNbrs y).card : ℝ) +
          (if y ∈ B.carrier i then (1 : ℝ) else 0) - (B.carrier i).card) ≤ 0) →
        WeightedBinaryCH q D)) ∧
    -- (6) Module 65: small-order `n ≤ q+2`, subcubic `Δ ≤ 3`, width trees, reverse chains, non-wild quivers
    ((∀ {n q : ℕ} {D : OrientedDigraph n}, 0 < n → 2 ≤ q → ¬D.hasDirectedCycleLe q →
        n ≤ q + 2 → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n}, 0 < n → 2 ≤ q → ¬D.hasDirectedCycleLe q →
        (∀ x, (D.outNbrs x ∪ D.inNbrs x).card ≤ 3) → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n}, WidthTree q D → 2 ≤ q → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {C : Type} [Fintype C] {a : C → Fin n},
        ReverseChains.Packing q D a → 0 < n → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {K : Type} [Field K] [Infinite K],
        0 < n → 2 ≤ q → ¬D.hasDirectedCycleLe q → ¬QuiverCH.PowerWild K q D →
        WeightedBinaryCH q D)) ∧
    -- (7) Module 66: Shearer cycle-conflict & sink, no-null-plane, dichromatic, brace/rack trace tests
    ((∀ {n q : ℕ} {D : OrientedDigraph n}, 0 < n → 2 ≤ q →
        Shearer.Closed Shearer.verts (univ : Finset (Shearer.Cycle D)) (Shearer.height q) →
        WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {t : ℝ}, 0 < n → 2 ≤ q → 0 < t → t < 1 →
        (∀ j, binaryColumnLoad q D (Shearer.sinkWeight D t) j ≤ ∑ i, Shearer.sinkWeight D t i) →
        WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {t : Fin n} {B : Finset (Fin n)},
        2 ≤ q → ¬D.hasDirectedCycleLe q → t ∉ B → ForwardCompression.Contains D B t (q + 1) →
        ¬ForwardCompression.NullPlane q D B (q / 2) → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n}, 0 < n → ¬D.hasDirectedCycleLe q →
        Dichromatic.feedbackNumber D ≤ 1 → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {G : Type} [Group G] [DecidableEq G] [Fintype G]
        (π : G → Fin n) (a : Fin n → G),
        (∀ y, (BraceRack.fiber π y).Nonempty → π (a y) = y) →
        (∀ y, BraceRack.Avoids q (BraceRack.mask D π y (a y)) (BraceRack.targets π y (a y))) →
        WeightedBinaryCH q D) ∧
     (∀ {n q k : ℕ} {D : OrientedDigraph n} {X : Type} [Fintype X] [Rack X]
        {π : X → Fin n} {μ : X → ℝ} {C : ℝ} {w : Fin n → Fin k → List X},
        BraceRack.Invariant μ → 0 < k → BraceRack.TraceTest q D π μ w C → C ≤ k →
        WeightedBinaryCH q D)) ∧
    -- (8) Module 67: discounted `κ`, quiver switches & cluster signs, alternating Hall, orbital, overlap
    ((∀ {n q : ℕ} {D : OrientedDigraph n} {a p : Fin n → ℝ},
        (∀ z, 0 ≤ a z) → PathProbability p →
        (∀ r, 0 < ∑ x ∈ D.inNbrs r, p x →
          0 < Discounted.returnLength D a r ∧
          ENNReal.ofReal ((q : ℝ) / Discounted.returnLength D a r) ≤ Discounted.kappa D a p r) →
        WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {s : Fin n → Fin n → Bool},
        QuiverSwitch.Admissible D s → 0 < n → 2 ≤ q → ¬D.hasDirectedCycleLe q →
        WeightedBinaryCH q D) ∧
     (∀ {n q L : ℕ} {D : OrientedDigraph n} {W : QuiverSwitch.ReddeningWord D L}
        {G : ℕ → Matrix (Fin n) (Fin n) ℤ},
        QuiverSwitch.Tropical.ClusterSigns q W G → 0 < n → 2 ≤ q →
        ¬D.hasDirectedCycleLe q → L ≤ n + q - 1 → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {μ a b : Fin n → ℝ},
        0 < n → 2 ≤ q → (∀ x, 0 < μ x) → (∀ x, AlternatingHall.Factors D μ x (a x) (b x)) →
        (q : ℝ) - 1 < ∑ x, (AlternatingHall.P D μ a b x)⁻¹ → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {G : Type} [Group G] [Fintype G]
        (σ : G →* Equiv.Perm (Fin n)) (hq : 2 ≤ q), ¬D.hasDirectedCycleLe q →
        ∀ r : Fin n, (∀ i, ∃ g, σ g r = i) →
        1 + q * (Orbital.threshold σ hq D).outDeg r ≤ (Orbital.good D (Orbital.threshold σ hq D)).card →
        WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ} {D : OrientedDigraph n} {I : Type} [Fintype I],
        0 < n → 2 ≤ q → ¬D.hasDirectedCycleLe q →
        ∀ (X : I → Finset (Fin n)) (rev : I → Bool) (t : I → ℝ),
        (∀ i, 0 ≤ t i) → (∀ v, 1 ≤ ∑ i, if v ∈ X i then t i else 0) →
        (∑ i, t i * Overlap.cost (if rev i then binaryReverse D else D) (X i)) <
          ((q + 1 + (q + 2) / 2 : ℕ) : ℝ) → WeightedBinaryCH q D)) ∧
    -- (9) Module 68: Group-Free Freiman–Plünnecke, `101`-free VC-2, `q=2` stopping module, cascaded cuts, sharp trap excess
    ((∀ {n q d : ℕ}, 0 < n → 2 ≤ q → 1 ≤ d → ∀ (D : OrientedDigraph n),
        DATGStrong D → ¬D.hasDirectedCycleLe q → (∀ x, d ≤ D.outDeg x) →
        AcyclicFirstLayers D → (∀ x, (D.kOutBall 2 x).card ≤ 2 * d) →
        ∀ f : Fin n → Fin n, (∀ x, f x ∈ D.outNbrs x ∧ Disjoint (D.outNbrs (f x)) (D.outNbrs x)) →
        (∀ x, ∀ j, 1 ≤ j → j ≤ q → (D.kOutBall j x).card = j * d) ∧ q * d + 1 ≤ n) ∧
     (∀ {n q : ℕ}, 0 < n → 2 ≤ q → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        ∀ f : Fin n → Fin n, (∀ x, D.adj x (f x) = true) →
        (∀ x y : Fin n, x ≠ y →
          sinkChainCollisions q f x y ≤
            (q : ℝ) * (sinkChainResidual q D f x y + sinkChainResidual q D f y x)) →
        WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ}, 0 < n → 2 ≤ q → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        Is101Free D → WeightedBinaryCH q D) ∧
     (∀ {n q : ℕ}, 0 < n → 2 ≤ q → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        Is101Free D → ∀ (w p : Fin n → ℝ), PositiveBinaryEqualizer q D w →
        PositiveBinaryEqualizer q (binaryReverse D) p → ∑ i, w i = 1 →
        n = 1 ∨ (n = q + 1 ∧ D.DoublyRegular 1 ∧ DATGStrong D ∧
          ∀ i, w i = 1 / (n : ℝ) ∧ p i = 1 / (n : ℝ))) ∧
     (∀ {n : ℕ} (D : OrientedDigraph n) (w : Fin n → ℝ),
        PositiveBinaryEqualizer 2 D w → ∑ i, w i = 1 →
        (∀ x y : Fin n, x ≠ y → D.adj x y = true ∨ D.adj y x = true) ∧
        (∀ S : Finset (Fin n), S.card = 3 → IsBilateralStoppingSet D S → IsDigraphModule D S)) ∧
     (∀ {n q : ℕ}, 2 ≤ q → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        ∀ S : Finset (Fin n), S.card = q + 1 → IsBilateralStoppingSet D S →
        ∀ u : Fin n, u ∉ S → Disjoint (D.outNbrs u) S ∨ Disjoint (D.inNbrs u) S) ∧
     (∀ R0 L r0 : ℕ,
        ∑ i ∈ Finset.range (L + 1), cascadeWeight R0 L i * (r0 + i) + R0 ^ (L + 1) =
          (R0 + 1) ^ L * (r0 + R0)) ∧
     (∀ (u : ℝ), 0 ≤ u → u < 1 → ∀ (E L : ℕ), 1 ≤ E →
        ∑ r ∈ Finset.range (L + 1), u ^ (r * E) + u ^ (L * E) ≤ max 2 (1 - u ^ E)⁻¹) ∧
     (∀ {n q : ℕ}, 2 ≤ q → 2 ≤ n → ∀ (T : OrientedDigraph n), DATGStrong T → ¬T.hasDirectedCycleLe q →
        (n = q + 1 → totalArcCount T = q + 1) ∧
        (n = q + 2 → totalArcCount T ≤ q + 4) ∧
        (n = q + 3 → totalArcCount T ≤ q + 8) ∧
        (∀ r : ℕ, n = q + 1 + r → r ≤ q - 2 → 2 * (totalArcCount T - n) ≤ 5 * r ^ 2 + r)) ∧
     (∀ (q r : ℕ) (hq : 2 ≤ q),
        let T := sharpTrapDigraph q r hq
        DATGStrong T ∧ ¬T.hasDirectedCycleLe q ∧
        2 * (totalArcCount T - (q + 1 + r)) = r * (r + 3))) ∧
    -- (10) Module 69: Unrestricted Gate 2 Construction A, `B1` equivalence, `J_q` rim cancellation, mode-locking quotient
    ((∀ {m q : ℕ}, 2 ≤ q → ∀ (H : OrientedDigraph m), ¬H.hasDirectedCycleLe q →
        (∀ i, (H.outNbrs i).Nonempty) → (∀ i, (H.inNbrs i).Nonempty) →
        IsArcShortcutFreeUpTo H ((q + 1) / 2 + 1) →
        HasMasterDNNCertOfRank H q 0 1 ∧ HasMasterDNNCert H q 1) ∧
     (∀ {m q : ℕ}, 0 < m → 2 ≤ q → ∀ (H : OrientedDigraph m), ¬H.hasDirectedCycleLe q →
        (∀ i, (H.outNbrs i).Nonempty) → IsArcShortcutFreeUpTo H ((q + 1) / 2 + 1) →
        HasMasterDNNCert H q 1 ∧
        (∀ d : ℕ, (∀ i, d ≤ H.outDeg i) →
          (((q * d + 1) * m : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaTwin H q i j ∧ q * d + 1 ≤ m)) ∧
     (∀ {q : ℕ}, 2 ≤ q →
        (LiteralAllQCH q ↔ ∀ (n : ℕ) (D : OrientedDigraph n), ¬(IsB1EqualShareException q D ∧ HasSafeArc q D)) ∧
        (LiteralAllQCH q ↔ ¬∀ (N0 : ℕ), ∃ (n : ℕ) (D : OrientedDigraph n),
          N0 ≤ n ∧ IsUnsaturatedPrimeConnectedConstInDegB1Exception q D)) ∧
     (∀ {q : ℕ}, 2 ≤ q →
        2 * ((q : ℝ) + jqRho q) + jqC1 q = (q : ℝ) * jqCq q ∧ 0 < jqCq q ∧ 0 < jqBeta q) ∧
     (∀ {n q : ℕ} (G : OrientedDigraph n) (a b : Fin n) (hab : a ≠ b),
        let Gstar := modeLockQuotient G a b hab
        let ι := modeLockLift a b hab
        let φ := modeLockPhi a b hab
        (∀ x y : Fin (n - 1), Gstar.adj x y = true → G.adj (ι x) (ι y) = true) ∧
        (¬G.hasDirectedCycleLe q → ¬Gstar.hasDirectedCycleLe q) ∧
        (∀ x : Fin (n - 1), Gstar.outNbrs x = φ (G.outNbrs (ι x))) ∧
        (∀ x : Fin (n - 1), φ (Finset.univ.erase (ι x)) = Finset.univ.erase x))) :=
  ⟨⟨fun hq hkq hf hd r => deltaOutGe3_pointwise_kBall_ge_three_k hq hkq hf hd r,
    fun hq bad => literalFailure_has_rigid_binary_failure hq bad,
    fun hq hx hy => calibratedDiag_equivalence hq hx hy⟩,
   ⟨fun hn hq hf ha => noArcAbsorption_weightedCH hn hq hf ha,
    fun a hn hq hf hfun hdag => acyclicGroupLift_weightedCH a hn hq hf hfun hdag,
    fun S z U hz hsep hdis hexit hrows hgate hpiece =>
      sinkGate_gluing_weightedCH S z U hz hsep hdis hexit hrows hgate hpiece,
    fun hn hq hh hf c hstep => cyclicLayers_weightedCH hn hq hh hf c hstep,
    fun hn hq hg hf hh htest => pathLambda_weightedBinaryCH hn hq hg hf hh htest⟩,
   ⟨fun q D hn => cloneWaldschmidt_eq_game q D hn,
    fun F ht => pooledTrees_weightedCH F ht,
    fun h hf => h.weightedCH hf⟩,
   ⟨fun hn hq hb => MoserExcess.weightedCH_of_balance hn hq hb,
    fun hn hf rows => FiniteKernel.circularRows_weightedCH hn hf rows,
    fun hn hu hb ds htest => SinkhornGame.scaling_weightedCH hn hu hb ds htest⟩,
   ⟨fun hf hq hp hc => BallPin.weightedCH hf hq hp hc,
    fun σ hq hf x y hd hu => TwoOrbit.weightedCH_of_abelian σ hq hf x y hd hu,
    fun σ hn hq hf htest => OperatorMoment.weightedCH σ hn hq hf htest,
    fun E a ha ha1 htest => ReturnClock.lastExit_weightedCH E a ha ha1 htest,
    fun B htest => B.weightedCH htest⟩,
   ⟨fun hn hq hf hle => smallOrder_weightedCH hn hq hf hle,
    fun hn hq hf hd => subcubic_weightedCH hn hq hf hd,
    fun h hq => h.weightedCH hq,
    fun P hn => P.weightedCH hn,
    fun hn hq hf hnw => QuiverCH.nonwild_weightedCH _ hn hq hf hnw⟩,
   ⟨fun hn hq hcl => Shearer.cycle_conflict_full_weighted hn hq hcl,
    fun hn hq ht ht' hbd => Shearer.sink_weighted hn hq ht ht' hbd,
    fun hq hf ht hb hnn => ForwardCompression.no_null_plane_weightedCH hq hf ht hb hnn,
    fun hn hf hfb => Dichromatic.near_full_weightedCH hn hf hfb,
    fun π a ha h => BraceRack.local_circle_weightedCH π a ha h,
    fun h hk ht hc => BraceRack.rack_weightedCH h hk ht hc⟩,
   ⟨fun ha hp h => Discounted.kappa_weightedCH ha hp h,
    fun h hn hq hf => h.weightedCH hn hq hf,
    fun s hn hq hf hlen => s.weightedCH hn hq hf hlen,
    fun hn hq hm h ht => AlternatingHall.weightedCH hn hq hm h ht,
    fun _σ hq hf r ht h => Orbital.weightedCH hq hf r ht h,
    fun hn hq hf X rev t ht hcov hlow => Overlap.fractional_cover_weightedCH hn hq hf X rev t ht hcov hlow⟩,
   ⟨fun hn hq hd D hstr hfree hdeg hacyc h2ball f hf =>
      let h := groupFree_zeroExcess_directed_freiman_plunnecke hn hq hd D hstr hfree hdeg hacyc h2ball f hf
      ⟨h.2.2.2.1, h.2.2.2.2⟩,
    fun hn hq D hfree f hf hcond =>
      (groupFree_sinkChain_quadIdentity_and_fiberSOS hn hq D hfree f hf).2.2 hcond,
    fun hn hq D hfree h101 => is101Free_weightedBinaryCH hn hq D hfree h101,
    fun hn hq D hfree h101 w p hw hp hsum =>
      is101Free_positiveTight_classification hn hq D hfree h101 w p hw hp hsum,
    fun D w hw hsum => q2_positiveTight_isTournament_and_bilateralStopping_isModule D w hw hsum,
    fun hq D hfree S hScard hstop => bilateralStopping_gCycle_oneSided_partition hq D hfree S hScard hstop,
    fun R0 L r0 => (geometric_cascaded_prefix_cut_identities_and_row_bill R0 L r0).2.2.2.1,
    fun u hu0 hu1 E L hE => (terminal_sample_reuse_algebraic_bound_and_degeneracy.1 u hu0 hu1 E L hE).2,
    fun hq hn T hstr hfree =>
      let h := strong_qfree_trap_excess_sharp_r0_r1_r2_and_general hq hn T hstr hfree
      ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun q r hq => sharpTrapDigraph_strong_qfree_and_exact_excess q r hq⟩,
   ⟨fun hq H hfree hsink hsrc hsf => masterDNN_predecessorRerouting_posInDeg_shortcutFree hq H hfree hsink hsrc hsf,
    fun hm hq H hfree hsink hsf => masterDNN_constructionA_sinkless_shortcutFree_allQ hm hq H hfree hsink hsf,
    fun hq => literalAllQCH_iff_no_unsaturated_B1_exception hq,
    fun hq =>
      let h := jq_exact_rim_cancellation_allQ hq
      ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩,
    fun G a b hab =>
      let h := modeLockQuotient_homomorphism_qfree_and_deletion.{0} (q := _) G a b hab
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩⟩

/-! ==========================================================================
    §6B. Curated Non-Redundant Live CH Closure Gates (EXACTLY 18 `done` lines!)

    Everything in §§1–5 and §6A above is 100% proved with ZERO `sorry`, ZERO
    warnings, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.
    Running `lean` on `LeanCH/DATG/Capstone.lean` intentionally fails EXACTLY at
    the eighteen 100%-unrefuted `done` lines below, grouped into three orthogonal
    frontiers:
      • Frontier I   (Gates 1–8, 17–18): Unrestricted All-`q` `LiteralAllQCH q` & All-Degree Regular `CH(q)`
      • Frontier II  (Gates  9–13): Unrestricted `LiteralCH3` & `LiteralAllQCH 4`
      • Frontier III (Gates 14–16): All-`n` Weighted-Eulerian & Regular `CH(4)`
    ========================================================================== -/

/-! ### Frontier I — Unrestricted All-`q` `LiteralAllQCH q` & All-Degree Regular `CH(q)` [10 Gates] -/

/-- **LIVE GATE 1 (Unrestricted All-`q` `LiteralAllQCH q` via Compressed-Depth Restricted Word Bound — §5.26C):**
    Fails at `done` with an explicit finite strongly connected induced antichain `A` of size
    `h ≤ N` inside the compressed-depth recursive host `G_{K(q, N)}` (`K(q, N) = O(q(1 + log* N))`)
    obeying `(-1)^{h+1} det A > 0`, pairwise incomparable rows & columns, positive solutions
    `A x = Aᵀ y = 1`, AND (for every `k`-walk coloring) a nonzero `(q - 1)`-prefix alternating
    rectangle with simultaneous edge/vertex hitting-set lower bounds at `δ = 1/(2q+1)`,
    targeting `wordCountZm A t m * (1 + t)^{q(m+1)} ≤ 1`.
    Depth `k ≤ 2q - 1` (`β = 2/(2q+1)`) and the single-orbit shatter `β(G_{2q}(q) \ O_{2q}^*) = 2/(2q+1)`
    are now completely proved analytically for ALL `q ≥ 2` (`AnalyticAllQShatterAndOddTwin3.lean`),
    while all-depth mod-`(2q+1)` cohomology is cleanly parked. -/
theorem LiteralAllQCH_via_CompressedRestrictedWordBound {q : ℕ} (hq : 3 ≤ q) : LiteralAllQCH q := by
  refine (restricted_wordBound_compressed_equiv_literalAllQCH hq).1.mpr ?_
  intro N hN k B t m S hPred
  done

/-- **LIVE GATE 2 (Unrestricted All-`q` `LiteralAllQCH q` via Blowup-Invariant `(MASTER-DNN)` Conic Closure — §5.31D / §5.37):**
    Blowup-invariant Doubly-Nonnegative (`PSD ∩ NN`) conic gate (`HasMasterDNNCert H q 1`):
    fails at `done` with a finite `QFree(q)` oriented digraph `H` (`q ≥ 2`, `δ⁺(H) ≥ 1`), targeting
    a row-stochastic nonnegative matrix `Q` (`Q ≥ 0, Q 1 = 1`) and symmetric PSD matrix `P ⪰ 0`
    such that `(Q(I + qA) + (I + qA)ᵀ Qᵀ + P)_{ij} ≤ Ω_q^{twin}(i, j) + Ω_q^{twin}(j, i)`!
    Implies BOTH `UnifTwinQHolds q` AND full unrestricted `LiteralAllQCH q` (`∀ q ≥ 2`) in 2 lines!
    100% immune to BOTH the `1,106`-vertex non-PSD linear refutation of `Conj MASTER-Q-4on3`
    (`X_{vv} = 0 < X_{iv}`) AND the `D98` forward-supported `B3` refutation (`q ≥ 5`), and ALREADY
    unconditionally proved on ALL sinkless `((q+1)/2 + 1)`-shortcut-free `QFree(q)` digraphs via
    Construction A incidence-packing difference-square Gram (and at PSD rank 0 on all
    positive-indegree shortcut-free junctions — Module 69), ALL shifted-hole cyclic blowups
    `C_L^{1..k}[H]`, ALL `F_q` (`∀ q ≥ 3`, 100% symbolic Rank-1!), ALL high-girth `δ^± ≥ 1`
    digraphs (`HIGH-GIRTH-MQ`), and closed under arbitrary recursive lexicographic substitution
    & port-bridge module gluing! -/
theorem LiteralAllQCH_via_MasterDNN (q : ℕ) (hq : 2 ≤ q) :
    UnifTwinQHolds q ∧ LiteralAllQCH q := by
  refine masterDNN_implies_unifTwinQ_and_literalAllQCH.2 q hq ?_
  intro m H hfree hmin
  done

/-- **LIVE GATE 3 (Unrestricted All-`q` `LiteralAllQCH q` via Twin-Completed `UNIF-TWIN-q` — §5.30C):**
    2-line all-`q` (even & odd!) pair-counting bridge from the Twin-Completed Bilateral Half-Girth
    operator `Ω_q^{twin}(D) = 1[I + H_{⌈q/2⌉} + H_{⌊q/2⌋}ᵀ + A Aᵀ + Aᵀ A > 0]`:
    fails at `done` with a finite nonempty `QFree(q)` oriented digraph `D` with `δ⁺(D) ≥ d`,
    targeting `((q * d + 1) * n : ℝ) ≤ ∑ i, ∑ j, omegaTwin D q i j`.
    (For even `q = 2r`, `omegaTwin_unif_and_evenQ_cs_bridge.2.2.1` also supplies the 3-line
    zero-spectral Cauchy–Schwarz Rayleigh relaxation `ConjBHGTwinEvenHolds r → LiteralAllQCH (2r)`.)
    Completely immune to all sawtooth & tree-to-circulant refutations of raw `Ω_q`, and ALREADY
    unconditionally proved on ALL shifted-hole cyclic blowups `C_L^{1..k}[H]`, ALL `δ⁺ ≤ 5` `QFree(4)`,
    ALL `d ≥ 5` regular-hub & irregular-hub (`θ_v ≤ (7d-3)/(12d)`) `CH(4)`, ALL `H_2`-independent
    multi-hub `CH(4)`, ALL `TT-free` / Mantel-variance `QFree(3)`, ALL `QFree(4)` via `UNIF-4-on-QF3`,
    and ALL-`θ_v ∈ [0,1]` `SYM-QF3-HUB-ID` irregular 4-cycle hubs! -/
theorem LiteralAllQCH_via_UnifTwinQ (q : ℕ) (_hq : 2 ≤ q) : LiteralAllQCH q := by
  refine omegaTwin_unif_and_evenQ_cs_bridge.1 q ?_
  intro n d hn D hfree hdeg
  done

/-- **LIVE GATE 4 (Unrestricted `LiteralAllQCH k ∧ LiteralAllQCH (k + 1)` via Unweighted `PB(k)` — §5.17):**
    Fails at `done` with an unweighted `QFree(k)` oriented digraph `E` (`k ≥ 2`) and pure
    combinatorial target `∃ v : Fin m, k * (E.outNbrs v).card ≤ (E.kInBall k v).card`.
    Already unconditionally proved for all vertex-transitive `QFree(k)`, all `2`- and `3`-regular
    `QFree(k)` (and all SC `δ⁺, δ⁻ ≥ 3`), and all `4`-regular `QFree(2..5)` digraphs! -/
theorem LiteralAllQCH_via_UnweightedPBK (k : ℕ) (_hk : 2 ≤ k) :
    LiteralAllQCH k ∧ LiteralAllQCH (k + 1) := by
  refine unweighted_pbK_implies_literalAllQCH_k_and_succ ?_
  intro m hm E hEfree
  done

/-- **LIVE GATE 5 (Unrestricted All-`q` `LiteralAllQCH q` via `Gbar_q` & `(q - 1)^2` Clipping — §5.17):**
    Fails at `done` with a `QFree(q)` oriented digraph `D` (`q ≥ 3`) and a strictly primal
    probability vector `w ∈ Δ_n` (`∀ i, 0 < (Gbar_q *ᵥ w)_i`), targeting the `(q - 1)^2`
    clipping inequality `∑ w_i r_i^+ ≤ (q - 1)^2 ∑ w_i r_i^-`. -/
theorem LiteralAllQCH_via_GBar (q : ℕ) (hq : 3 ≤ q) : LiteralAllQCH q := by
  refine gBar_le_zero_implies_literalAllQCH fun n hn D hfree => ?_
  rcases exists_dual_or_strict_primal hn (gBarMat D q) with hdual | ⟨w, hw_nn, hw_sum, hw_pos⟩
  · exact hdual
  · exfalso
    suffices hclip : ∑ i : Fin n, w i * max ((compBallMat D q (q / 2)).mulVec w i) 0 ≤
        ((q : ℝ) - 1) ^ 2 * ∑ i : Fin n, w i * max (-(compBallMat D q (q / 2)).mulVec w i) 0 by
      obtain ⟨y, hy_nn, hy_sum, hle⟩ :=
        clipping_sq_implies_compBall_nonpos_of_ge2 (by omega) D w hw_nn hw_sum hclip
      have hpos : 0 < dotProduct y ((gBarMat D q).mulVec w) := by
        obtain ⟨i0, hi0⟩ : ∃ i0, 0 < y i0 := by
          by_contra h0; push Not at h0
          have : ∑ i, y i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hy_nn i)
          linarith
        exact Finset.sum_pos' (fun i _ => mul_nonneg (hy_nn i) (hw_pos i).le)
          ⟨i0, Finset.mem_univ _, mul_pos hi0 (hw_pos i0)⟩
      change dotProduct y ((gBarMat D q).mulVec w) ≤ 0 at hle
      linarith
    done

/-- **LIVE GATE 6 (Unrestricted All-`q` `LiteralAllQCH k` via `¬ StrictSubsetGrowthK k` — §5.13):**
    Fails at `done` with a finite positive-indegree `QFree(k)` digraph (`k ≥ 3`, with universal
    `δ^± ≥ 2` by `ssg_minOutDeg_and_minInDeg_ge_two`!) satisfying `StrictSubsetGrowthK k`:
    `∀ ∅ ≠ U ⊂neq V, (k - 1) * |U| + |⋃_{r=2}^k N^r(U)| < k * |N^+(U)|`.
    Already unconditionally excluded on ALL cyclic-block blowups `C_{mq+1}^{1..m}[B]`! -/
theorem LiteralAllQCH_via_StrictSubsetGrowthK (k : ℕ) (hk : 3 ≤ k) : LiteralAllQCH k := by
  refine no_strictSubsetGrowthK_implies_literalAllQCH (by omega) ?_
  intro n hn D hfree hpos hgrowth
  done

/-- **LIVE GATE 7 (Unrestricted All-`q` `LiteralAllQCH q` via the Binary Fredholm–Binomial Series — §1–§4):**
    Fails at `done` with the universal all-`q` Fredholm–Binomial inequality for every `q ≥ 3`
    and every finite binary-off-diagonal soft kernel `(C, x)` with min score `a`, accompanied by
    the exact Turn 65 5-cutoff equivalence (`q ∈ {3..7} → ∀ q ≥ 3`) on `a ≥ 1 / 3`. -/
theorem LiteralAllQCH_via_FredholmBinomial (q : ℕ) (hq : 3 ≤ q) : LiteralAllQCH q := by
  refine fredholm_binomial_binary_implies_literal_allQCH hq ?_
  intro n C x a hSK hBinOff hMin
  have hFiveCutoff := fun (ha : 1 / 3 ≤ a) => (fredholm_five_cutoff_equiv hSK ha).2
  done

/-- **LIVE GATE 8 (FULL ALL-`d`, ALL-`q` Doubly-Regular `CH(q)` via `max_v τ*(ℋ_k^-(v)) ≥ d` — §5.29C):**
    Fails at `done` with a finite nonempty doubly `d`-regular `QFree(k)` digraph `D` (`k ≥ 1`),
    targeting `∃ v, d ≤ τ*(ℋ_k^-(v))`. Already unconditionally proved for ALL finite vertex-transitive
    `QFree(k)`, ALL `(d - 2)`-strongly-connected doubly `d`-regular `QFree(k)`, ALL `d ≤ 3`, and
    ALL 6-block rings `G_{6d-6}^{(d)}` & `G^{(k,p)}` via Far-Set Menger Superadditivity, while
    continuous Bernstein cut-flux now closes ALL cuts `s ≤ 0.6404d` (`q = 3`), `0.6149d` (`q = 4`),
    `0.5694d` (`q = 5`) and weak cuts `s ≤ 0.8165d` (`q = 3`), `0.7977d` (`q = 4`), and complete-join
    cuts are unconditionally eliminated! -/
theorem RegularAllQCH_via_MaxTauStar :
    ∀ (n d q : ℕ), 0 < n → 2 ≤ q → ∀ (D : OrientedDigraph n),
      ¬D.hasDirectedCycleLe q → D.DoublyRegular d → q * d + 1 ≤ n := by
  refine regular_maxTauStar_implies_regularAllQCH ?_
  intro n d k hn hk D hfree hreg
  done

/-- **LIVE GATE 17 (Tight twins at order qd+1).**
    The library equivalence uses both open neighborhoods. The equivalent
    out-only form in §6A lets us discard the in-neighborhood equality here. -/
theorem LiteralAllQCH_via_TightTwinFree (q : ℕ) (hq : 2 ≤ q) : LiteralAllQCH q := by
  apply (literalAllQCH_iff_tightTwinFree hq).mpr
  rintro n d hd hn D hs hf hr ⟨u, v, huv, hout, hin⟩; clear hin
  done

/-- **LIVE GATE 18 (NEW — Unrestricted All-`q` `LiteralAllQCH q` via `B1` Equal-Share Rigidity — §5.37 / `DATG 109` Thm 8):**
    Exact equivalence of unrestricted all-`q` CH (`q ≥ 2`) to the absence of arbitrarily large
    unsaturated, prime, common-successor-connected, constant-indegree, non-outregular `B1`
    equal-share exceptions (`literalAllQCH_iff_no_unsaturated_B1_exception`, Module 69).
    Fails at `done` with an arbitrary-order family of such exceptions (`∀ N0, ∃ n ≥ N0, ...`),
    targeting `False`. -/
theorem LiteralAllQCH_via_B1EqualShareRigidity (q : ℕ) (hq : 2 ≤ q) : LiteralAllQCH q := by
  refine (literalAllQCH_iff_no_unsaturated_B1_exception hq).2.mpr ?_
  intro hInf
  done

/-! ### Frontier II — Unrestricted `LiteralCH3` & `LiteralAllQCH 4` [5 Gates] -/

/-- **LIVE GATE 9 (Unrestricted `LiteralCH3` via Root-Excavated `(BIP-ESC-2)` — §5.30D):**
    Fails at `done` with a finite nonempty `QFree(3)` oriented digraph `D` and positive vertex
    weights `w > 0`, targeting `∃ v, BipEsc2At D w v` (pure step-1, pure step-2, OR escaping
    bipartite Rényi-2 flow `γ ∈ Δ(E_esc(v))` achieving `2 d_w^+(v) ≤ 1/C_w(p_1(γ)) + 1/C_w(p_2(γ))`!).
    Closed unconditionally under heterogeneous substitution, on all TT-free `QFree(3)`, on ALL
    `d`-in-connected `d`-regular & prime-order/primitive VT digraphs, on ALL SC `d`-regular `QFree(3)`
    with `κ ≥ d - 2` (2-level submodular atom peeling!), and with full zero-calculus `3.0000`
    `LiteralCH3` on locally TT-free `I_D, O_D`! -/
theorem LiteralCH3_via_BipEsc2 : LiteralCH3 := by
  refine bipEsc2_soundness_and_ceilings.2 ?_
  intro n hn D hfree w hw
  done

/-- **LIVE GATE 10 (Unrestricted `LiteralCH3 ∧ LiteralAllQCH 4` via Parabolic Energy-Cut Envelope `PE` — §5.18):**
    Fails at `done` with a finite `QFree(q)` digraph (`q = 3` or `q = 4`) and probability vector
    `w ∈ Δ_n`, targeting `ParabolicEnvelopeHolds D w`
    (`∀ θ ∈ [-2, 2], (1 + θ² / 4) * wᵀ E w ≤ ∑ |w_i ((A - Aᵀ) w)_i + θ w_i (E w)_i|`).
    Now unconditionally proved via the 15-line proof of `Conj Slot7-C1` on ALL weighted cycles `C_L`
    (`L ≥ 3`), ALL weighted `TT-free` cyclic digraphs & arbitrary-height `TT-free` DAGs, `(2SDD)`
    dense-TT cyclic digraphs, ALL dense-TT cyclic `QFree(3)` towers `C_4[B_0..B_3]` / `P_3[B_0..B_2]`
    (`B_a ∈ StrongQuadSionPE`), posets, height-3/4 DAGs, interval orders, & crowns! -/
theorem LiteralCH3_and_CH4_via_ParabolicEnvelope : LiteralCH3 ∧ LiteralAllQCH 4 := by
  have hPE : ∀ (q : ℕ), (q = 3 ∨ q = 4) →
      ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
          ParabolicEnvelopeHolds D w := by
    intro q hq n hn D hfree w hw_nn hw_sum
    done
  exact ⟨parabolicEnvelope_qfree3_implies_literalCH3 (hPE 3 (Or.inl rfl)),
         parabolicEnvelope_qfree4_implies_literalCH4 (hPE 4 (Or.inr rfl))⟩

/-- **LIVE GATE 11 (Unrestricted `LiteralCH3` via `q = 3` Half-Radius `M_avg^(3)` — §5.15):**
    Fails at `done` with a `QFree(3)` oriented digraph `D` and probability distribution `x ∈ Δ_n`,
    targeting `∃ i : Fin n, (D.mAvg3Mat.mulVec x) i ≤ 0`, where
    `M_avg^(3) = 2 A - Aᵀ - (1/2) (N_2 + N_2ᵀ)`. -/
theorem LiteralCH3_via_Mavg3 : LiteralCH3 := by
  refine qfree3_mavg3_le_zero_implies_literalCH3 ?_
  intro n hn D hfree x hx_nn hx_sum
  have hquad := qfree3_mavg3_quad_eq_eqc2 D hfree x
  done

/-- **LIVE GATE 12 (Unrestricted `LiteralCH3` via Unweighted Single-Vertex Balance `M(3/2) 1 = 2 e_r` — §5.17):**
    Fails at `done` with an unweighted `QFree(3)` digraph `G` and vertex `r` satisfying
    `M(3/2) 1 = 2 e_r` (`5 d⁺_i - d⁻_i - |B_2^+(i)| - |B_2^-(i)| = 4 · 1_{i = r}`), targeting `False`.
    Already subject to exact `-3` KL arbitrary-kernel `SVB-3`, 2nd-order union-overlap circulation,
    and `QFree(2)` `SVB-3` rigidity (`n_2^± ≥ 1`, `d⁺ = 2 ⇒ d⁻ ≤ 2`, Eulerian `τ^± = 0` cycle rigidity)! -/
theorem LiteralCH3_via_SingleVertexBalance : LiteralCH3 := by
  refine unweighted_single_vertex_CH3_reduction ?_
  rintro ⟨m, G, r, hGfree, hM, hdeg⟩
  done

/-- **LIVE GATE 13 (Unrestricted `LiteralCH3` via Saturated-Prime-Minimal Weighted Equalizer CE — §§5.7–5.11):**
    Fails at `done` with a vertex-minimal, arc-saturated (`IsSaturatedTF`), prime (`IsPrimeDigraph`),
    sink-cut-free (`HasNoSinkCut`) weighted triangle-free CE `p > 0`, `∑ p < 1`, equipped with
    the bilateral equalizer `(q, x)`, 4-vector gap cohomology, nonnegative coupling `Pmat`,
    and the sharp gap ceiling `δ < 0.0023880349`. -/
theorem LiteralCH3_via_MinimalWeightedCE : LiteralCH3 := by
  refine no_saturated_prime_minimal_CH3_CE_implies_literal_CH3 ?_
  intro n D p ⟨hMin, hSat, hPrime, hNoSinkCut⟩
  have ⟨hSecNbr, hEightNinths⟩ := minimal_weighted_CE_second_nbr_and_eight_ninths hMin
  have hP_pos : 0 < ∑ i : Fin n, p i := by linarith
  have hOAI_row : ∃ i : Fin n,
      p i + 2 * (∑ j ∈ D.outNbrs i, p j) + (∑ j ∈ D.inNbrs i, p j) ≤ ∑ k : Fin n, p k := by
    obtain ⟨i, hi⟩ := weighted_oai_triangle_free_row_le_one hMin.1.1 D hMin.1.2.1
      (fun j => p j / ∑ k, p k)
      (fun j => div_nonneg (le_of_lt (hMin.1.2.2.1 j)) (le_of_lt hP_pos))
      (by rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)])
    refine ⟨i, ?_⟩
    simp_rw [← Finset.sum_div] at hi
    have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hP_pos)
    have hpne := ne_of_gt hP_pos
    field_simp [hpne] at hmul; linarith
  have hStrictIrreg := minimal_weighted_CE_strict_irregularity hMin
  have hSatEq := fun i => isSaturatedTF_secondOutNbrs_eq_gapNbrs hMin.1.2.1 hSat i
  have hGapProdStrict := saturated_prime_minimal_CE_strict_gap_product hMin hSat
  have hStrictCut := minimal_weighted_CE_strict_cut hMin
  have hNoInDom := minimal_weighted_CE_no_in_domination hMin
  have hArcOnC4 := minimal_weighted_CE_arc_on_C4 hMin hSat
  obtain ⟨q, x, hMinQ, hMinX, hq_eq, hx_eq, hqx_sum⟩ :=
    minimal_weighted_CE_exists_bilateral_equalizer hMin
  have hGapExpand := minimal_weighted_CE_gap_expansion hMinQ hq_eq
  have hGapConnected : ∀ V1 : Finset (Fin n), V1.Nonempty → V1 ≠ Finset.univ →
      ∃ u ∈ V1, ∃ v ∉ V1, D.isGap u v = true :=
    minimal_prime_saturated_CH3_CE_gap_connected ⟨hMin, hSat, hPrime, hNoSinkCut⟩
  have hFourVecComplex : ∀ (𝔽 : Type) [Field 𝔽] (a b c d : Fin n → ℕ)
      (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽),
      let mAB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0
      let mDC : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then d i * c j else 0
      let gAD : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * d j else 0
      let gBC : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * c j else 0
      let dimH1 : ℕ := Module.finrank 𝔽 (gapComplexH1 D a b c d U V)
      Module.finrank 𝔽 (LinearMap.range (stackedGapMap4 D a b c d U V)) +
        Module.finrank 𝔽 (LinearMap.range (stackedGapMap4 D d c b a V U)) + dimH1 =
          gAD + gBC ∧
      Module.finrank 𝔽 (LinearMap.ker (stackedGapMap4 D a b c d U V)) +
        Module.finrank 𝔽 (LinearMap.ker (stackedGapMap4 D d c b a V U)) + gAD + gBC =
          mAB + mDC + dimH1 :=
    fun 𝔽 _ a b c d U V =>
      let h := four_vector_gap_complex_exact_cohomology D hMin.1.2.1 a b c d U V
      ⟨h.2.1, h.2.2⟩
  obtain ⟨Pmat, hPmat_left, hPmat_right, hPmat_row, hPmat_col, hPmat_sum, hPmat_nn⟩ :=
    minimal_weighted_CE_exists_nonneg_coupling hMinQ hq_eq hx_eq hqx_sum
  obtain ⟨hDeltaLt, hMassFloorV6⟩ :=
    minimal_weighted_CE_delta_lt_0023880349 hMinQ hq_eq hx_eq hqx_sum
  have hCutCard := fun (i : Fin n) (T : Finset (Fin n)) (hT : T ⊆ D.outNbrs i)
      (j : Fin n) (hj : j ∈ gapOut D i T) =>
    coupling_cut_cardinality_bound D hMin.1.2.1 (1 / ∑ k : Fin n, q k - 1) Pmat
      hPmat_nn hPmat_left hPmat_right hPmat_row hPmat_col i T hT j hj
  done

/-! ### Frontier III — All-`n` Weighted-Eulerian & Regular `CH(4)` [3 Gates] -/

/-- **LIVE GATE 14 (Weighted-Eulerian & Regular `CH(4)` via Tournament Directed-Triangle Marking — §5.22):**
    Fails at `done` with a tournament `T` and a subset `A ⊆ T` using at most one arc of every
    directed 3-cycle of `T` (NO Eulerian/balance condition and NO `QFree(4)` test!), targeting
    `4 * ∑ i, min (A.outDeg i) (A.inDeg i) ≤ n * (n - 1)`. -/
theorem WeightedEulerianCH4_via_TournamentTriangleMarking
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  refine tournament_triangle_marking_implies_weightedEulerianCH4 ?_ hn D hfree x hx_nn hx_sum heul
  intro m T A hM
  done

/-- **LIVE GATE 15 (STRENGTHENED — Weighted-Eulerian & Regular `CH(4)` via 2-Line TU Integral Layering & `Tilted-Birkhoff-Cob` — §5.28D / §5.31B):**
    Fails at `done` with a `QFree(4)` oriented digraph `R` on `K` vertices, targeting an integer
    potential `h : Fin K → ℤ` with `4 * ∑_{(u,v) ∈ A(R)} max (1 + h u - h v) 0 ≤ K(K - 1)`.
    **THE SURVIVING FRONTIER III COBOUNDARY/LAYERING GATE:** Following the zero-float disproof of all
    four tiers of former Gate 14 (`PairwiseC3Pigeonhole` / `HalfIntegralHodgeTutte`) on `T_{11}^{noD}[TT_{2M}]`
    (`N = 9,900`, excess `+24.8380`), `IntegralLayering` / `Tilted-Birkhoff-Cob` (3-cycle-clique `≤ 1`)
    **SURVIVES UNCONDITIONALLY** on the exact same `T_{11,17,23}^{noD}[S_a]` killers for ALL `K ≥ 1` and
    ANY inner `S_a` (`0.943709, 0.924308, 0.888953 < 1`), AND is now proved in closed form on ALL
    `T_{3k+2}^{noD}`, ALL `T_{2m+1}^{rot}[TT_k]`, ALL `L¹`/`tr(S⁴)`-bounded regular tournaments,
    and BOTH 1-triangle flip families `T_{2r+1}^{(2,r-1,r)}` & `T_{2r+1}^{(3,r-1,r-1)}`! -/
theorem WeightedEulerianCH4_via_IntegralLayering : WeightedEulerianCH4 := by
  refine tu_integral_layering_iff_weightedEulerianCH4.mp ?_
  intro K R hRfree
  done

/-- **LIVE GATE 16 (Weighted-Eulerian & Regular `CH(4)` via Pure Combinatorial `B-HALL` — §5.19):**
    Fails at `done` with an unweighted Eulerian `QFree(4)` oriented digraph `E` and pure
    combinatorial target `BHallHolds E` (`∀ W ⊆ H_2(E), |F_P(W)| + |F_Q(W)| ≤ |W|`, ZERO matrices
    or determinants!). -/
theorem WeightedEulerianCH4_via_CombinatorialBHall
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  refine bHall_qfree4_implies_weightedEulerianCH4 ?_ hn D hfree x hx_nn hx_sum heul
  intro m E hEfree hEeul
  done

end DATG.Capstone
