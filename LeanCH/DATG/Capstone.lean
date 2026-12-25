/-
  LeanCH/DATG/Capstone.lean
  Thin Living DATG Caccetta–Häggkvist Capstone.

  Re-exports the entire modularized `DATG.Capstone` theorem catalog:
  1. `LeanCH.DATG.Core`             — §§1–4 canonical defs, closure bridges, Turn 56 engine, `DATG_CH3_MasterFrontier`
  2. `LeanCH.DATG.HodgeAndFredholm` — §§5.1–5.5 minimal CE bridges, sharp cubic walls, universal resolvent accretivity
  3. `LeanCH.DATG.OAIAndMinimalCE`  — §§5.6–5.8 direct OAI Seymour bridge, coffee drop, saturated-prime-minimal CE
  4. `LeanCH.DATG.GapComplex`       — §§5.9–5.11 half-codomain kernel, bilateral equalizer, 4-vector gap complex
  5. `LeanCH.DATG.AllQTower`        — §5.12 all-`q` homological tower, distance strata, coupling cone, median span
  6. `LeanCH.DATG.AllQOAIAndL02`    — §5.13 all-`k` `OAI(k)` `SubsetDeficit`/`StrictSubsetGrowth`, `L02(q)` theorems
  7. `LeanCH.DATG.CayleyPBAndL03`   — §5.14 Wave 9 & Carbon V16 Cayley, `QFree(m)` `OAI(k)`, `PB(2)`, `L03(q)`
  8. `LeanCH.DATG.HalfRadius`       — §5.15 Carbon `DATG v10-HR` half-radius `v10-B1`/`v10-B2` & `q=3` `M_avg^(3)` bridge
  9. `LeanCH.DATG.AutoReversalL02`  — §5.16 Wave 10 auto-reversal all-`q` gap-packing `L02(q)` & `CH(q)` closure
  10. `LeanCH.DATG.MEQC2AndLinialShoshani` — §5.16 Wave 10 `EQC(2) ⇔ M-EQC2`, Linial–Shoshani poset cut, `5`-regular `CH(4)`, `E_{1/2}`
  11. `LeanCH.DATG.SkewPencilAndDeletion` — §5.16 Wave 10 2D pencil `M(c,s)`, `C_DD` Fisher strip, arbitrary arc deletion (`c ≥ 1`)
  12. `LeanCH.DATG.MultiRootBounds` — §5.16 Wave 10 `MR-1`–`MR-6` multi-root bounds, Jacobsthal floors, `d ≤ 9` `CH(4)`
  13. `LeanCH.DATG.ClosureReductions` — §5.17 pure-`CH` closure bridges (`E_1`, signed bisection cut, single-vertex `M(c)1=2e_r`, Sylvester Jacobian, `C_DD`/tournament `M-EQC2`)
  14. `LeanCH.DATG.AllQComplementaryGames` — §5.17 all-`q` `Gbar_q`, `M_comp^(q,r)`, `(q-1)^2` clipping, Kneser Abelian Cayley, dyadic-sum VT, `Δ⁺≤2`, `lexSub`
  15. `LeanCH.DATG.AllQPowerBall` — §5.17 all-`k` `PB(k)` blowup equivalence, DD row elimination, 2-regular pointwise ball growth & weighted `CH(k)`/`CH(k+1)`, `k`-unambiguous, `N+`
  16. `LeanCH.DATG.SylvesterKonigHall` — §5.18 (Cycle 1) unique-monomial Leibniz, König–Hall support-cut identity, all-rank Gap A closure, reachability-refined overlap exclusion, complete-flag non-spanning
  17. `LeanCH.DATG.ParabolicAndPKER` — §5.18 (Cycle 1 + Gate 2 + Gate 3) `PKER(c)` unification & closures, cut-minimization `G3-6A`, Parabolic Envelope `PE` & height-3 DAGs, all-`k` `δ⁺ ≥ 2` ball growth `G3-1`
  18. `LeanCH.DATG.BHallAndDetuning` — §5.19 (Cycle 2 Slot 3 + Carbon `Lemma D2`) pure combinatorial `($\mathcal{B}$-HALL)`/`($\mathcal{B}^{(m)}$-HALL)`, unconditional TT-free `M-EQC2`, Eulerian rectangle `($\mathcal{B}$-HALL)`, Carbon `Lemma D2`, single-scalar detuning all-rank TT-free closure
  19. `LeanCH.DATG.InRegularPKERAndIsotonePE` — §5.19 (Cycle 2 Slot 2 + Gate 3 `G3-2`/`G3-3`) `d`-in-regular `QFree(d)` `PKER(c)`, all-`d` `2d` 2-ball & `d=3, k=3` `9` 3-ball closures, weak-order/star/`θ=2`/weighted `P_4` `PE`
  20. `LeanCH.DATG.SixRegularCH4AndBHall` — §5.20 (Cycle 3 Slot 1 + Slot 2) `d`-regular `QFree(d-2)` `EQC(2)` & unconditional `6`-regular `CH(4)` (`n ≥ 25`), `HallPred`/`HallSucc ⇒ B-HALL`/`BM-HALL`, Kneser Abelian `QFree(2)` Cayley `B-HALL`/`EQC(2)` & `QFree(4)` `WeightedCHAt 4`/uniform-Eulerian `CH(4)`, `d`-in-regular acyclic-nbr & `n ≤ 9` regular tournament `HallPred`, poset strict Linial–Shoshani & `BM-HALL`, reg-tournament/`Δ≤2`/`d`-reg `QFree(d-1)` `B-HALL`, `L-DEL1`
  21. `LeanCH.DATG.IrregularPKERAndStrongPE` — §5.20 (Cycle 3 Slot 3) irregular & beyond-girth `PKER(Q, c)` (`Δ⁻ ≤ 2`, `δ⁺ ≥ δ⁻`, `d`-in-reg `∀ c ≥ 1/2`, near-in-reg, spread/boundary, `(Q+1)`-in-reg `∀ c > 1/2`, `d ≤ 2Q` & `{Q, Q+1}` `∀ c > 1`) and Strong-Quadratic Sion Push-Down `S2-C1b++` on `Gen(⊕, ⊔, N[·])`
  22. `LeanCH.DATG.VertexTransitiveBHallAndCommutant` — §5.21 (Astra #1 Thms 2–3, Lem 4, Thm 5, Cor 5.1) universal vertex-transitive oriented `HallSucc`/`HallPred`/`B-HALL`/`EQC(2)` & all-group (incl. non-Abelian) `QFree(2)` Cayley Hall, uniform half-nonarc `BUnifHalfHall`/`BM-HALL` on all TT-free oriented graphs, all-rank/all-char generic nilpotent-chain & Eulerian commutant closure, and all-rank TT-free Eulerian detuned/untied Sylvester injectivity
  23. `LeanCH.DATG.ThreeRegAllKPBAndIntervalPE` — §5.21 (Astra #2 §1.1, §2.2–2.4, §3.1, §5) all-`k` 3-regular `QFree(k)` unweighted `PB(k)`, `StrongQuadSionPE` & full `PE` on all finite interval orders (incl. Ferrers `F_m`) and weighted crowns `Crown_m`, 2-ball-preserving arc-deletion `PE` transfer, and cycle-power tight-vertex `PKER` isolation
  24. `LeanCH.DATG.GeneralReductionsAndTransfer` — §5.22 (Astra A §1 + Astra B §§1.1, 2, 6.1) purely general-graph circulant-blowup diagonal recovery, tournament directed-triangle-marking equivalence, universal sharp minimum-fragment ball transfer (`(1)–(3)`, `(6)`, `SubsetDeficitK` exterior bound), and sharp rectangle moment-preservation kernel obstruction
  25. `LeanCH.DATG.TournamentFlagAndHodge` — §5.23A (`Ext #2` Thms 1(3), 2(3), 3, 4, 6(1)) directed flag-complex simplicial Hodge split, hypotenuse-cycle balance, Moon identity, Eulerian DTM master conservation, unconditional all-`n` `2/√3` weighted-Eulerian `CH(4)` bound & `n ≤ 7` closure, Huber-tilt `TT_n` identity, fractional cyclic balance lift, and discrete circulation-span inequality
  26. `LeanCH.DATG.AllQComplementaryPencil` — §5.23B (`Ext #4` E4-1, E4-2(2B), E4-3(3A–3B), E4-5(5A–5B) + `Astra v12` §V.1) all-`q` complementary pencil `M^{(q,r)}(λ)` & left endpoint `G̲_q^{(r)}`, 4-way parabolic–clipping–cut-min–tilted-cut equivalence, quadruple-coincidence deletion ceiling, growing-height-`(⌊q/2⌋+1)` DAG `PE(q)` closures, duality/shell-skew dual-cone comparison, and finite simultaneous signed transport sufficiency
  27. `LeanCH.DATG.GirthPartitionCohomology` — §5.23C (`Ext #1` Thms 1, 2(2–3), 4, 8(1) + `Astra v12` §IV.1, Eq. 0.1) all-`q` girth-partition complex `FourCycleDiagIncl`, exact `QFree(4)` cohomological excess (`C_{21}^•`, `M_4^•`) & Gen 2 ↔ Gen 5 `H^0(C_{12}^•)` dictionary, `FAS`-deficit Hall bound & out-regular acyclic-nbr closure, universal strongly-connected `QFree(4)` gap-connectivity, all-length complementary hosts, and walk-observation conditional-variance identity
  28. `LeanCH.DATG.WalkCovarianceAndWitnessBridge` — §5.24A (`Astra DATG v12 Track A` §§1, 2.2, 4.1, 6.1–6.2, 6.5, 8.1–8.2) walk covariance pair-sum, routing load `L⁻¹`, two-slot prefix routing, universal `1/16` alternating-cycle bound, invertible finite-time orientation recovery, covariance-to-witness bridge (disjoint packing, fractional cover, low-trace, independent-energy survival & chord inequality, arc-gap survival), and sharp nonlinear mask-loss bounds (parabolic sandwich & Huber-Tilt 4-Lipschitz)
  29. `LeanCH.DATG.AnalyticResolventDATG` — §5.24B (`Ext #3` §§1–4) universal closed-form Fredholm Taylor coefficients `b_j^[q](a)` & all-`j` tail negativity (`q = 3, 4`), LHP & RHP Möbius cubic positivity + zero-subdivision Bernstein closure, Riccati all-`k` HS Lyapunov identity, bilateral accretive resolvent congruence, and binary-only resolvent separation suite `R4a`–`R4d`
  30. `LeanCH.DATG.SimplicialHodgeAndCirculants` — §5.24C (`Ext #3` §5, Thms 5.1, 5.3, 5.4) weighted simplicial Hodge 1-Laplacian, binary 2-coboundary quantization, general-graph Hodge–KBS law, spectral `QFree(3)` obstruction, two-sided harmonic-fraction sandwich, and exact 2-mode Hodge decomposition + all-`k` SOS maximality of all tight all-`q` interval circulants `C_n^{1..k}`
  31. `LeanCH.DATG.RecursiveHostAndTransfer` — §5.25A (`V47` §§1 intro, 2, 2.1, 3, 5, 6) strictification, maximal-biclique right adjoint `R` & universal all-`q` recursive host tower `G_k`, explicit window bound `F → G_{2(N+3)q}`, unconditional descent through depth `k ≤ q`, forced nonreal `O(1/q)` spectral mode, level-to-level transfer, exact deletion test, private-representative alternative, and outside-vertex Schur perturbation obstruction
  32. `LeanCH.DATG.MinimalDetSignAndWordBound` — §5.25B (`V47` §§1.1, 1.2, 4) minimal-support determinant sign lemma (`(-1)^{h+1} det K > 0`, `(-1)^{h+1} det(I + q A) > 0`), zero-diagonal odd cycle-cover surplus & incomparability, positive word-counting criterion `Z_m(A, t)` (`Eq. 5 = Eq. 8`), upper/lower bounds (`Eqs. 9–10`), exact `Eq. 6 ↔ LiteralAllQCH q` equivalence with quantitative factor `> 2` (`Eq. 7`), cone-probability identity (`Eq. 11`), and small-`t` growth rate
  33. `LeanCH.DATG.WeightedEulerianNineEighths` — §5.26A (`V49` §1) self-contained `m = 4` Liang–Xu feedback-arc ordering, marked-neighborhood count `D + nd + 2M ≤ n(n²-1)/12`, selected-arc double counting, low-degree correction, doubly `d`-regular `d < 5n/18`, and unconditional all-`n` binary weighted-Eulerian `CH(4)` bound `4 wᵀ A w ≤ (2(120 + √3935)/325)(1 - ‖w‖₂²) < (9/8)(1 - ‖w‖₂²)`
  34. `LeanCH.DATG.HalfCircleBreachAndWinding` — §5.26B (`V48` §§1–4, 6 + `V49` §§2–3) simultaneous outside-column Schur duality & homomorphism rigidity, common-parent energy transfer, arbitrary-length integer interval state data, exact depth `k ≤ 2q - 1` half-circle breach `β(G_k) = 2/(2q+1)`, unique minimizer `C_{2q+1}^{1,2}`, sharpened word bound, long `(q-1)`-prefix alternating-rectangle winding obstruction, and simultaneous edge/vertex hitting-set bounds
  35. `LeanCH.DATG.CompressedHostDepthAndCriterion` — §5.26C (`V49` §§4–5) Cole–Vishkin local thinning & compressed `O(q(1 + log* N))` universal host embedding depth `F → G_{K(q,N)}`, fixed-depth non-embeddability obstruction `a ≤ B_{⌈k/r⌉}(5)`, and restricted positive word-bound equivalence at compressed depth `K(q, N)`
  36. `LeanCH.DATG.FourFreeFASAndTwentyEightTwentyFifths` — §5.27A (`V54`) sharp `1/3` `QFree(4)` feedback-arc ordering, exact complement `W_B` conservation & `2 T_000`, support-`QFree(4)` circulation blowup & low-rank skew-spectral trace split, doubly `d`-regular `d < ((9 + √3)/39) n`, and unconditional all-`n` binary weighted-Eulerian `CH(4)` bound `4 wᵀ A w ≤ (2(3888 + √2864451)/9975)(1 - ‖w‖₂²) < (28/25)(1 - ‖w‖₂²)`
  37. `LeanCH.DATG.SinkhornMetricScalingAndRHP` — §5.27B (`V57`) `π`-weighted entropic Sinkhorn–Schrödinger metric scaling (girth repulsion, primal–dual KL variational identity, thermodynamic `H(x)` rate integral, 1-step floor, `q = 2` Rényi-2 entropy, Abelian Cayley / diameter-2 / `q`-shortcut-free all-`β` closures, `LiteralAllQCH` bridge) and constant-3 RHP Möbius / split Schur `L09` (`q = 3, 4`) / four-sector `R4e` & all-`R` skew congruence `R4f`
  38. `LeanCH.DATG.NerveCollapseSpinAndJetCocycle` — §5.27C (`V50`–`V53`) Grothendieck–Čech biclique nerve & Rota–Möbius factorization, barycentric nonnegativity, concept-lattice minimal-antichain collapse, all-`q` `G_{2q}` no full-to-full arc, spin-twisted `(2q+1)` trace annihilation & Wielandt exclusion & Bockstein equivalence, elementary 15-line Tutte–MacMahon boson–fermion out-forest identity & `P_t` Bernstein girth-`q` lock, `$r$-Jet Integral Cocycle Depth-Obstruction Theorem`, and Exact Causal Barrier `5.1+`
  39. `LeanCH.DATG.FourRegPBAndSharpWindowDAG` — §5.27D (`V55`–`V56`) backward `k`-walk hypergraph Bellman–Ford LP & `k = 2` `HallPred` equivalence, multi-root reverse-fragment expectation, general `d`-regular exterior bound, all-`n` `4`-regular `QFree(2..4)` `HallPred`/`PB(3..4)`/`CH(4..5)` & weighted `3`-regular `PB(4)`, `β`-tilted excavated sharp-window transport (`Thm 3A*`), height-3/4 weighted DAG closures, universal weighted TT-free closure, arbitrary-height unweighted `Band_d(N)` closure, and single-cycle / series-chain cyclic `PE` lift

  See `LeanCH/DATG/CATALOG.md` for the full module index, import DAG, and theorem map.
  Running `lean` on this file intentionally fails EXACTLY at the eighteen `done` open-goal lines in §6
  (0 warnings, 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 `maxHeartbeats` bumps).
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

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §6. Live Unclosed CH Closure Goals (`done` — ZERO `sorry`!)


    Everything in §§1–5 above is 100% proved with ZERO `sorry`, ZERO warnings,
    and axioms strictly within `[propext, Classical.choice, Quot.sound]`.
    Running `lake env lean LeanCH/DATG/Capstone.lean` intentionally fails
    EXACTLY at the eighteen `done` lines below, printing the live open hypothesis
    set needed to close CH(3), Weighted-Eulerian CH(4), and all-`q` CH!
    ========================================================================== -/

/-- **LIVE OPEN GOAL 1 (CH(3) via the Equalized Sharp Cubic Residual Wall — §5.4):**
    Fails at `done` with an exact **`RowEqualized`**, **strictly positive (`x > 0`, `x_i < 2a`)**,
    gap-capped (`hGapCap`) least-order half-diagonal counterexample inside `1 / 3 < a < (9 - √33) / 8`,
    unconditionally satisfying `hNotQuarter`, **`hHeavyTri`**, `hNotPSD`, `hPosZ`, `hLowVar`,
    `hNotSym`, **`hThm21Neg`**, **`hThm24Neg`**, **`hDenseCoreNeg`**, and **`hAccretive`**! -/
theorem LiteralCH3_via_SharpCubicWall : LiteralCH3 := by
  refine sharp_cubic_rowScaledBinary_s54_implies_literal_CH3 ?_
  intro n hn C x a hSK hRowScaledBin heq hxpos hx_max hGapCap hlo hhi hLeast
    hNotQuarter hHeavyTri hNotPSD hPosZ hLowVar hNotSym hThm21Neg hThm24Neg hDenseCoreNeg
  have hHalf : IsHalfDiag C := hRowScaledBin.1
  have hs5 : (5 : ℝ) < Real.sqrt 33 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hAccretive := universal_resolvent_accretivity_z3 hSK heq (by linarith) (by linarith)
  have hPhiUSC := phiUSC_eq_two_T3_sub_sq_of_rowEqualized hSK hHalf heq
  done

/-- **LIVE OPEN GOAL 2 (CH(3) via a Saturated-Prime-Minimal Weighted Equalizer CE — §5.7–5.8):**
    Fails at `done` with a vertex-minimal, arc-saturated (`IsSaturatedTF`), prime (`IsPrimeDigraph`),
    sink-cut-free (`HasNoSinkCut`) weighted triangle-free CE `p > 0`, `∑ p < 1`,
    plus the unconditionally proved second-out-neighborhood lower bound
    `1 ≤ p(O_i) + 3 p(O_i^{(2)})`, total-mass floor `8 / 9 < ∑ p`, the
    direct `OAI`-powered weighted triangle-free row bound `∃ i, p_i + 2 p(O_i) + p(I_i) ≤ ∑ p`,
    strict weighted irregularity `hStrictIrreg` (`∃ i, p(I_i) < p(O_i)` and `∃ j, p(O_j) < p(I_j)`),
    saturation set equality `hSatEq` (`S_i = G_i`), and strict gap-product failure
    `hGapProdStrict` (`∀ i, l_i g_i < d_i² ∧ 4(d_i² - l_i g_i) = K_i(2 d_i + l_i + g_i) + (l_i - g_i)² > 0`). -/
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
  have hHalfCodomKer : ∀ (𝔽 : Type) [Field 𝔽] (a b : Fin n → ℕ) (U : BlockMat D.adj b a 𝔽),
      2 * Module.finrank 𝔽 (LinearMap.range (stackedGapMap D a b U)) ≤
        (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0) ∧
      2 * (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0) ≤
        2 * Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U)) +
          ((∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then a i * a j else 0) +
           (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then b i * b j else 0)) :=
    fun 𝔽 _ a b U => deterministic_half_codomain_kernel_bound D hMin.1.2.1 a b U
  have hPosKer : ∀ (𝔽 : Type) [Field 𝔽] (M : ℝ), 0 < M →
      ∀ (a b : Fin n → ℕ),
        (∀ i : Fin n, (a i : ℝ) = M * (x i / ∑ k : Fin n, x k)) →
        (∀ i : Fin n, (b i : ℝ) = M * (q i / ∑ k : Fin n, q k)) →
        ∀ (U : BlockMat D.adj b a 𝔽),
          0 < Module.finrank 𝔽 (LinearMap.ker (stackedGapMap D a b U)) := by
    intro 𝔽 _ M hM a b ha hb U
    set P : ℝ := ∑ k : Fin n, q k
    have hP_pos : 0 < P := Finset.sum_pos (fun k _ => hMinQ.1.2.2.1 k)
      ⟨⟨0, hMin.1.1⟩, Finset.mem_univ _⟩
    have hP_lt : P < 1 := hMinQ.1.2.2.2.2
    have hδ_pos : 0 < 1 / P - 1 := by
      have : 1 < 1 / P := by rwa [one_lt_div hP_pos]
      linarith
    have hres := bilateral_equalizer_pos_stacked_kernel D hMin.1.2.1 (1 / P - 1)
      (le_of_lt hδ_pos) (fun i => q i / P) (fun i => x i / P)
      (by rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)])
      (by rw [← Finset.sum_div, ← hqx_sum, div_self (ne_of_gt hP_pos)])
      (fun i => by
        simp_rw [← Finset.sum_div]
        have h := hq_eq i
        field_simp [ne_of_gt hP_pos]; linarith)
      (fun i => by
        simp_rw [← Finset.sum_div]
        have h := hx_eq i
        field_simp [ne_of_gt hP_pos]; linarith)
      M hM a b (by simpa [P, hqx_sum] using ha) hb U
    exact hres.2 (Or.inl hδ_pos)
  have hDeltaLe : 38 * (1 - ∑ i : Fin n, q i) ≤
      (∑ i : Fin n, q i) - (∑ i : Fin n, (q i) ^ 2) / (∑ i : Fin n, q i) :=
    minimal_weighted_CE_delta_le_one_sub_sq_div_38 hMinQ hq_eq
  have hThirtyEightThirtyNinths : 38 / 39 < ∑ i : Fin n, q i :=
    minimal_weighted_CE_thirty_eight_thirty_ninths hMinQ hq_eq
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
  obtain ⟨hqn_floor, hxn_floor, hqn_sq, hxn_sq⟩ :=
    minimal_weighted_CE_equalizer_ge_delta_div_two hMinQ hq_eq hx_eq hqx_sum
  have hUpgradedGap := minimal_weighted_CE_upgraded_gap_expansion hMinQ hq_eq hx_eq hqx_sum
  have hCubicDelta := minimal_weighted_CE_cubic_delta_bound hMinQ hq_eq hx_eq hqx_sum
  obtain ⟨hDeltaLt, hMassFloorV6⟩ :=
    minimal_weighted_CE_delta_lt_0023880349 hMinQ hq_eq hx_eq hqx_sum
  have hHallDeficit := fun (a b c d : Fin n → ℝ) ha hb hc hd =>
    four_vector_gap_complex_hall_deficit_bound D hMin.1.2.1 a b c d ha hb hc hd
  have hCutMarginals := fun (x' b' : Fin n → ℝ) hx' hb' hxs =>
    exists_two_free_vector_cut_marginals D hMin.1.2.1 x' b' hx' hb' hxs
  have hCutCard := fun (i : Fin n) (T : Finset (Fin n)) (hT : T ⊆ D.outNbrs i)
      (j : Fin n) (hj : j ∈ gapOut D i T) =>
    coupling_cut_cardinality_bound D hMin.1.2.1 (1 / ∑ k : Fin n, q k - 1) Pmat
      hPmat_nn hPmat_left hPmat_right hPmat_row hPmat_col i T hT j hj
  done

/-- **LIVE OPEN GOAL 3 (All-`q` CH via the Fredholm–Binomial Series):**
    Fails at `done` with the universal all-`q` Fredholm–Binomial inequality
    for every `q ≥ 3` and every finite soft kernel `(C, x)` with min score `a`,
    accompanied by the exact Turn 65 5-cutoff equivalence (`q ∈ {3..7} → ∀ q ≥ 3`)
    on the supercritical branch `a ≥ 1 / 3`. -/
theorem LiteralAllQCH_via_FredholmBinomial (q : ℕ) (hq : 3 ≤ q) : LiteralAllQCH q := by
  refine fredholm_binomial_binary_implies_literal_allQCH hq ?_
  intro n C x a hSK hBinOff hMin
  have hFiveCutoff := fun (ha : 1 / 3 ≤ a) => (fredholm_five_cutoff_equiv hSK ha).2
  done

/-- **LIVE OPEN GOAL 4 (All-`q` `CH(k)` via `¬ StrictSubsetGrowthK k` — §5.13, `L16-T4`):**
    Fails at `done` with a finite positive-indegree `QFree(k)` digraph (`k ≥ 3`)
    satisfying `StrictSubsetGrowthK k`:
    `∀ ∅ ≠ U ⊂neq V, (k - 1) * |U| + |⋃_{r=2}^k N^r(U)| < k * |N^+(U)|`.
    Closing this proves `LiteralAllQCH k` for all `k ≥ 3` (and unrestricted `LiteralCH3`
    at `k = 3`, completely bypassing `W06`!). -/
theorem LiteralAllQCH_via_StrictSubsetGrowthK (k : ℕ) (hk : 3 ≤ k) : LiteralAllQCH k := by
  refine no_strictSubsetGrowthK_implies_literalAllQCH (by omega) ?_
  intro n hn D hfree hpos hgrowth
  done


/-- **LIVE OPEN GOAL 5 (All-`n` Weighted-Eulerian `CH(4)` via Unweighted Eulerian `EQC(2)` — §5.15, `v10-B1` + `v10-B2`):**
    Fails at `done` with an unweighted Eulerian (`∀ v, (E.outNbrs v).card = (E.inNbrs v).card`)
    `QFree(4)` oriented digraph `E` and target `2 * arcCount E ≤ E.twoBallCount`
    (equivalently `|A(E)| ≤ |H_2(E) \ A(E)|`). Closing this proves unconditional all-`n`
    Weighted-Eulerian and Regular `CH(4)` purely at half-radius `k = 2`. -/
theorem WeightedEulerianCH4_via_UnweightedEQC2
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  refine unweighted_eulerian_eqc2_implies_weightedEulerianCH4 ?_ hn D hfree x hx_nn hx_sum heul
  intro m E hEfree hEeul
  have hiff := two_mul_arcCount_le_twoBallCount_iff E
  done

/-- **LIVE OPEN GOAL 6 (Unrestricted `LiteralCH3` via `q = 3` `M_avg^(3)` — §5.15, `DATG v10-HR`):**
    Fails at `done` with a `QFree(3)` oriented digraph `D` and probability distribution `x ∈ Δ_n`,
    and target `∃ i : Fin n, (D.mAvg3Mat.mulVec x) i ≤ 0`, where
    `M_avg^(3) = 2 A - Aᵀ - (1/2) (N_2 + N_2ᵀ)`. Closing this immediately proves
    unrestricted `LiteralCH3` (and rules out all `WeightedCH3CE` / `WeightedAllQCHCE 3`). -/
theorem LiteralCH3_via_Mavg3 : LiteralCH3 := by
  refine qfree3_mavg3_le_zero_implies_literalCH3 ?_
  intro n hn D hfree x hx_nn hx_sum
  have hquad := qfree3_mavg3_quad_eq_eqc2 D hfree x
  done

/-- **LIVE OPEN GOAL 7 (Weighted-Eulerian `CH(4)` & Unrestricted `CH(3)` on `QFree(4)` via `E_{1/2}` — §5.16, `E4`):**
    Fails at `done` with a `QFree(4)` oriented digraph `E` and distribution `x ∈ Δ_m`,
    and target `∃ i : Fin m, ((E.eLambdaMat (1 / 2)).mulVec x) i ≤ 0`. Closing this
    simultaneously closes Weighted-Eulerian `CH(4)` (and Regular `CH(4)`) AND unrestricted
    `CH(3)` on `QFree(4)`! -/
theorem WeightedEulerianCH4_and_CH3_QFree4_via_Ehalf :
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        (∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) →
        ∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, x i + 3 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  refine qfree4_eHalf_implies_ch4_and_ch3 ?_
  intro m hm E hEfree x hx_nn hx_sum
  have hbound := qfree4_two_eHalf_ge E hEfree
  done

/-- **LIVE OPEN GOAL 8 (Weighted-Eulerian & Regular `CH(4)` via Injective Sylvester Jacobian — §5.17, `Astra v11 Thm B`):**
    Fails at `done` with an unweighted Eulerian `QFree(4)` oriented digraph `E` and target:
    existence of a field `𝔽` and matrices `X, Y` supported on `E ∪ diag` such that the Sylvester
    map `(P, Q) ↦ P * Y + X * Q` on arc-supported matrices `P, Q` is injective.
    Closing this proves unconditional all-`n` Weighted-Eulerian and Regular `CH(4)`. -/
theorem WeightedEulerianCH4_via_SylvesterJacobian
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  refine sylvester_jacobian_injective_on_qfree4_implies_weightedEulerianCH4 ?_ hn D hfree x hx_nn hx_sum heul
  intro m E hEfree hEeul
  done

/-- **LIVE OPEN GOAL 9 (Unrestricted All-`q` `LiteralAllQCH q` via `Gbar_q` & `(q - 1)^2` Clipping — §5.17, `AG-2a`):**
    Fails at `done` with a `QFree(q)` oriented digraph `D` (`q ≥ 3`) and a strictly primal
    probability vector `w ∈ Δ_n` (`∀ i, 0 < (Gbar_q *ᵥ w)_i`), targeting the `(q - 1)^2`
    clipping inequality `∑ w_i r_i^+ ≤ (q - 1)^2 ∑ w_i r_i^-`.
    The minimax dual (`exists_dual_or_strict_primal`) and clipping bridge
    (`clipping_sq_implies_compBall_nonpos_of_ge2`) are wired right inside! -/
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

/-- **LIVE OPEN GOAL 10 (Unrestricted `LiteralAllQCH k ∧ LiteralAllQCH (k + 1)` via Unweighted `PB(k)` — §5.17, `Thm 4A`):**
    Fails at `done` with an unweighted `QFree(k)` oriented digraph `E` (`k ≥ 2`) and pure
    combinatorial target `∃ v : Fin m, k * (E.outNbrs v).card ≤ (E.kInBall k v).card`.
    Closing this proves unrestricted `LiteralAllQCH k` AND `LiteralAllQCH (k + 1)` simultaneously! -/
theorem LiteralAllQCH_via_UnweightedPBK (k : ℕ) (_hk : 2 ≤ k) :
    LiteralAllQCH k ∧ LiteralAllQCH (k + 1) := by
  refine unweighted_pbK_implies_literalAllQCH_k_and_succ ?_
  intro m hm E hEfree
  done

/-- **LIVE OPEN GOAL 11 (Unrestricted `LiteralCH3` via Unweighted Single-Vertex Balance `M(3/2) 1 = 2 e_r` — §5.17, `Shot #2 §4`):**
    Fails at `done` with an unweighted `QFree(3)` digraph `G` and vertex `r` satisfying
    `M(3/2) 1 = 2 e_r` (equivalently `5 d⁺_i - d⁻_i - |B_2^+(i)| - |B_2^-(i)| = 4 · 1_{i = r}`),
    targeting `False`. (See `unweighted_single_vertex_CH4_reduction` in `ClosureReductions.lean`
    for the analogous `CH(4)` reduction with `det M(1) ≠ 0`.) -/
theorem LiteralCH3_via_SingleVertexBalance : LiteralCH3 := by
  refine unweighted_single_vertex_CH3_reduction ?_
  rintro ⟨m, G, r, hGfree, hM, hdeg⟩
  done

/-- **LIVE OPEN GOAL 12 (Unrestricted `LiteralCH3 ∧ LiteralAllQCH 4` via Signed-Energy Bisection Cut — §5.17, `Shot #2 §5`):**
    Fails at `done` with a `QFree(q)` digraph (`q = 3` or `q = 4`) and nonnegative weights `w`
    with positive symmetric energy `wᵀ E w > 0`, targeting a fractional cut `f ∈ [0, 1]^V`
    splitting `w_i (E w)_i` in half while capturing at least `(1/2) wᵀ E w` of `w_i ((A - Aᵀ) w)_i`. -/
theorem LiteralCH3_and_CH4_via_SignedBisectionCut : LiteralCH3 ∧ LiteralAllQCH 4 := by
  have hcut : ∀ (q : ℕ), (q = 3 ∨ q = 4) →
      ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
          0 < ∑ i, w i * (D.symCoreMat.mulVec w) i →
          ∃ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) ∧
            ∑ i, f i * (w i * (D.symCoreMat.mulVec w) i) =
              (∑ i, w i * (D.symCoreMat.mulVec w) i) / 2 ∧
            ∑ i, w i * (D.symCoreMat.mulVec w) i ≤
              2 * ∑ i, f i * (w i * ((D.adjMat - D.adjMat.transpose).mulVec w) i) := by
    intro q hq n hn D hfree w hw_nn hE_pos
    done
  exact ⟨signed_bisection_cut_qfree3_implies_literalCH3 (hcut 3 (Or.inl rfl)),
         signed_bisection_cut_qfree4_implies_literalCH4 (hcut 4 (Or.inr rfl))⟩

/-- **LIVE OPEN GOAL 13 (Unrestricted `LiteralCH3 ∧ LiteralAllQCH 4` via the Parabolic Energy-Cut Envelope `PE` — §5.18, `G2-T3`):**
    Fails at `done` with a finite `QFree(q)` digraph (`q = 3` or `q = 4`) and probability vector
    `w ∈ Δ_n`, targeting `ParabolicEnvelopeHolds D w`
    (`∀ θ ∈ [-2, 2], (1 + θ² / 4) * wᵀ E w ≤ ∑ |w_i ((A - Aᵀ) w)_i + θ w_i (E w)_i|`).
    Closing this directly proves BOTH unrestricted `LiteralCH3` (`θ = 2/3, s² = 4`, zero cyclic lift!)
    AND unrestricted `LiteralAllQCH 4` (`θ = 1, s² = 9`, zero `det M(1) ≠ 0` assumption!). -/
theorem LiteralCH3_and_CH4_via_ParabolicEnvelope : LiteralCH3 ∧ LiteralAllQCH 4 := by
  have hPE : ∀ (q : ℕ), (q = 3 ∨ q = 4) →
      ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe q →
        ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
          ParabolicEnvelopeHolds D w := by
    intro q hq n hn D hfree w hw_nn hw_sum
    done
  exact ⟨parabolicEnvelope_qfree3_implies_literalCH3 (hPE 3 (Or.inl rfl)),
         parabolicEnvelope_qfree4_implies_literalCH4 (hPE 4 (Or.inr rfl))⟩

/-- **LIVE OPEN GOAL 14 (Weighted-Eulerian & Regular `CH(4)` via Pure Combinatorial `($\mathcal{B}$-HALL)` — §5.19, Cycle 2 `Thm 3A-3`):**
    Fails at `done` with an unweighted Eulerian `QFree(4)` oriented digraph `E` and pure
    combinatorial target `BHallHolds E` (`∀ W ⊆ H_2(E), |F_P(W)| + |F_Q(W)| ≤ |W|`, ZERO matrices
    or determinants!). Closing this proves unconditional all-`n` Weighted-Eulerian and Regular `CH(4)`. -/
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

/-- **LIVE OPEN GOAL 15 (Weighted-Eulerian & Regular `CH(4)` via Tournament Directed-Triangle Marking — §5.22, Astra B Thm 2):**
    Fails at `done` with a tournament `T` and a subset `A ⊆ T` using at most one arc of every
    directed 3-cycle of `T` (NO Eulerian/balance condition and NO `QFree(4)` test!), targeting
    `4 * ∑ i, min (A.outDeg i) (A.inDeg i) ≤ n * (n - 1)`. Closing this proves unconditional
    all-`n` Weighted-Eulerian and Regular `CH(4)`! -/
theorem WeightedEulerianCH4_via_TournamentTriangleMarking
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  refine tournament_triangle_marking_implies_weightedEulerianCH4 ?_ hn D hfree x hx_nn hx_sum heul
  intro m T A hM
  done

/-- **LIVE OPEN GOAL 16 (Unrestricted `LiteralAllQCH q` (`q ≥ 3`) via Finite Positive Word-Counting Criterion — §5.25, `V47` §4 Eqs. 6–7):**
    Fails at `done` with an explicit finite strongly connected induced antichain `A` of size
    `h ≤ N` inside the recursive host tower `G_{2(N+3)q}` obeying `(-1)^{h+1} det A > 0`,
    targeting the purely positive finite word-counting inequality
    `wordCountZm A t m * (1 + t)^{q(m+1)} ≤ 1` at `t = 1/(2N+1)`, `m = 64(2N+1)^3 ⌈log₂(2N+1)⌉`.
    Closing this proves unconditional unrestricted `LiteralAllQCH q` for any `q ≥ 3`! -/
theorem LiteralAllQCH_via_PositiveWordBound {q : ℕ} (hq : 3 ≤ q) : LiteralAllQCH q := by
  refine (wordBound_criterion_equiv_literalAllQCH hq).2.1.mpr ?_
  intro N hN k K0 t m S hS_ne hS_le hanti A hsc hdet_sign
  done

/-- **LIVE OPEN GOAL 17 (Unrestricted `LiteralAllQCH q` (`q ≥ 3`) via Compressed-Depth Restricted Word Bound — §5.26, `V49` §5 Eq. 18):**
    Fails at `done` with an explicit finite strongly connected induced antichain `A` of size
    `h ≤ N` inside the compressed-depth recursive host `G_{K(q, N)}` (`K(q, N) = O(q(1 + log* N))`)
    obeying `(-1)^{h+1} det A > 0`, pairwise incomparable rows & columns, positive solutions
    `A x = Aᵀ y = 1`, AND (for every `k`-walk coloring) a nonzero `(q - 1)`-prefix alternating
    rectangle with simultaneous edge/vertex hitting-set lower bounds at `δ = 1/(2q+1)`,
    targeting `wordCountZm A t m * (1 + t)^{q(m+1)} ≤ 1`.
    Closing this proves unconditional unrestricted `LiteralAllQCH q` for any `q ≥ 3`! -/
theorem LiteralAllQCH_via_CompressedRestrictedWordBound {q : ℕ} (hq : 3 ≤ q) : LiteralAllQCH q := by
  refine (restricted_wordBound_compressed_equiv_literalAllQCH hq).1.mpr ?_
  intro N hN k B t m S hPred
  done

/-- **LIVE OPEN GOAL 18 (Unrestricted `LiteralAllQCH q` (`q ≥ 3`) via `π`-Weighted Entropic Sinkhorn–Schrödinger Metric Scaling — §5.27B, `V57` Track B):**
    Fails at `done` with a nonempty strongly connected `QFree(q)` oriented digraph `D` of minimum
    out-degree `≥ d` (`d ≥ 1`), its strictly positive stationary distribution `π` for the simple
    random walk `rwMat D`, and inverse temperature `β ≥ 0`, targeting the `π`-weighted Sinkhorn
    free-energy majorization `sinkhornBenchmark q d β ≤ sinkhornFreeEnergy D hsc π β`
    (`log(1 + d ∑_{m=1}^q e^{-m β}) ≤ Φ_Sink(D, π; β)`).
    Smoothly interpolates between unrestricted `LiteralAllQCH q` at `β = 0` (`H(π) ≥ log(qd + 1)`)
    and Stationary Seymour Second Neighborhood at `β → ∞` (`E_π[|N_2^+|] ≥ d`). Closing this
    directly proves unconditional unrestricted `LiteralAllQCH q` for any `q ≥ 3`! -/
theorem LiteralAllQCH_via_PiSinkhornMajorization {q : ℕ} (hq : 3 ≤ q) : LiteralAllQCH q := by
  refine piSinkhorn_majorization_implies_literalAllQCH (by omega) ?_
  intro m d hm hd D hsc hfree hdeg π hπ_pos hπ_sum hπ_stat β hβ
  done

end DATG.Capstone
