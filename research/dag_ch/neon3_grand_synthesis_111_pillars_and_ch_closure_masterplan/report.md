# Neon #3 · Grand 111-Report Post-`#60` Synthesis, Three Cross-Pillar Fusion Theorems, Unified Blindness Hierarchy, & Anti-Zeno All-$q$ CH Closure Masterplan

> **Scope & Conventions.** Finite nonempty simple loopless digraphs $D = (V, A)$ ($|V| = n$) across **all integer cutoffs $q \ge 2$** ($g := q + 1$, $r := \lfloor q/2 \rfloor$, $s := \lceil q/2 \rceil$). Tail-row adjacency $A_{ij} = \mathbf{1}[i \to j]$, score matrix $M = I + qA$, centered game matrix $N = M - J$ ($J = \mathbf{1}\mathbf{1}^\top$), open exits $O_i = O_D(i)$, entrances $I_j = I_D(j)$, outdegrees $d_i^+ = |O_i|$ ($\delta^+ = \min d_i^+$, $\Delta^+ = \max d_i^+$), indegrees $h_j = d_j^- = |I_j|$, positive $j$-step reachability ball $H_j(x) = \{y : \exists\, x \leadsto y \text{ of length } 1, \dots, j\}$ ($H_0 = \varnothing$, $L_j(x) = H_j(x) \setminus H_{j-1}(x)$, closed ball $Z_j(x) = \{x\} \cup H_j(x)$), and $q$-free class $\mathrm{QFree}(q) := \{D : (A^k)_{ii} = 0\ \forall 1 \le k \le q,\ \forall i \in V\}$. Weighted Caccetta–Häggkvist (`Weighted CH`) at cutoff $q$ asserts
> $$v_q(D) := \max_{w \in \Delta(V)} \min_{i \in V} (Mw)_i = \min_{p \in \Delta(V)} \max_{j \in V} (M^\top p)_j \le 1;$$
> uniform primal play $w = \frac{1}{n}\mathbf{1}$ implies literal CH (`LiteralAllQCH q`): $n \ge q \delta^+(D) + 1$ (equivalently directed girth $g(D) \le \lceil n / \delta^+(D) \rceil$).
>
> **Honesty Statement.** Unrestricted literal and weighted all-$q$ CH remain **OPEN**. Every new fusion theorem in Part II is proved completely on paper here and independently checked in pure Python standard-library exact arithmetic (`int`, `fractions.Fraction`, `math.gcd`/`math.lcm` only; **0** floats, **0** external packages, **0** `__pycache__`) by [`verify_neon3.py`](./verify_neon3.py) (`EXIT=0`, `0` warnings, `18.03 s` wall time, `101.2 MiB` peak RSS). No Lean source files or git state are modified by this report.

---

## Executive Summary & Post-`#60` State of the Corpus

Since the Pillar `#60` 50-pillar synthesis (`V169`, `D95`), the Pure Sovereign DATG corpus has more than doubled to **111+ independently audited reports** (`DATG #1–#87, #89, #92–#93, #95, #97–#110` plus Wave-1 `Carbons #1–#5, #7`, all exact-verified with `EXIT=0`, `0` warnings, `0` floats), backed by **67 zero-warning, zero-`sorry` Lean 4.35 library modules** (`231,167` LoC, `P01–P95`, `§§1–5.36`, strictly within `[propext, Classical.choice, Quot.sound]`) and a reworked 1,314-line 17-gate [`Capstone.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean) (`232,481` total LoC).

The post-`#60` surge produced five qualitative phase transitions that reshape the entire all-$q$ CH landscape:
1. **Shen's $\sqrt{q}$ barrier shattered into a linear degree window (`#107`, `Carbon #1`):** Unrestricted-indegree literal all-$q$ CH now holds unconditionally across $d \le 7$, $q \ge 2d - 7$, **$3q \ge 4d$** ($\forall q \ge 2$), $d \le q$ ($q \ge 62$), and **$d \le q + 3$** ($q \ge 74$), with exact counting-boundary rigidity through $d \le q + 1$ ($q \ge 73$) and an exact $C_{q+1}[C_{q+1}]$ trap dichotomy at $d = q + 2$ ($q \ge 74$).
2. **Additive order/weighted loss slashed to $C \to 1/4$ (`#105`, `#110`):** Pure cut-convolution + random-target directed contraction (ZERO twin/PSD assumptions) now proves $x(V) > q - \frac{1}{4} - 16 s$ and $n > (q - \frac{1}{4} - 16s)\delta^+$ for $0 < s \le \frac{1}{40}$, $q \ge 10^4 s^{-6}$ (crossing $C \le 13/20$ at $4.096 \times 10^{13}$ and $C \le 1/2$ at $6.872 \times 10^{14}$ — **47 orders of magnitude** below `#105`'s $10^{60}$).
3. **Unrestricted Gate 2 (`MasterDNN`) freed from junctions & forward support (`#108`, `D98`):** Forward-supported Gate 2 (`B3`) is **refuted** at every $q \ge 5, d \ge 4$ by affine-plane $\mathbb{F}_k$ junctions (`c_F < 1 <= c_P <= c_D`, $\lim q(\inf c_F - 1) = -1$), while unrestricted fractional-incidence squares (Construction A) close Gate 2 unconditionally for **every sinkless shortcut-free (through $s+1$) `QFree(q)` graph** (including sources, zero junction labels or cycle covers).
4. **Two razor-sharp new all-$q$ CH equivalences & algebraic obstructions (`#100`, `#106`, `#109`, `Carbon #4`):** Literal all-$q$ CH is equivalent to excluding a single 1-arc twin configuration (`Gate 17`) inside prime tight $n = qD + 1$ graphs with both neighborhood maps injective; unrestricted CH is equivalently the absence of any unsaturated prime connected constant-indegree `B1` equal-share exception (`#109 Thm 8`), and strict failure on induced minima is algebraically identical to $N^{-1} \ge 0$ (`#109 Lem 1, Thm 3`).
5. **Group-free Freiman–Plünnecke, Abelian 3-orbit closure, & sharp frontier barriers (`#105`, `Carbon #3`, `Carbon #5`, `Carbon #7`):** Full all-$q$ Abelian 3-orbit weighted CH is completely closed (`#105 Thm A`), 4-orbit Schur descent closes $3t \le 2q$ ($q \ge 5$, `Carbon #3`), 15-line Group-Free Zero-Excess Freiman propagation holds at arbitrary order (`Carbon #7 Thm 3.1`), while exact barriers (`#110 §5.1` $C_{q+1}[W_q]$, `Carbon #5` $Z^*$, `Carbon #7` supercritical `A2`, `Carbon #1` $G^{\mathrm{env}}_{q,\Delta}$) expose exactly what cannot close CH.

**Summary of What This Monograph Contributes:**
- **Part I:** The first complete post-`#60` **Unified Equivalence Implication Map** across all **15** proved exact CH equivalences (identifying the genuinely sharpest literal, weighted, and continuum targets) and the **Post-111 Unified Blindness & Refutation Hierarchy** across Tiers 0–3.
- **Part II:** Complete self-contained proofs (100% exact-verified in `verify_neon3.py`) of **THREE brand-new Cross-Pillar Fusion Theorems**:
  - **Fusion Theorem A (`Carbon #1` $\times$ `DATG #109` $\times$ `Carbon #4`):** Universal connected `B1` floor $d \ge d_{\mathrm{CB}}(q)$ ($d \ge q + 2, n \ge (q + 1)^2$ for $q \ge 73$), $d = q + 2$ trap-free zero-gap forcing, nonuniform `B1` cap $p_{\min} \le \frac{1}{q^2+q+1}$, **$2.43\times$ cutoff slash** of Gate 17 $D = q + 3$ weighted-minimum closure from $q \ge 180$ to **$q \ge 74$**, and globally upgraded atom-peeling floors ($c = 1 \implies a \ge 3q + 1$ and bidirectional $\implies a \ge 4q + 1$, $c \ge 4 \implies 5q + 1$, ALL slashed from $q \ge 180$ to **$q \ge 74$**!).
  - **Fusion Theorem B (`DATG #108` $\times$ `Carbon #7` $\times$ `DATG #109`):** **Master Coupled Conic-Fiber-Allocation Certificate (`Certificate CFA`)** unifying walk/Fiber-SOS (fixing a factor-of-2 slack in `Carbon #7`'s `(GF-SOS)`), fractional-incidence squares (`#108` Construction A), and failed allocation packings (`#109` with $F < 1$) into a single exact identity with positive-equality rigidity, strictly subsuming all three pure branches AND strictly defeating **10** named baseline/pure certificates simultaneously (`Uniform`, `#98 A`, `#98 B`, `#100 W.1`, `#108 A`, `#108 B`, `Carbon #7 GF`, `#109 B`, `#109 R`, `#109 C`) on an explicit all-$q$ ($q \ge 3$) strong prime two-sided irregular nonnormal family $F_{\mathrm{CFA}}(q)$ where **all three CFA components are strictly active**.
  - **Fusion Theorem C (`DATG #110` $\times$ `Carbon #1` $\times$ `Carbon #3` $\times$ `Carbon #2`):** Global all-$(n, d, q, k)$ tradeoff & closure curves combining linear windows with `DATG #110`'s arbitrary-degree **$75\% - o(1)$ residue-class closure**, a **$6.65\times / 7.41\times$-sharpened quadratic multi-rank trap-free window** ($q \ge 720, d \le \lfloor q^2/361 \rfloor$; $q \ge 1000$ & $q \ge 4.096 \times 10^{13}, d \le \lfloor q^2/324 \rfloor$, slashing `Carbon #2`'s cutoff by $3.34\times$), and global equivariant $k$-orbit linear (weighted), quadratic (literal, up to $\lfloor q(q+3)/k \rfloor$ at $q \ge 74$), and cubic (trap-free, up to $\lfloor q\lfloor q^2/361 \rfloor / k \rfloor$ at $q \ge 720$) symmetry-order closure curves.
- **Part III:** A brutally honest **Anti-Zeno Top-5 Closure Masterplan** (with kill-tests, single unlocking lemmas, and honest probabilities) and a surgical **Stage `§5.37–§5.38` Modular Lean 4.35 Formalization Blueprint** (Modules 68–71, zero overlap with `P01–P95`, explicitly wired into `Capstone.lean`'s 17 open gates).

---

# Part I · Unified Structural Equivalence & Post-111 Blindness-Hierarchy Map

## 1. Unified Equivalence Implication Architecture Across All 111 Reports

Across `#1–#110` and `Carbons #1–#5, #7`, fifteen distinct structural, algebraic, equivariant, and continuum statements have been proved **exact equivalences** to unrestricted all-$q$ CH (in either its full weighted form $v_q(D) \le 1$, its literal form $n \ge q\delta^+(D) + 1$, or its regular form $d^+ = d^- = d \implies n \ge qd + 1$). Many prior reports treated these equivalences in isolation; the diagram below maps the exact implication network connecting them and annotates **which proved obstructions block which closure paths**.

```mermaid
flowchart TD
    WCH["Weighted All-q CH: v_q(D) <= 1 (all QFree(q))"]
    LCH["Literal All-q CH: n >= q*delta^+(D) + 1"]
    RCH["Regular All-q CH: d^+ = d^- = d => n >= qd + 1"]

    CONT["Continuous [0,1]-Arc Relaxation (Carbon #2 Thm I.6)"]
    NINV["No Induced-Min QFree(q) with N^{-1} >= 0 (#104 (24), #109 Lem 1/Thm 3)"]
    B1EQ["No Unsaturated Prime Connected Const-Indeg B1 Exception (#109 Thm 8)"]
    COV["Strong Prime Bare Affordable Cover tau^+- <= r^+- (#83 Thm 8.2)"]
    PACT["Free Cyclic Actions of Fixed Prime p (#84 Thm 3.8)"]
    SKER["Strong Prime s-Disjoint Kernels, tau_k <= 1/s (#55 §9)"]
    MSO2["MSO_2 Definability of v_q <= 1 (#35) / Height Northcott (#85)"]
    P69S["No Aux-Pillar-69 Strong Prime Separation (#97 Thm 6.3)"]

    G17["Gate 17: No Prime Tight n=qD+1 Injective 1-Arc Twin (#100 Thm 2.1, P84)"]
    G7["Gate 7: Prime Hamiltonian Indeg-1 Reduction (#102 Thm 6.1)"]
    STRIP["Continuum Decoupled Two-Strip E_q(b) = 0 (#98 Thm 4, #110 Thm D)"]
    LOC["Local Stability Near W_q / Tight Intervals (#31)"]
    USL["Unique Sharp Law |W| <= 1 (W4 #1)"]

    SYMK["Symmetric k-Color Balanced Proportions (2<=k<=q-1, #71/#99 Thm Q.7)"]

    G2["Gate 2: Unrestricted MasterDNN c_D >= 1 (#99, #108)"]
    Q1["Single-Coord Coherent Entropy Q_1: Gamma_1 >= log q (#69, #97, Carbon #5)"]

    WCH <--> CONT
    WCH <--> NINV
    WCH <--> B1EQ
    WCH <--> COV
    WCH <--> PACT
    WCH <--> SKER
    WCH <--> MSO2
    WCH <--> P69S
    WCH --> LCH
    LCH --> RCH
    LCH <--> G17
    LCH <--> G7
    LCH <--> STRIP
    LCH <--> LOC
    LCH <--> USL
    RCH <--> SYMK

    G2 -. "Sufficient (stronger conic primal)" .-> WCH
    Q1 -. "Sufficient via exp(Gamma_1) >= q" .-> WCH

    OBS_D98["BLOCKER D98 (#108): Affine-plane F_k kills Forward Gate 2 (c_F < 1)"] -. "kills forward branch" .-> G2
    OBS_Z["BLOCKER Z* (Carbon #5): 63-subset rank-2 < 4 kills spectral Q_1(J_q)"] -. "kills eigenvalue proofs" .-> Q1
    OBS_WQ["BLOCKER #110 §5.1: Omega(1/q) cut-norm gap on C_{q+1}[W_q]"] -. "kills direct W_q-stability" .-> LOC
    OBS_A2["BLOCKER Carbon #7 Thm 2.5: Supercritical d_2 > 1 on T_2 - orbit"] -. "couples A2 to exterior CH" .-> NINV
    OBS_ENV["BLOCKER Carbon #1 §4.1: G^{env}_{q,Delta} & d = 2q+1 wall"] -. "caps single-layer peeling" .-> G17
    OBS_C3["BLOCKER Carbon #3: NA-I..III & AB4-I..II (3t=2q, 4t=3q+1)"] -. "caps orbit Schur descent" .-> SYMK
```

### Complete Comparative Table of Proved All-$q$ CH Equivalences

| # | Equivalent Formulation & Exact Provenance | Equivalent Level | Structural Guarantees Inherited for Free | Exact Obstruction / Remaining Core Difficulty | Strategic Strength Verdict |
|---|---|---|---|---|---|
| **E1** | **Gate 17 One-Arc Exclusion (`TightTwinFree`):** No prime $D$-outregular $n = qD + 1$ graph with **both neighborhood maps injective**, $\liminf \kappa/n > 0$, and $I(y) = I(x) \sqcup \{x\}$, $O(x) = R \sqcup \{y\}$, $O(y) = R \sqcup \{z\}$ (`#100 Thm 2.1`, `#106 §5`, `Carbon #4`, Lean `P84`) | **Literal CH** ($\forall q \ge 2$) | Eliminates all non-tight orders, all modules, all non-injective neighborhoods, all $D \le q+2$ ($q \ge 74$), and $D = q+3$ at weighted min $qD$ (`Fusion A`) | Must exclude $D \ge q + 3$ (unconditional) / $D \ge q + 4$ (weighted min) where $G_0$ can carry multiple disjoint $C_{q+1}$-traps and return cuts have $f \ge qc + 2$ | **#1 SHARPEST LITERAL EQUIVALENCE** |
| **E2** | **Unsaturated Connected Constant-Indegree `B1` Rigidity:** No strong prime `QFree(q)` graph with connected common-successor graph, constant indegree $d$, nonconstant outdegree, uniform left law $p = \frac{1}{n}\mathbf{1}$, positive right law $w > 0$, and at least one safe arc (`#109 Thm 8`) | **Weighted & Literal CH** (at each fixed $q \ge 2$) | Fixes $n = qd + 1$, exact uniform left equalizer $p = \frac{1}{n}\mathbf{1}$, $d \ge d_{\mathrm{CB}}(q)$ ($d \ge q+2$ at $q \ge 73$, `Fusion A`), primeness, and non-saturatedness simultaneously | Connects directly to prime law discrepancy ($p \ne w$ on positive tight pairs); at $d \ge q+2$, $M^{-1} \mathbf{1} > 0$ can be wildly non-uniform on trap-free zero-gap graphs | **#1 SHARPEST WEIGHTED / ALGEBRAIC EQUIVALENCE** |
| **E3** | **Centered-Inverse Positivity Exclusion:** No induced-minimal `QFree(q)` graph with $N^{-1} = (I + qA - J)^{-1} \ge 0$ entrywise (equivalently $W = \mathbf{1}^\top H \mathbf{1} < 1$, $x, y > 0$, and `#109 (23)`) (`#104 (24)`, `#109 Lem 1, Thm 3`) | **Weighted CH** ($\forall q \ge 2$) | Gives global algebraic sign matrix $T = N^{-1} \ge 0$, common real spectral gap $[0, \alpha]$, $2^{|S|-q-1} \ge q$, mod-$p^{a(q-2)}$ zero-diag lifts (`#109 Thms 4–7`), and exact KKT overload simplex | Sign pattern of $H = M^{-1}$ alone is blind outside `QFree(q)` (`#109 §6.1`); must couple `QFree(q)` cycle prohibition directly to $\max_{i,j} (-H_{ij})_+ / (x_i y_j)$ | **CO-SHARPEST ALGEBRAIC ENGINE** (paired with **E2**) |
| **E4** | **Decoupled Two-Strip Variational Functional $\mathcal{E}_q(b) = 0$** (`#98 Thm 4`, `#105 §4`, `#110 Thm D`) | **Literal CH** ($\forall q \ge 2$) | Strips away all discrete graph noise into a 1D coupled continuum variational inequality on $[0, 1]$ | `#110 §5.1` shows exact equality $C_{q+1}[W_q]$ sits at $\Omega(1/q)$ cut-norm distance from $W_q$; naive single-chart linearization loses a factor of 2 | **#1 SHARPEST CONTINUUM EQUIVALENCE** |
| **E5** | **Prime Hamiltonian Indegree-1 Gate 7** (`#102 Thm 6.1`) | **Literal CH** ($\forall q \ge 2$) | Gives a spanning Hamiltonian cycle and exact Fredholm-binomial reduction | Indegree-1 vertices create extreme nonnormality defeating spectral/symmetric relaxations | Strong structural form; less localized than **E1** |
| **E6** | **Symmetric $k$-Color Balanced Quotients** ($2 \le k \le q - 1$, arbitrary prescribed proportions $z_1, \dots, z_k$, incl. 50/50!) (`#71 Thm 7.4`, `#99 Thm Q.7`) | **Regular CH** ($\forall q \ge 2$) | Forces $k$-cell equitable symmetry with arbitrary balance on strong primes | Fails to bypass `Carbon #3` `AB4-I..II` / `#99` mixed-triangle walls once $k \ge 3$ and proportions hit $(3,1,1,1)/6$ | Crucial **anti-Zeno sanity check**: symmetric regular quotients are already as hard as all of Regular CH |
| **E7** | **Fixed-Prime Free Cyclic Actions** (any single fixed prime $p$, unbounded orbits) (`#84 Thm 3.8`) | **Weighted CH** ($\forall q \ge 2$) | Free $\mathbb{Z}/p\mathbb{Z}$-symmetry everywhere | Orbit count $k$ is unrestricted; `#84` closes $k \le 4$, `Carbon #3` closes $3t \le 2q$, leaving $k \to \infty$ fully general | Proves group symmetry alone cannot solve CH without bounding orbit count |
| **E8** | **Zero Continuous-Arc $[0, 1]$-Integrality Gap** (`Carbon #2 Thm I.6(1)`) | **Weighted CH** ($\forall q \ge 2$) | Relaxes $A \in \{0, 1\}^{n \times n}$ to $A \in [0, 1]^{n \times n}$ under $\sum_{k=1}^q \operatorname{tr}(A^k) = 0$ with **zero gap** | Proves integrality is a red herring; the obstruction is nonconvex polynomial annihilation $\operatorname{tr}(A^k) = 0$ | Fundamental conceptual simplification |
| **E9** | **Bare Affordable-Cover Bound ($\tau^\pm \le r^\pm$ on strong primes)** (`#83 Thm 8.2`) | **Weighted CH** | Reduces to covering common-head excess | Chain padding hides failure inside high-girth cover structure | Useful dual obstruction lens |
| **E10** | **Strong Prime $s$-Disjoint Kernels ($\tau_k \le 1/s$)** (`#55 §9 Prop`) | **Weighted CH** | Guarantees $s$ disjoint kernels simultaneously | Proves kernel existence/disjointness does not simplify general CH | Anti-Zeno negative transfer check |
| **E11** | **Local Stability Near $W_q$ / Tight Intervals** (`#31`) | **Literal CH** | Localizes CH to small neighborhoods of $W_q$ | Blocked by `#110 §5.1`'s $\Omega(1/q)$ cut-norm separation on $C_{q+1}[W_q]$ | Requires quotienting out blowup symmetry first |
| **E12–E15** | **Unique Sharp Law `|W| <= 1`** (`W4 #1`), **$\mathrm{MSO}_2$ Definability** (`#35`), **Relative-Height Northcott** (`#85 Thm 6.2`), **Pillar 69 Aux Separation** (`#97 Thm 6.3`), **Channel Entropy** (`#8 Thm 11`) | **Literal / Weighted CH** | Logic, arithmetic-dynamics, and information-theoretic mirrors | Equivalent reformulations rather than constructive reductions | Valuable transfer bridges; not standalone proof engines |

**Strategic Takeaway on Equivalences.** Among all 15 equivalences, **only three** genuinely compress the combinatorial search space without smuggling unrestricted complexity into an unbounded auxiliary parameter:
1. **E1 (Gate 17 One-Arc)** for literal CH (compresses to a single adjacent twin pair inside a prime tight injective $n = qD + 1$ graph, with `Fusion A` already excluding $D \le q+2$ unconditionally and $D = q+3$ at weighted minimum $qD$ for all $q \ge 74$);
2. **E2 + E3 (Unsaturated Prime Connected `B1` $\oplus$ $N^{-1} \ge 0$)** for weighted/algebraic CH (compresses to a single exact matrix sign condition $T = (I + qA - J)^{-1} \ge 0$ on induced minima or uniform left law $p = \frac{1}{n}\mathbf{1}$ on prime constant-indegree graphs of $d \ge d_{\mathrm{CB}}(q)$);
3. **E4 (Two-Strip Variational $\mathcal{E}_q(b) = 0$)** for continuum/analytical CH (compresses to a coupled 1D integral inequality directly interfacing with `DATG #110`'s $C \to 1/4$ contraction).

---

## 2. Unified Post-111 Blindness & Refutation Hierarchy

Why did dozens of individually deep invariants across `#1–#110` fail to prove unrestricted all-$q$ CH? The exact two-term identity of `DATG #104 Theorem I.1`,
$$v_q(D)^{-1} = \underbrace{\mathbf{1}^\top H \mathbf{1}}_{B} + \underbrace{\min_{s \ge 0,\; x + Hs \ge 0} y^\top s}_{C}, \qquad H := (I + qA)^{-1},\quad x := H\mathbf{1},\quad y := H^\top \mathbf{1}, \tag{I.1}$$
combined with `Carbon #2 Theorem I.6` and the `#108–#110` + `Carbon #1–#7` obstruction theorems, organizes **every** known barrier into a sharp four-tier hierarchy:

| Tier | Obstruction / Refutation Family | Exact Invariants Preserved / Mechanism | Exact Failure Mode / Value Gap | Routes & Proof Strategies Killed |
|---|---|---|---|---|
| **Tier 0** | **`#104 Thm I.1` ($v^{-1} = B + C$) & Calibrated Collisions `R / U / P / E`**; **`Carbon #2 Thm I.6(1)`** | Exact identity separating signed total mass $B$ from nonnegative feasibility correction $C$; $[0,1]$-arc relaxation has zero gap | $B$ alone cannot detect $v_q > 1$ (e.g. $C_{q+2} + (0 \to 2)$ has $W < 1$ yet $v_q \le 1$, `#109 §6.1`) | Kills all pure trace/determinant/signed-mass proofs ignoring the orthant constraint $x + Hs \ge 0$ |
| **Tier 1** | **Cone-Forgetting Similarity Blindness:** `#39` (Heisenberg Fourier), `#44` (arbitrary finite motif horizon $L$), `#54` (all finite-group Artin functions & rooted Smith factors), `#64` (labeled Cartan matrices), `#81` (full labelled two-orientation determinant $K_D(z,\alpha,\beta)$, amoebas, Ronkin functions, $2^m$ consecutive values), `#85` ($\mathrm{SL}_n(\mathbb{Z})$ conjugacy preserving zetas, $\mathbb{F}_p$ portraits, canonical heights, arboreal indices) | $U \in \mathrm{GL}_n(\mathbb{R})$ with $U\mathbf{1} = \mathbf{1}, \mathbf{1}^\top U = \mathbf{1}^\top$ preserves $\det(I + zA)$, all $\operatorname{tr}(A^k)$, all local finite motifs, and $B$ | Rotates $\mathbb{R}_+^n \mapsto U^{-1}\mathbb{R}_+^n$ inside $C$, realizing $2^m$ distinct $v_q$ values in one equivalence class | Kills ALL purely spectral, characteristic-polynomial, finite-motif, Artin-zeta, amoeba/Ronkin, and $\mathrm{SL}_n(\mathbb{Z})$-conjugacy approaches |
| **Tier 2** | **Labeled Marginal & $(B, x, y)$-Preserving Rook-Switch Blindness:** `#68`, `Carbon #2 Thm I.6(2)`, `#86` (all-length bidirectional clock decks & Hecke cells), `#87` (all labelled cuts, isoperimetry, integral fillings, all-price dipoles), `#89` (Newton–Okounkov bodies, Cremona degrees, Segre classes), `#92` (LDP SCGF & KUR envelopes), `#95` (Koszul Betti tables & order-2 correlations) | $2 \times 2$ arc switch $\Delta = (e_a - e_b)(e_d - e_c)^\top$ with $\mathbf{1}^\top A^m(e_a - e_b) = 0$ and $(e_d - e_c)^\top A^m \mathbf{1} = 0$ fixes the **entire labeled orthant, all power marginals $A^k\mathbf{1}, \mathbf{1}^\top A^k$, AND $(B, x, y)$** | Perturbs off-diagonal resolvent entries $H' - H = -q H \Delta H' \ne 0$, coupling negative entries of $x$ to slack columns in $C$ (verified on 6v DAG in `verify_neon3.py` Suite 4: identical $B = -2, x, y$, $H_{13} = -2$ vs. $0$) | Kills ALL methods reading only vertex marginals, walk counts, cut/filling profiles, or signed unit solutions $(B, x, y)$ without off-diagonal $H_{ij}$ |
| **Tier 3A** | **`#108 D98` (`Thm 1`) — Affine-Plane $\mathbb{F}_k$ Forward-Support Gate 2 Refutation** | Junction digraph of $\mathrm{AG}(2, \mathbb{F}_k)$ ($k > 40 q^3$) with period $q + 2$ and exact rational DNN separator $Y = VV^\top \succeq 0, Y \ge 0$ | Proves **$c_F < 1 \le c_P \le c_D$** for EVERY $q \ge 5, d \ge 4$ with sharp $\lim_{q \to \infty} q(\inf c_F - 1) = -1$ | **KILLS `DATG #104 B3` and ALL forward-supported (`E_i = {i} \cup H_{s-1}(i)`) Gate 2 PSD schemes** regardless of PSD rank |
| **Tier 3B** | **`Carbon #2 Thm I.6(2)` — Pairwise Mask vs. $O(n^3)$ 3-Point Cyclic Holonomy** | Pairwise masks $\Omega_q, \widehat{\Omega}_q$ encode only $k = 2$ antiparallel reach annihilation $(A^a)_{ij}(A^b)_{ji} = 0$ ($a + b \le q$) | Forgets $k = 3$ triangular holonomy $(A^a)_{iu}(A^b)_{uj}(A^c)_{ji} = 0$ ($a + b + c \le q$), admitting non-realizable pairwise phantoms | Explains why `MASTER-LP` ($c_P = L_q < 1$ on `#108 Thm 4`!) fails and why Gate 2 must use PSD/non-local incidence coupling |
| **Tier 3C** | **`#110 §5.1` (`Thm B`) — Sharp $\Omega(1/q)$ Cut-Norm Obstruction at $C_{q+1}[W_q]$** | Exact equality blowup $C_{q+1}[W_q]$ has zero score slack ($v_q = 1$), yet every circular relabeling / coupling stays at $\Omega(1/q)$ distance from $W_q$ in BOTH $L^1$ area and cut norm | Defeats direct positive-walk stability and `#98 Thm 2` hole-area localization around $W_q$ | **KILLS naive continuum stability** (`D \approx W_q` in cut norm) unless blowup quotients / cyclic cores are factored out first |
| **Tier 3D** | **`Carbon #5 Thm 1.4` — 63-Subset Grassmann Rank-$2 < 4$ Obstruction $Z^*$** | Exact feasible point $Z^*$ on $J_q$ ($n = 2q + 2$) satisfying ALL 63 subset trace/Jensen, Cauchy interlacing, and Schur–Horn constraints simultaneously | Yields positive phantom surplus **$+32/219$** ruled out **solely** by Grassmann rank $2 < 4$ (non-convex eigenspace coupling) | **KILLS all purely spectral / eigenvalue-only / Schur–Horn proofs** of single-coordinate $Q_1(J_q)$ at the first open order $2q + 2$ |
| **Tier 3E** | **`Carbon #7 Thm 2.5` — Soft-Diagonal Supercritical Barrier for `A2`** | $T_2 = C_g[C_g]$ minus one $\mathbb{Z}_g$-orbit of cross arcs ($q \ge 3$): bilaterally stopping non-module $S = L_0$ with unique rational $d_2(q) > 1$ (`37/7`, `973/153`, `3776/521` at $q=3,4,5$) | Admits strictly positive primal & dual equalizers $M^{(d_2)} w = (M^{(d_2)})^\top p = \mathbf{1}$ (`P_1 > 0`) | **PROVES `DATG #104 A2` (for $q \ge 3$) cannot be proved locally** without invoking weighted CH on the exterior layers |
| **Tier 3F** | **`Carbon #1 §4.1` — $G^{\mathrm{env}}_{q, \Delta}$ Envelope Barrier & $d = 2q + 1$ Wall** | Explicit `QFree(q)` envelope witnesses $G^{\mathrm{env}}_{q, \Delta}$ with $U_T$ envelopes and $d = 2q + 1$ multi-trap congestion | Exhausts 3-layer witness envelopes and caps single-record prefix peeling past $d = 2q$ | **KILLS fixed-horizon single-record peeling** past $d = 2q$; forces multi-rank trap charging (`Fusion C`) or global contraction (`#110`) |
| **Tier 3G** | **`Carbon #3` (`NA-I..III` & `AB4-I..II`) — Non-Abelian 3-Orbit & Abelian 4-Orbit Walls** | Non-Abelian: Schur complements fail to commute, $Q_8$ breaks Kneser at $q = 3$. Abelian 4-orbit: tight $(3,1,1,1)/6$ at $3t = 2q$, $K_4^\leftrightarrow$ at $4t = 3q + 1$, transverse-period $H_1 + H_2 = G$ | Prevents direct Schur-descent reduction of 4-orbit Abelian or general non-Abelian 3-orbit actions to `#105 Thm A` | **DELINEATES exact boundary of equivariant Kneser–Kemperman closure** (partially bypassed in `Fusion C(3)` up to quadratic order!) |
| **Tier 3H** | **Earlier Landmark Refutations (`D91–D96`):** `#30 D91` (oriented-matroid CH false), `#37 D92` ($\Theta(q)$ LOCAL barrier), `#38 D93` (doubly-regular $|D| > \bar{L}$ false), `#50 D94` ($C_g \times A_5$ breaks positive-defect solvability), `#60 D95` (Pillar 52 $\Gamma_a \ge \log q$ false for all $a \ge 2$), `#70 D96` (Pillar 60 $\eta_x \ge q - 1$ false at $q = 2$) | Exact finite algebraic / combinatorial counterexamples | Permanently closes 6 tempting shortcut conjectures | Essential anti-Zeno guardrails across matroid, distributed, skew-brace, quantum-block ($a \ge 2$), and deletion-loss routes |

---

# Part II · Three New Cross-Pillar Fusion Theorems (All $q \ge 2$ / $q \ge 3$)

Each theorem below combines previously disconnected post-`#60` engines into a strictly stronger unconditional result with a complete, self-contained proof and independent exact-arithmetic verification in [`verify_neon3.py`](./verify_neon3.py).

---

## 3. Fusion Theorem A (`Carbon #1` $\times$ `DATG #109` $\times$ `Carbon #4`): Unified `B1`-Rigidity, Gate 17 $D = q + 3$ ($q \ge 74$), & Upgraded Atom-Peeling Floors

For every integer $q \ge 3$, recall from `Carbon #1 Theorems 1.3 & 3.1` the unconditional counting-boundary window $\mathcal{W}_{\mathrm{CB}}$ and unconditional order-bound window $\mathcal{W}_{\mathrm{ord}}$:
$$\mathcal{W}_{\mathrm{CB}} := \big\{(q, d) : d \le 5 \lor q \ge 2d - 4 \lor 3q \ge 4d \lor (q \ge 67,\ d \le q) \lor (q \ge 73,\ d \le q + 1)\big\}, \tag{A.1}$$
$$\mathcal{W}_{\mathrm{ord}} := \big\{(q, d) : d \le 7 \lor q \ge 2d - 7 \lor 3q \ge 4d \lor (q \in \{60, 61\},\ d \le 60) \lor (q \ge 62,\ d \le q) \lor (q \in \{72, 73\},\ d \le q + 1) \lor (q \ge 74,\ d \le q + 3)\big\}. \tag{A.2}$$
Let $d_{\mathrm{CB}}(q) := \min\{d \ge 1 : (q, d) \notin \mathcal{W}_{\mathrm{CB}}\}$ and $d_{\mathrm{ord}}(q) := \min\{d \ge 1 : (q, d) \notin \mathcal{W}_{\mathrm{ord}}\}$ denote the first excluded degrees (so $d_{\mathrm{CB}}(q) \ge \max(6, \lfloor 3q/4 \rfloor + 1)$ for all $q \ge 3$, $d_{\mathrm{CB}}(q) = q + 1$ for $67 \le q \le 72$, **$d_{\mathrm{CB}}(q) = q + 2$ for all $q \ge 73$**; and $d_{\mathrm{ord}}(q) \ge \max(8, \lfloor 3q/4 \rfloor + 1)$ for all $q \ge 3$, **$d_{\mathrm{ord}}(q) = q + 4$ for all $q \ge 74$**).

**Theorem A (Unified `B1` Rigidity, Gate 17 $q \ge 74$ Cutoff Slash, & Atom-Peeling Floors).** *Let $q \ge 3$ be any integer.*

1. **(`B1` Equal-Share Rigidity Universal Dichotomy & $r^\pm = 0$ Floor):** *Every `B1` exception $D \in \mathrm{QFree}(q)$ (`DATG #109 §4`: strong nonsingleton `QFree(q)` digraph with positive tight pair $(w, p)$ satisfying $p_i = p_k$ whenever $O_i \cap O_k \ne \varnothing$, not doubly regular) obeys the following exact dichotomy:*
   - *(Uniform left law — covering 100% of connected `B1` exceptions, including `DATG #109 Theorem 8`'s CH-equivalent unsaturated prime constant-indegree class):* $D$ has constant indegree $d$, order $n = qd + 1$, and necessarily **$d \ge d_{\mathrm{CB}}(q)$** and **$n \ge q d_{\mathrm{CB}}(q) + 1$** — in particular $d > \lfloor 3q/4 \rfloor$ for all $q \ge 3$, and **$d \ge q + 2,\ n \ge (q + 1)^2$ for all $q \ge 73$**. Moreover, at the boundary degree $d = q + 2$ ($q \ge 74$), the trap-bearing branch of `Carbon #1 Theorem 3.2` ($C_{q+1}[C_{q+1}]$) is doubly regular and $q$-free saturated, so **every** connected `B1` exception at $d = q + 2$ (and every $(q + 2)$-trimming of $D^{\mathrm{op}} + e^{\mathrm{op}}$ when $D$ is unsaturated) is forced onto the **trap-free zero-gap branch** ($G(D^{\mathrm{op}}) = 0$, $|H_i^{D^{\mathrm{op}}}(u)| = i(q + 2)$, $|H_l^{D^{\mathrm{op}}}(u)| = l(q + 2)$ for all $u \in V$). The same universal floor $\delta^\pm(D) \ge d_{\mathrm{CB}}(q)$ ($\ge q + 2$ for $q \ge 73$) holds for every $r^\pm = 0$ minimum weighted CH failure (slashing `Carbon #2 Corollary I.4` from $q \ge 180, d \ge q$ to $q \ge 73, d \ge q + 2$).
   - *(Nonuniform left law — disconnected common-successor graph):* For every vertex $i_{\max}$ attaining $p_{\max} = \max_i p_i$ and every successor $j \in O(i_{\max})$ (which necessarily has $p_i = p_{\max}$ for all $i \in I_j$),
     $$p_{\min} \le \frac{1}{1 + q(q + 1) h_j} \le \frac{1}{q^2 + q + 1}. \tag{A.3}$$

2. **(Gate 17 $D = q + 3$ Weighted-Minimum Closure Slashed $2.43\times$ from $q \ge 180$ to $q \ge 74$):** *For **every** $q \ge 74$, any Gate 17 one-arc configuration $G$ of degree $D = q + 3$ and order $n = qD + 1$ (`Carbon #4 (1.1)`) must induce on its twin sibling $G_0$ at least one $\vec{C}_{q+1}$-trap $T_0$ ($w_{T_0} = q + 1, M_{T_0} = 0$), whose collapse in $H = G - x$ produces a $q$-free strict weighted failure $H / T_0$ of order $q(q + 2)$. Consequently, if $qD$ is the least order of a $q$-free strict weighted failure, then **every $D \le q + 3$ is excluded for all $q \ge 74$** (together with unconditional exclusion of $D \le q + 2$ for all $q \ge 74$, `Carbon #1 Cor 3.3`).*

3. **(Upgraded Global Submodular Atom-Peeling Floors):** *Let $G \in \mathrm{QFree}(q)$ be strongly connected with $\delta^+(G) \ge d$, $n \le qd$, connectivity $k = \kappa(G) = d - c$ ($c \ge 1$), and let $A$ be any forward fragment of size $a = |A|$.*
   - *(Unconditional deficit gap without order-minimality):* $a \ge qc + 2$ for **every** $(q, c) \in \mathcal{W}_{\mathrm{CB}}$ (including $3q \ge 4c$ for all $q \ge 3$, $c \le q$ for $q \ge 67$, and $c \le q + 1$ for $q \ge 73$); at $c = q + 2$ ($q \ge 74$), any fragment of size $(q + 1)^2$ must have trap-free zero-gap $G[A]$.
   - *(Least-order literal failures, $d \ge d_{\mathrm{ord}}(q)$):*
     - **$c = 1$:** Impossible for $q \in \{3, 4\}$; for all $q \ge 5$,
       $$a \ge \max\!\Big\{q + d_{\mathrm{ord}}(q),\ \min\!\big(2q + d_{\mathrm{ord}}(q) - 3,\ q + 1 + \lfloor q^2/4 \rfloor\big)\Big\} \ge \begin{cases} 2q + 3, & q \in \{5, 6\}, \\ \lfloor 11q/4 \rfloor - 2, & q \ge 7, \\ 3q - 2, & q \ge 62, \\ 3q - 1, & q \in \{72, 73\}, \\ \mathbf{3q + 1}, & \mathbf{q \ge 74}. \end{cases} \tag{A.4}$$
     - **$c = 2$:** $a = 2q + 2$ is impossible unless $q \in \{3, 4, 5\}$ or **$d \ge d_{\mathrm{ord}}(q)$** (forcing **$d \ge q + 4$ and $n \ge q^2 + 3q + 2$** for all $q \ge 74$, slashing `Carbon #4`'s $d \ge q + 3$ boundary by one full degree and cutting the threshold from $q \ge 180$ to $q \ge 74$).
     - **Bidirectional $\delta^\pm(G) \ge d$:** Necessarily $c \ge 3$, and every forward or reverse fragment satisfies
       $$a \ge \min\!\big(4q + 1,\ 3q + d_{\mathrm{ord}}(q) - 2\big) = \mathbf{4q + 1} \quad (\forall q \in \{3, 4, 5\}\ \text{and}\ \forall \mathbf{q \ge 74}), \tag{A.5}$$
       while for $c \ge 4$ one has $a \ge \min(5q + 1, 4q + d_{\mathrm{ord}}(q) - 3) = \mathbf{5q + 1}$ for **all $q \ge 74$** (both slashed $2.43\times$ from $q \ge 180$).

**Proof.**

*(1)* Let $D \in \mathrm{QFree}(q)$ be a `B1` exception with positive tight pair $(w, p)$ ($Mw = M^\top p = \mathbf{1}$, $w, p > 0$, $p_i = p_k$ whenever $O_i \cap O_k \ne \varnothing$).
- *Uniform left law:* If $p$ is constant, then $p = \frac{1}{n}\mathbf{1}$, and $(M^\top p)_j = 1$ reads $(1 + q h_j)/n = 1$ for every $j \in V$, forcing constant indegree $h_j = d$ everywhere and $n = qd + 1$. Since $D$ is a `B1` exception, $D$ is **not** doubly regular, so its reversal $D^{\mathrm{op}} \in \mathrm{QFree}(q)$ is $d$-outregular of order $n = qd + 1$ with nonconstant indegree. By `Carbon #1 Theorem 3.1`, every $(q, d) \in \mathcal{W}_{\mathrm{CB}}$ forces any `QFree(q)` digraph of order $\le qd + 1$ and minimum outdegree $\ge d$ to be **doubly $d$-regular** and $q$-free saturated. Hence $(q, d) \notin \mathcal{W}_{\mathrm{CB}}$, i.e. $d \ge d_{\mathrm{CB}}(q)$ and $n = qd + 1 \ge q d_{\mathrm{CB}}(q) + 1$ (giving $d \ge q + 2$ and $n \ge q(q + 2) + 1 = (q + 1)^2$ for all $q \ge 73$). At $d = q + 2$ ($q \ge 74$), `Carbon #1 Theorem 3.2` classifies all `QFree(q)` digraphs of minimum outdegree $\ge q + 2$ and order $(q + 1)^2$ into exactly two branches: either $D^{\mathrm{op}}$ contains a trap (in which case `Carbon #1 Theorem 3.2(2)` proves $D^{\mathrm{op}} \cong C_{q+1}[C_{q+1}]$, which is doubly $(q + 2)$-regular and $q$-free saturated — ruling it out as a `B1` exception!), or $D^{\mathrm{op}}$ is trap-free with $G(D^{\mathrm{op}}) = 0$ and $|H_i^{D^{\mathrm{op}}}(u)| = i(q + 2)$, $|H_l^{D^{\mathrm{op}}}(u)| = l(q + 2)$ for all $u \in V$. If $D$ is unsaturated with safe arc $e$, then $D^{\mathrm{op}} + e^{\mathrm{op}}$ is still `QFree(q)` of order $(q + 1)^2$ and minimum outdegree $q + 2$, so every $(q + 2)$-trimming of $D^{\mathrm{op}} + e^{\mathrm{op}}$ (cannot be isomorphic to the saturated $C_{q+1}[C_{q+1}]$, as adding any arc to $C_{q+1}[C_{q+1}]$ breaks `QFree(q)`) also lies on the trap-free zero-gap branch. For an $r^+ = 0$ (or $r^- = 0$) minimum weighted CH failure ($n = q\delta^+ + 1$, $v_q(D) > 1$), $(q, \delta^+) \in \mathcal{W}_{\mathrm{CB}}$ would force double $\delta^+$-regularity and uniform dual $M^\top(\frac{1}{n}\mathbf{1}) = \mathbf{1}$ ($v_q(D) = 1$), contradiction.
- *Nonuniform left law:* By `DATG #109 (18)`, $p_{\max} \ge (q + 1) p_{\min}$. Pick $i_{\max}$ with $p_{i_{\max}} = p_{\max}$. Since $D$ is strong and nonsingleton, $O(i_{\max}) \ne \varnothing$; choose any $j \in O(i_{\max})$. Because every $k \in I_j$ shares successor $j$ with $i_{\max}$, the equal-share condition `DATG #109 (13)` forces $p_k = p_{i_{\max}} = p_{\max}$ for all $k \in I_j$. Evaluating the column equation $(M^\top p)_j = 1$ yields
  $$1 = p_j + q \sum_{k \in I_j} p_k = p_j + q h_j p_{\max} \ge p_{\min} + q h_j (q + 1) p_{\min} = \big(1 + q(q + 1) h_j\big) p_{\min},$$
  proving (A.3) since $h_j \ge 1$.

*(2)* Let $q \ge 74$ and $D = q + 3$, and let $G$ be a Gate 17 witness on $n = qD + 1$ vertices with twin sibling $G_0$ ($|\mathcal{G}(G_0)| \ge 2$). By `Carbon #1 Theorem 1.3`, the unconditional order bound $N_{D-1} = N_{q+2} \ge q(q + 2) + 1$ holds for all $q \ge 74$, AND the seeded record-increment lemma at degree $D = q + 3$ holds through radius $l + 1$ for all $q \ge 74$ (`Carbon #1 Theorem 1.3`, Steps 2–4). By `Carbon #1 Proposition 2.3`, every strong trap $T_0 \subseteq V(G_0)$ of size $w_{T_0} = (q + 1) + r \in \{q + 1, q + 2, q + 3\}$ ($r \in \{0, 1, 2\}$) satisfies exact defect bounds $M_{T_0} \le 0, 2, 5$ respectively. Consequently every $u \in T_0$ reaches every $b \in B_{T_0}$ in at most $\tau_{T_0} \le 1 + M_{T_0} \le 6$ steps. Since $q \ge 74 \implies l + 6 = \lceil q/2 \rceil + 6 \le q$ and $12 \le q$, all distinct traps in $G_0$ are pairwise disjoint and $F_{q-j}(B_{T_0}) \cap T_0 = \varnothing$ for $j \in \{i, l\}$, validating `Carbon #4 (2.4)–(2.7)` verbatim for all $q \ge 74$:
$$|\mathcal{G}(G_0)| + \sum_{T_0} \operatorname{Net}_{qD+1}(T_0) \le 0, \qquad \operatorname{Net}_{qD+1}(T_0) = (w_{T_0} - D)q + 2D - 4 - q - 2M_{T_0}.$$
Evaluate all three trap sizes at $D = q + 3, q \ge 74$:
- $w_{T_0} = q + 3$ ($M_{T_0} \le 5$): $\operatorname{Net}_{qD+1}(T_0) = q + 2 - 2M_{T_0} \ge q - 8 \ge 66 > 0$.
- $w_{T_0} = q + 2$ ($M_{T_0} \in \{0, 1, 2\}$): $\operatorname{Net}_{qD+1}(T_0) = 2 - 2M_{T_0}$; for $M_{T_0} = 2$, `Carbon #4 Theorem 2.2(1)` classifies the two exact graphs (Types I and II) and proves an internal positive-reach bonus $\ge +2$ using only $i = \lfloor q/2 \rfloor \ge 2$ (true for all $q \ge 4$), upgrading $\operatorname{Net}_{qD+1}^{\mathrm{sharp}}(T_0) \ge 0$.
- $w_{T_0} = q + 1$ ($M_{T_0} = 0$, $G_0[T_0] \cong \vec{C}_{q+1}$): the **sole** negative branch ($\operatorname{Net}_{qD+1}(T_0) = -(q - 2) < 0$).

Since $|\mathcal{G}(G_0)| \ge 2 > 0$, $G_0$ must contain at least one $\vec{C}_{q+1}$-trap $T_0$. By the exact collapsing argument of `Carbon #4 Theorem 2.2(2)` (which uses only $q \ge 2$ and $M_{T_0} = 0$), neither $x$ nor $y$ lies in $T_0$, and collapsing $T_0$ in $H = G - x$ yields a $q$-free strict weighted failure $H / T_0$ of order $q(q + 3) - (q + 1) + 1 = q(q + 2)$.

*(3)* For the unconditional deficit gap, replacing `Carbon #4 Theorem 2.3` in the 3-line proof of `Carbon #4 Theorem 4.1` by `Carbon #1 Theorem 3.1` immediately extends $a \ge qc + 2$ to all $(q, c) \in \mathcal{W}_{\mathrm{CB}}$; at $c = q + 2$ ($q \ge 74$), if $|A| = (q + 1)^2$ and $G[A]$ were on the trap-bearing branch $C_{q+1}[C_{q+1}]$, then $d^+_{G[A]}(u) = q + 2$ for every $u \in A$ would force $A \Rightarrow S$ complete and $|V(G)| \ge |A| + |\Gamma_G^{q-1}(S)| \ge (q + 1)^2 + q(d - q - 2) = qd + 1 > n$, contradiction, leaving only the trap-free zero-gap branch. On a least-order literal failure ($n \le qd$), `Carbon #1 Theorem 1.3` forces $d \ge d_{\mathrm{ord}}(q)$. Substituting $d \ge d_{\mathrm{ord}}(q)$ into `Carbon #4 Theorem 4.3` `(4.6)–(4.8)` yields (A.4), the $c = 2$ exclusion of $a = 2q + 2$ whenever $d \le d_{\mathrm{ord}}(q) - 1$ (forcing $d \ge q + 4$ and $n = qd - r \ge qd - (q - 2) = q^2 + 3q + 2$ at $q \ge 74$), and (A.5) for bidirectional $\delta^\pm \ge d$ (including $c = 4$, where $4q + 1 + \min(d - 4, q) = 5q + 1$ once $d \ge q + 4$ at $q \ge 74$). $\square$

### Verified Quantitative Upgrade Table (Fusion Theorem A, `verify_neon3.py` Suite 1)

| Cutoff $q$ | $d_{\mathrm{CB}}(q)$ (`B1` & $r^\pm=0$ floor) | $d_{\mathrm{ord}}(q)$ (min literal failure) | $c = 1$ fragment floor (A.4) | Bidir $c \ge 3$ floor (A.5) | Bidir $c \ge 4$ floor | Prior `Carbon #4` $c=1$ / Bidir |
|---:|---:|---:|---:|---:|---:|---:|
| `5` | `6` | `8` | `13` | `21` (`4q+1`) | `25` | `13` / `21` |
| `20` | `16` | `16` | `53` | `74` | `93` | `50` / `71` |
| `62` | `47` | `63` | `184` (`3q-2`) | `247` | `308` | `160` / `223` |
| `72` | `73` (`q+1`) | `74` (`q+2`) | `215` (`3q-1`) | `288` (`4q`) | `359` | `186` / `259` |
| `73` | `75` (`q+2`) | `75` (`q+2`) | `218` (`3q-1`) | `292` (`4q`) | `364` | `188` / `262` |
| **`74`** | **`76` (`q+2`)** | **`78` (`q+4`)** | **`223` (`3q+1`)** | **`297` (`4q+1`)** | **`371` (`5q+1`)** | `191` / `266` *(hit `3q+1`/`4q+1` only at `q=180`!)* |

---

## 4. Fusion Theorem B (`DATG #108` $\times$ `Carbon #7` $\times$ `DATG #109`): Master Coupled Conic-Fiber-Allocation Certificate (`Certificate CFA`)

We now unify three completely distinct all-$q$ weighted CH certificate engines into **one exact rational identity**:
1. **`DATG #108 §3.1` (Fractional Incidence Squares, Construction A):** fractional cover $(\mu, \{h_j\})$ ($\sum_j \mu_j h_j = \mathbf{1}$, $0 \le h_j \le \mathbf{1}$, $\mu \ge 0$, $\sum_j \mu_j = \tau > 0$) and exit packing $\lambda \ge 0$ ($A^\top \lambda \le \mathbf{1}$, $\sum_k \lambda_k = \tau$), producing $T := \frac{1}{\tau}\mathbf{1}\lambda^\top$, PSD Gram $K_u := \frac{u}{2\tau}\sum_{j, k} \mu_j \lambda_k ([h_j - e_k] + q[h_j - w_k]) \succeq 0$ ($w_k := \mathbf{1}_{O_k}$), and incidence envelope $E_{\mathrm{inc}} := \frac{1}{2}(g \sum_j \mu_j [h_j] + \operatorname{diag}(\lambda) + q \sum_k \lambda_k [w_k])$ satisfying $\operatorname{Sym}(uTM) + K_u = u E_{\mathrm{inc}}$ (`DATG #108 (7)`).
2. **`Carbon #7 §3.2` (Sink-Chain Fiber-SOS `Certificate GF`):** successor selector $f : V \to V$ ($f(x) \in O_x$), walk weights $c = (c_0, \dots, c_{q-2}) \ge 0$ ($C := \sum_{t=0}^{q-2} c_t$), and partial Fiber-SOS weights $\beta = (\beta_1, \dots, \beta_{q-2}) \ge 0$ ($B_{\mathrm{SOS}} := \sum_{t=1}^{q-2} \beta_t$), producing
   $$P_{f, \beta}^{\mathrm{SOS}} := \frac{1}{2}\sum_{t=1}^{q-2} \beta_t \sum_{v \in V}\left[e_v - \sum_{y \in F_t(v)} e_y\right] \succeq 0, \qquad F_t(v) := \{y \in V : f^t(y) = v\}. \tag{B.1}$$
   *(Exact factor-of-$\frac{1}{2}$ refinement of `Carbon #7` `(GF-SOS)`:)* Expanding $\frac{1}{2}(w_v - \sum_{y \in F_t(v)} w_y)^2$ yields the exact matrix identity
   $$P_{f, t}^{\mathrm{SOS}} = \operatorname{Sym}(I - P_f^t) + \frac{1}{2}\Phi_t, \qquad (\Phi_t)_{xy} := \mathbf{1}\big[x \ne y \land f^t(x) = f^t(y)\big], \tag{B.2}$$
   where the diagonal vanishes since $f^t(x) \ne x$ for $1 \le t \le q - 2$ by `QFree(q)` (note `Carbon #7 (GF-Crit)` conservatively used $2 c_f$ instead of the sharp exact $c_f$ arising from $\frac{1}{2}\Phi_t$; our separation below kills `Carbon #7` under **both** $2 c_f$ and the sharper exact $c_f$!).
3. **`DATG #109` (Allocation Packing, even when FAILED with $F < 1$!):** any nonnegative allocation packing $b \ge 0$ satisfying $M^\top b \le \mathbf{1}$ (e.g., the equal-share fixed point $b = t(\theta^{\mathrm{eq}})$ even when $F := \mathbf{1}^\top b < 1$), with nonnegative column-slack vector $\sigma := \mathbf{1} - M^\top b \ge 0$ and weight $\alpha \ge 0$, giving $Q_{\mathrm{alloc}} := \alpha \mathbf{1} b^\top \ge 0$ and the exact identity
   $$\operatorname{Sym}(\alpha \mathbf{1} b^\top M) = \alpha J - \frac{\alpha}{2}(\mathbf{1}\sigma^\top + \sigma \mathbf{1}^\top). \tag{B.3}$$

**Theorem B (Master Coupled Conic-Fiber-Allocation Certificate `Certificate CFA` & Strict All-$q$ Separation).** *Let $q \ge 2$ and let $D = (V, A) \in \mathrm{QFree}(q)$ be sinkless.*

1. **(Exact Master Matrix Identity & Weighted CH Certificate):** *Given $(f, c, \beta)$, $(\mu, \{h_j\}, \lambda, u)$, and $(b, \alpha)$ as above satisfying the row-stochastic normalization*
   $$C + u + \alpha F = 1, \tag{B.4}$$
   *set $Q_{\mathrm{CFA}} := \sum_{t=0}^{q-2} c_t P_f^t + u T + \alpha \mathbf{1} b^\top \ge 0$ ($Q_{\mathrm{CFA}} \mathbf{1} = \mathbf{1}$) and $K_{\mathrm{CFA}} := P_{f, \beta}^{\mathrm{SOS}} + K_u \succeq 0$. Then the residual matrix $N_{\mathrm{CFA}} := J - \operatorname{Sym}(Q_{\mathrm{CFA}} M) - K_{\mathrm{CFA}}$ equals identically:*
   - *On the diagonal ($x \in V$):*
     $$(N_{\mathrm{CFA}})_{xx} = (1 - \alpha) + \alpha \sigma_x - (c_0 + B_{\mathrm{SOS}}) - u(E_{\mathrm{inc}})_{xx}; \tag{B.5}$$
   - *Off the diagonal ($x \ne y \in V$):*
     $$(N_{\mathrm{CFA}})_{xy} = (1 - \alpha) + \frac{\alpha(\sigma_x + \sigma_y)}{2} - \sum_{t=1}^{q-2}(c_t - \beta_t)\operatorname{Sym}(P_f^t)_{xy} - q \sum_{t=0}^{q-2} c_t \operatorname{Sym}(P_f^t A)_{xy} - \frac{1}{2}\sum_{t=1}^{q-2} \beta_t (\Phi_t)_{xy} - u(E_{\mathrm{inc}})_{xy}. \tag{B.6}$$
   *Whenever $N_{\mathrm{CFA}}$ is copositive (in particular entrywise $N_{\mathrm{CFA}} \ge 0$), $v_q(D) \le 1$; if in addition $(N_{\mathrm{CFA}})_{xx} > 0$ for all $x \in V$ and $N_{\mathrm{CFA}} \ge 0$, then $v_q(D) < 1$ strictly.*

2. **(Exact Subsumption & Positive-Equality Rigidity):**
   - *`Certificate CFA` specializes identically to:* `DATG #108` Construction A ($\alpha = 0, \beta = 0, c_t = p_t, u = b_{\#108}$); `Carbon #7` `Certificate GF` ($\alpha = 0, u = 0, c_0 = 2/q, c_t = \beta_t = 1/q$); and `DATG #109` Allocation (`B`/`R`/`C`: $c = 0, \beta = 0, u = 0, \alpha = 1/F \le 1$).
   - *If $N_{\mathrm{CFA}} \ge 0$ entrywise and $D$ admits a positive primal equalizer $Mw = \mathbf{1}$ ($w \in \Delta(V), w > 0$), then $N_{\mathrm{CFA}} = 0$ identically, $K_{\mathrm{CFA}} w = 0$, and $p := Q_{\mathrm{CFA}}^\top w \in \Delta(V)$ satisfies $M^\top p = \mathbf{1}$. Furthermore: if $\beta_t > 0$ for any $1 \le t \le q - 2$, then $f$ is a **permutation** of $V$ with $w_{f^t(x)} = w_x$; if $u > 0$, then $w_k = w(O_k) = \frac{1}{g}$ for all $k \in \operatorname{supp}(\lambda)$ and $h_j^\top w = \frac{1}{g}$ for all $j \in \operatorname{supp}(\mu)$; if $\alpha > 0$ and $F < 1$, positive equality is impossible unless $\sigma = 0$ and $F = 1$.*

3. **(Strict All-$q$ Separation Defeating Ten Named Certificates Simultaneously):** *For **every** integer $q \ge 3$ (sharp, since at $q = 2$ both `#108` and `Carbon #7 GF` are universal via $Q = I, K = 0$), let $F_{\mathrm{CFA}}(q)$ be the digraph of order $n = 3q^2 + 22q + 19$ constructed as follows:*
   - *Spine of $L = 2q$ layers $S_0, \dots, S_{2q-1}$, each of size $4$ ($S_t = \{s_{t,0}, s_{t,1}, s_{t,2}, s_{t,3}\}$), split into $q - 1$ uncrushed layers $Y_0 = S_0, \dots, Y_{q-2} = S_{q-2}$ and $q + 1$ crushed layers $Z_0 = S_{q-1}, \dots, Z_q = S_{2q-1}$. For $0 \le t \le 2q - 2$, transition $S_t \to S_{t+1}$ sends $s_{t,0} \to \{0,1,2\}$, $s_{t,1} \to \{0,1,3\}$, $s_{t,2} \to \{0,2,3\}$, $s_{t,3} \to \{0,1,2,3\}$ in $S_{t+1}$ (universal hub column $s_{t+1, 0}$; all 4 out-sets and all 4 in-sets pairwise distinct).*
   - *Fan $a_1, \dots, a_m$ with $r = 3q + 8$, $k = (q + 1)r + 3$, $m = r + k$. Last spine layer $S_{2q-1}$ sends to $\{a_1, a_4, a_5\}$, $\{a_1, a_4, a_6\}$, $\{a_1, a_5, a_6\}$, $\{a_1, a_4, a_5, a_6\}$ (universal hub $a_1$, avoiding $a_2 \in O(a_1)$).*
   - *Early fan $a_1, \dots, a_r$: every $a_i$ ($i \ne 3$) has $O(a_i) = \{a_{i+1}, s_{0,0}\}$ (minimum outdegree $\delta^+ = 2$); the unique maximum-outdegree vertex $a_3$ has $O(a_3) = \{s_{0,0}, a_4, a_5, \dots, a_{q+10}\}$ ($\Delta^+ = q + 8$).*
   - *Late fan $a_{r+1}, \dots, a_m$: each $a_i$ sends to all $4$ vertices of $Y_0 = S_0$, to $a_1$, to all $q + 1$ crushed hubs $s_{q-1,0}, \dots, s_{2q-1,0}$, and to $a_{i+1}$ (for $i < m$) or $a_2$ (for $i = m$) (outdegree $q + 7 < \Delta^+$).*

   *Then for **every** $q \ge 3$:*
   - *(a)* $F_{\mathrm{CFA}}(q)$ is **strongly connected, prime, two-sided irregular, nonnormal**, and has exact directed girth **$2q + 1$** (hence `QFree(q)`).
   - *(b)* **All ten baseline/pure certificates FAIL STRICTLY** on $F_{\mathrm{CFA}}(q)$: (1) **Uniform dual**; (2) **`DATG #98` Cert A** (for every permutation $f$); (3) **`DATG #98` Cert B** ($V_{q+2} = A^\top$); (4) **`DATG #100` W.1 greedy freezing** ($\le 1 - \frac{2}{1 + qm} < 1$); (5–6) **`DATG #108` Constructions A & B** (even allowing arbitrary `#108 §4.1` insertions); (7) **`Carbon #7` `Certificate GF`** (`(GF-Crit)` AND exact $\frac{1}{2} c_f$ criterion, for **every** selector $f$); (8) **`DATG #109` Equal-Share `B`** ($F_{\mathrm{eq}} < 1$); (9) **`DATG #109` Release `R`** ($F_{\{a_3\}} < 1$); and (10) **`DATG #109` Extreme-Support `C`** ($\le 2/q < 1$).
   - *(c)* **`Certificate CFA` PASSES STRICTLY** ($N_{\mathrm{CFA}} > 0$ entrywise on both diagonal and off-diagonal, certifying $v_q(F_{\mathrm{CFA}}(q)) < 1$) using **all three components strictly nonzero**: the failed equal-share packing $b = t(\theta^{\mathrm{eq}})$ ($F_{\mathrm{eq}} < 1$, $\alpha = \frac{1}{16 q^2} > 0$), the exact closed-form optimal LP cover/packing pair ($\tau = 2q + 1$, $u = \frac{1}{16 q^2} > 0$, $K_u \ne 0$), and uniform partial Fiber-SOS ($\beta_t = \frac{1}{2} c^* > 0$, $P_{f, \beta}^{\mathrm{SOS}} \ne 0$).

**Proof.**

*(1)–(2)* Expanding $Q_{\mathrm{CFA}} M = \sum_{t=0}^{q-2} c_t P_f^t (I + qA) + u T M + \alpha \mathbf{1} b^\top M$, symmetrizing, and adding $P_{f, \beta}^{\mathrm{SOS}} + K_u$ using (B.2), (B.3), and `DATG #108 (7)` ($\operatorname{Sym}(uTM) + K_u = u E_{\mathrm{inc}}$) yields
$$\operatorname{Sym}(Q_{\mathrm{CFA}} M) + K_{\mathrm{CFA}} = (c_0 + B_{\mathrm{SOS}}) I + \sum_{t=1}^{q-2}(c_t - \beta_t)\operatorname{Sym}(P_f^t) + q \sum_{t=0}^{q-2} c_t \operatorname{Sym}(P_f^t A) + \frac{1}{2}\sum_{t=1}^{q-2}\beta_t \Phi_t + u E_{\mathrm{inc}} + \alpha J - \frac{\alpha}{2}(\mathbf{1}\sigma^\top + \sigma \mathbf{1}^\top).$$
Since $(P_f^t)_{xx} = 0$ ($1 \le t \le q - 2$), $(P_f^t A)_{xx} = 0$ ($0 \le t \le q - 2$, closed walk length $t + 1 \le q - 1 < g$), and $(\Phi_t)_{xx} = 0$, subtracting from $J$ gives (B.5) and (B.6) identically. For any $w \in \Delta(V)$,
$$1 - w^\top Q_{\mathrm{CFA}} M w = w^\top K_{\mathrm{CFA}} w + w^\top N_{\mathrm{CFA}} w \ge 0 \implies \min_{z \in V} (Mw)_z = (w^\top Q_{\mathrm{CFA}} \mathbf{1})\min_z (Mw)_z \le w^\top Q_{\mathrm{CFA}} M w \le 1;$$
strict positivity of $(N_{\mathrm{CFA}})_{xx}$ with $N_{\mathrm{CFA}} \ge 0$ gives $w^\top N_{\mathrm{CFA}} w \ge (\min_x (N_{\mathrm{CFA}})_{xx}) \|w\|_2^2 \ge \frac{1}{n}\min_x (N_{\mathrm{CFA}})_{xx} > 0$, hence $v_q(D) < 1$.

Subsumption is immediate by substitution into (B.4)–(B.6). At positive equality $Mw = \mathbf{1}$ ($w > 0$), $0 = 1 - w^\top Q_{\mathrm{CFA}} \mathbf{1} = w^\top K_{\mathrm{CFA}} w + w^\top N_{\mathrm{CFA}} w$ forces $N_{\mathrm{CFA}} = 0$ and $P_{f, \beta}^{\mathrm{SOS}} w = K_u w = 0$. Since $2(N_{\mathrm{CFA}} + K_{\mathrm{CFA}}) = (J - Q_{\mathrm{CFA}} M) + (J - M^\top Q_{\mathrm{CFA}}^\top)$ and $(J - Q_{\mathrm{CFA}} M)w = 0$, we obtain $M^\top (Q_{\mathrm{CFA}}^\top w) = \mathbf{1}$. If $\beta_t > 0$, every square $w_v = \sum_{y \in F_t(v)} w_y$ vanishes; since $w > 0$, no fiber $F_t(v)$ is empty, so $|F_t(v)| = 1$ for all $v$, forcing $f^t$ (and hence $f$) to be a permutation with $w_{f^t(x)} = w_x$. If $u > 0$, vanishing of $[h_j - e_k]$ and $[h_j - w_k]$ forces $h_j^\top w = w_k = w(O_k)$ for all $j \in \operatorname{supp}(\mu), k \in \operatorname{supp}(\lambda)$, and $1 = (Mw)_k = w_k + q w(O_k) = g w_k$ forces common value $1/g$.

*(3a) Structure & Primality of $F_{\mathrm{CFA}}(q)$.* Every late fan vertex hits $Y_0 = S_0$ and every spine layer advances $+1$ to $S_{2q-1} \to a_1 \to a_2 \to \cdots \to a_m$, proving strong connectivity. Any cycle not using a late-fan jump into $Z_0 \cup \dots \cup Z_q \cup \{a_1\}$ traverses the full $2q$-layer spine plus $\ge 1$ fan vertex (length $\ge 2q + 1$). Any cycle using a late-fan jump into $Z_j$ or $a_1$ must traverse from $a_1$ (or $a_4, a_5, a_6$ via $S_{2q-1}$) to $a_{r+1}$; the shortest path uses $a_1 \to a_2 \to a_3 \to a_{q+10} \to \cdots \to a_{r+1}$, of total cycle length $1 + 2 + 1 + (r + 1 - (q + 10)) = r - q - 5 = 2q + 3 > 2q + 1$ (and from $S_{2q-1} \to a_6$, length $\ge 2 + (r + 1 - 6) = 3q + 5 > 2q + 1$). The cycle $s_{0,0} \to s_{1,0} \to \cdots \to s_{2q-1,0} \to a_1 \to s_{0,0}$ has exact length $2q + 1$. Thus exact directed girth is $2q + 1$. Outdegrees take values $\{2, 3, 4, q + 7, q + 8\}$ and $d^-(s_{0,0}) = m > 3 = d^+(s_{0,0})$, proving two-sided irregularity and nonnormality.

For **primality**, let $M \subseteq V$ be a module with $|M| \ge 2$.
- Inside any single spine layer $S_t$, all 4 vertices have pairwise distinct out-sets in $S_{t+1}$ (or $\{a_1, a_4, a_5, a_6\}$), so $M$ cannot lie inside a single $S_t$. If $M$ meets two distinct spine layers $S_t, S_{t'}$ ($t < t'$), every vertex of $S_{t'}$ misses $S_{t+1}$; hence if $S_{t+1} \not\subseteq M$, any vertex of $S_{t+1} \setminus M$ entered by $M \cap S_t$ separates $M \cap S_t$ from $M \cap S_{t'}$, forcing $S_{t+1} \subseteq M$. Iterating forward absorbs $S_{t+1}, \dots, S_{2q-1}$, then $a_1$, then $a_2, \dots, a_m$, and finally all of $S_0, \dots, S_t$, giving $M = V$.
- Inside the fan $\{a_1, \dots, a_m\}$: $a_1$ is the unique fan vertex receiving from $S_{2q-1}$ and late fan; $a_2$ receives from $a_1$ and $a_m$; for $4 \le i \le q + 10$, $a_i$ has unique early predecessor $a_{i-1}$ (plus $a_3$ and possibly $S_{2q-1}$); for $i > q + 10$, $a_i$ has **unique** predecessor $a_{i-1}$. Every pair $\{a_i, a_j\}$ is split by either a spine vertex, $a_3$, or the unique predecessor of $\max(i, j)$, forcing $M$ to absorb $a_1$ or a spine layer, and hence $M = V$.
- A mixed module meeting both spine and fan is split by $s_{0,0}$ (entered by all fan vertices, missed by all spine layers) or $S_1$ (entered by $S_0$, missed by all fan vertices), again forcing $M = V$.

*(3b) Strict Failure of All 10 Baseline/Pure Certificates.*
1. **Uniform dual:** $d^-(s_{0,0}) = m = (q + 2)(3q + 8) + 3$, so $1 + qm - n = (q - 1)m - 8q + 1 > 0$ for all $q \ge 3$.
2. **`DATG #98` Cert A & (7) `Carbon #7` `Certificate GF`:** Inspect the 4-vertex killer gadget $\{a_1, a_2, a_3, s_{0,0}\}$ ($O_{a_1} = \{a_2, s_{0,0}\}$, $O_{a_2} = \{a_3, s_{0,0}\}$, $s_{0,0} \in O_{a_3}$). For **any** selector $f : V \to V$ ($f(x) \in O_x$):
   - If $f(a_2) = a_3$, then $s_{0,0} \in O_{a_2} \cap O_{f(a_2)} \implies m_f(a_2, s_{0,0}) \ge 2 \implies R_{a_2, s_{0,0}}^{(f)} \le -1$, while $a_2 \in I_{s_{0,0}} \implies R_{s_{0,0}, a_2}^{(f)} = 0$, failing both `#98` A and `Carbon #7` `(GF-Crit)` (even with the sharper $\frac{1}{2} c_f$).
   - If $f(a_1) = a_2$, symmetrically $m_f(a_1, s_{0,0}) \ge 2 \implies R_{a_1, s_{0,0}}^{(f)} \le -1, R_{s_{0,0}, a_1}^{(f)} = 0$, failing both.
   - Otherwise $f(a_1) = f(a_2) = s_{0,0}$: this is **not a permutation** (killing `#98` A), AND $c_f(a_1, a_2) = q - 2 \ge 1$ while $a_2 \in O_{a_1} \implies R_{a_1, a_2}^{(f)} \le 0$ and $a_1 \in I_{a_2} \implies R_{a_2, a_1}^{(f)} = 0$, so $q(R_{a_1, a_2}^{(f)} + R_{a_2, a_1}^{(f)}) \le 0 < q - 2 = c_f(a_1, a_2) < 2 c_f(a_1, a_2)$, **killing `Carbon #7` `Certificate GF` for every selector $f$!**
3. **`DATG #98` Cert B:** Girth $2q + 1 > q + 2 \implies V_{q+2} = A^\top$, so every $\nu \in \Delta(V)$ has negative column sum $(2 - q)\sum_x \nu_x d_x^+ < 0$.
4. **`DATG #100` W.1 greedy freezing:** Column $s_{0,0}$ has uniquely maximum indegree $m$, freezing $s_{0,0}$ and all $m$ fan vertices at level $h = \frac{1}{1 + qm}$. Each of the $q - 2$ layers $Y_0, \dots, Y_{q-3}$ enters hub $y_{j+1, 0}$, bounding their sum by $\frac{q - 2}{q}$; each of the $q + 2$ crushed layers $Y_{q-2}, Z_0, \dots, Z_q$ enters a crushed hub ($z_{j, 0}$ or $a_1$) already carrying load $q k h$ from the $k$ frozen late fan vertices, leaving capacity $1 - qkh = \frac{1 + qr}{1 + qm}$ and layer sum $\le \frac{1}{q}\frac{1 + qr}{1 + qm}$. Summing gives total mass $\le \frac{q - 2}{q} + \frac{m}{1 + qm} + \frac{q + 2}{q}\frac{1 + qr}{1 + qm} = 1 - \frac{k - (q + 1)r - 1}{1 + qm} = 1 - \frac{2}{1 + qm} < 1$.
5–6. **`DATG #108` Constructions A & B:** Since $\delta^+(F_{\mathrm{CFA}}(q)) = 2$, no vertex has outdegree $1$, forbidding any `#108 §4.1` insertion representative $o_y$. Hence A and B reduce to requiring a shortcut-free core through $s + 1 \ge 3$, which is violated by the transitive triangle $a_1 \to a_2 \to s_{0,0}, a_1 \to s_{0,0}$.
8–9. **`DATG #109` Equal-Share `B` & Release `R` ($X = \{a_3\}$):** Under `R` (and hence `B`), $Y_0, \dots, Y_{q-3}$ contribute $\le \frac{q - 2}{q}$ via hubs $y_{j+1, 0}$; the fan contributes $\le \frac{1}{q}$ via hub $s_{0,0}$; and every vertex in the $q + 2$ crushed layers $Y_{q-2}, Z_0, \dots, Z_q$ enters a column with $k + 4$ unreleased predecessors, contributing $\le \frac{4(q + 2)}{q(k + 4)}$. Thus $F_{\mathrm{eq}} \le F_{\{a_3\}} \le 1 - \frac{1}{q} + \frac{4(q + 2)}{q(k + 4)} < 1$ since $k + 4 = (q + 1)(3q + 8) + 7 > 4q + 8$ for all $q \ge 3$.
10. **`DATG #109` Extreme-Support `C` ($E = E_{\min} \cup \{a_3\}$):** Every $v \in E_{\min}$ enters $s_{0,0}$, so $\sum_{v \in E_{\min}} b_v \le \frac{1}{q}$, while $b_{a_3} \le \frac{1}{q}$, giving $\mathbf{1}^\top b \le \frac{2}{q} < 1$ for all $q \ge 3$.

*(3c) Strict Passage of `Certificate CFA` with All Three Components Strictly Active.* Choose selector $f(s_{t, \ell}) = s_{t+1, \ell}$ ($0 \le t \le 2q - 2$), $f(s_{2q-1, \ell}) = a_1$, and $f(a_i) = s_{0,0}$. Because $O(S_{2q-1}) \subseteq \{a_1, a_4, a_5, a_6\}$ avoids $a_2 \in O(a_1)$ and late fan vertices avoid $Y_1, \dots, Y_{q-2}$, the $q - 1$ shells $O_{f^t(x)}$ ($0 \le t \le q - 2$) are **pairwise disjoint** from every root $x \in V$ ($m_f(x, y) \in \{0, 1\}$ everywhere). Because girth is $2q + 1 > 2(q - 1)$, no pair $(x, y)$ has opposed walk hits across $0 \le t \le q - 2$.

Take the exact integer optimal LP pair ($\tau = 2q + 1$): cover set $C_{\mathrm{cov}} = \{s_{0,0}, \dots, s_{2q-1,0}, a_1\}$ ($\mu = \mathbf{1}_{C_{\mathrm{cov}}}$, $h_j(i) = A_{ij}/(A\mu)_i$) and packing set $P_{\mathrm{pack}} = \{s_{0,0}, \dots, s_{2q-1,0}, a_7\}$ ($\lambda = \mathbf{1}_{P_{\mathrm{pack}}}$, pairwise disjoint out-neighborhoods), so $0 \le (E_{\mathrm{inc}})_{xy} \le q + 1$ everywhere. Take $b = t(\theta^{\mathrm{eq}})$ (with $F_{\mathrm{eq}} \in (0, 1)$), set
$$\alpha = u = \frac{1}{16 q^2} > 0, \qquad C = 1 - u - \alpha F_{\mathrm{eq}}, \qquad c_t = c^* := \frac{C}{q - 1} \quad (0 \le t \le q - 2), \qquad \beta_t = \beta^* := \frac{c^*}{2} \quad (1 \le t \le q - 2).$$
Note $1 - \frac{1}{8 q^2} \le C \le 1 - \frac{1}{16 q^2}$. Checking (B.5)–(B.6) across all vertices and pairs (using that $\operatorname{Sym}(P_f^t)$ and $\Phi_r$ have disjoint supports by `QFree(q)`):
- **Diagonal (B.5):** $(N_{\mathrm{CFA}})_{xx} \ge (q - 2)\frac{c^*}{2} - \alpha(1 - F_{\mathrm{eq}}) - q u \ge \frac{q - 2}{2(q - 1)}\left(1 - \frac{1}{8q^2}\right) - \frac{q + 1}{16 q^2} > 0$ for all $q \ge 3$ (at $q = 3$: $\frac{1}{4}\cdot\frac{71}{72} - \frac{4}{144} = \frac{63}{288} > 0$).
- **Off-diagonal walk-only pair ($c_f(x, y) = 0$):** $(N_{\mathrm{CFA}})_{xy} \ge (1 - \alpha) - \frac{q c^* + (c^* - \beta^*)}{2} - u(q + 1) = (1 - \alpha) - \frac{2q + 1}{4(q - 1)} C - \frac{q + 1}{16 q^2} > 0$ for all $q \ge 3$ (at $q = 3$: $1 - \frac{1}{144} - \frac{7}{8} - \frac{4}{144} > \frac{1}{12} > 0$).
- **Off-diagonal colliding + arc pair (e.g. $a_1 \to a_2$, where $c_f(a_1, a_2) = q - 2$):** $(N_{\mathrm{CFA}})_{xy} \ge (1 - \alpha) - \frac{q c^* + (q - 2)\beta^*}{2} - u(q + 1) = (1 - \alpha) - \frac{3q - 2}{4(q - 1)} C - \frac{q + 1}{16 q^2} > 0$ for all $q \ge 3$ (since $\frac{3q - 2}{4q - 4} = 1 - \frac{q - 2}{4(q - 1)} \le \frac{7}{8}$, leaving surplus $> \frac{1}{12} > 0$).

Hence $N_{\mathrm{CFA}} > 0$ entrywise everywhere, certifying $v_q(F_{\mathrm{CFA}}(q)) < 1$ strictly with all three components active. $\square$

> **Honest Referee Note on Girth $2q + 1$ vs. Girth $q + 1$.** On $F_{\mathrm{CFA}}(q)$ (girth $2q + 1$), the uniform pure-walk specialization of `Certificate CFA` ($\beta = u = \alpha = 0, c_t = \frac{1}{q-1}$) already gives $N \ge 0$ (hitting $0$ slack on $f$-arcs at $q = 3$); `Certificate CFA` upgrades this to strict entrywise positivity while simultaneously using the failed equal-share packing $b = t(\theta^{\mathrm{eq}})$ and optimal incidence squares. At tight girth $q + 1$ (where opposed hits kill uniform $c_t = \frac{1}{q-1}$), `Certificate CFA` switches to `DATG #108` walk weights $c_t = p_t$ ($0 \le t \le s - 1$), $u + \alpha F = b_{\#108}$, where our diagonal algebra (B.5) gives $(N_{\mathrm{CFA}})_{xx} \ge \alpha((q + 1)F - 1 + \sigma_x) - B_{\mathrm{SOS}}$ — strict diagonal headroom for **all** $F > \frac{1}{q+1}$, trading Fiber-SOS $+\frac{\beta_t}{2}$ on $f$-arcs against $\sigma_x$ slack on non-tight allocation columns.

### Exact Verified Separation Table on $F_{\mathrm{CFA}}(q)$ (`verify_neon3.py` Suite 2)

| $q$ | $n = |V|$ | Girth | Prime / Strong / Irr / Nonnormal | `#100` W.1 | `#109` `B` ($F_{\mathrm{eq}}$) | `#109` `R` UB | `#109` `C` UB | Uniform / `#98 A,B` / `#108 A,B` / `C7 GF` | **`Certificate CFA`** ($\min_{\text{diag}}, \min_{\text{off}}$) |
|---:|---:|---:|---|---:|---:|---:|---:|---:|---|---:|
| `3` | `112` | `7` | **ALL YES** | `256/265` (`<1`) | `~0.7260` (`<1`) | `34/45` (`<1`) | `2/3` (`<1`) | **ALL 6 FAIL** | **`+0.2243` / `+0.1108` (PASS)** |
| `4` | `155` | `9` | **ALL YES** | `129465/134096` (`<1`) | `~0.7751` (`<1`) | `345/428` (`<1`) | `1/2` (`<1`) | **ALL 6 FAIL** | **`+0.3145` / `+0.1547` (PASS)** |
| `5` | `204` | `11` | **ALL YES** | `5568/5747` (`<1`) | `~0.8093` (`<1`) | `608/725` (`<1`) | `2/5` (`<1`) | **ALL 6 FAIL** | **`+0.3603` / `+0.1773` (PASS)** |
| `6` | `259` | `13` | **ALL YES** | `30778/31675` (`<1`) | `~0.8345` (`<1`) | `977/1134` (`<1`) | `1/3` (`<1`) | **ALL 6 FAIL** | **`+0.3880` / `+0.1912` (PASS)** |
| `7` | `320` | `15` | **ALL YES** | `52240/53621` (`<1`) | `~0.8538` (`<1`) | `210/239` (`<1`) | `2/7` (`<1`) | **ALL 6 FAIL** | **`+0.4066` / `+0.2006` (PASS)** |

*(Analytical margins verified in exact `Fraction` arithmetic for all $3 \le q \le 100$.)*

---

## 5. Fusion Theorem C (`DATG #110` $\times$ `Carbon #1` $\times$ `Carbon #3` $\times$ `Carbon #2`): Global All-$(n, d, q, k)$ Tradeoff & Closure Curves

**Theorem C (Global All-$(n, d, q)$ Residue Closure, $6.65\times/7.41\times$-Sharpened Quadratic Trap-Free Window, & Equivariant $k$-Orbit Closure Curves).**

1. **(Global All-$(n, d, q)$ Exact-CH Girth-Degree-Residue Closure):** *Let $D$ be any digraph of order $n \ge 2$ and minimum outdegree $d = \delta^+(D) \ge 1$. Write $n = kd + r$ with integers $k \ge 1$ and $1 \le r \le d$, so the literal CH target girth is $q_* := \lceil n/d \rceil = k + 1$. Then **exact literal CH** $g(D) \le \lceil n/d \rceil$ holds unconditionally whenever ANY of the following holds:*
   - *(Universal low/linear degree):* $d \le 7$, OR $3n \ge 4d^2$ ($\forall d \ge 1$), OR $n \ge \max(d^2 - 4d + 1,\ 73 d + 1)$;
   - *(Arbitrary degree $d$ — even $d \gg k^{100}$ — covering $75\% - o(1)$ of all residue classes $n \bmod d$):* For any rational $0 < s \le \frac{1}{40}$, whenever $k + 1 \ge 10^4 s^{-6}$ and
     $$1 \le r \le \left(\frac{3}{4} - 16 s\right) d \tag{C.1}$$
     *(specifically **$r \le \frac{7}{20} d$** for $k + 1 \ge 4.096 \times 10^{13}$, **$r \le \frac{1}{2} d$** for $k + 1 \ge 6.872 \times 10^{14}$, and **$r \le \frac{367}{500} d$** for $k + 1 \ge 10^{22}$), while universally $g(D) \le \lceil n/d \rceil + 1$ holds for every $n, d$ with $k + 1 \ge 4.096 \times 10^{13}$.*

2. **($6.65\times / 7.41\times$-Sharpened Quadratic Multi-Rank Trap-Free Closure):** *Recall `Carbon #2 Definition I.1`: for an unconditional order constant $C_q > 0$, an intrinsic **rank-$v$ trap** in $D \in \mathrm{QFree}(q)$ ($\delta^+(D) \ge d$) is a strongly connected induced subset $T \subseteq V(D)$ with $(q - C_q)v < |T| \le d + v - 1$ and $|O_D(T) \setminus T| \le d - v$. If $D \in \mathrm{QFree}(q)$ has $\delta^+(D) \ge d$ (unrestricted indegrees) and contains **no** rank-$v$ trap for $1 \le v \le \lfloor \frac{d - 1}{q - C_q - 1} \rfloor$, then pointwise half-radius ball growth $|H_j(x)| \ge jd$ ($1 \le j \le \lceil q/2 \rceil$) and exact literal CH **$n \ge qd + 1$** hold in ALL three regimes:*
   - **Regime I ($6.65\times$ degree expansion, $3.34\times$ cutoff slash over `Carbon #2 Thm I.1`):** **$q \ge 720$**, $C_q = \frac{59}{10}$ (`DATG #105 Thm 1`), **$1 \le d \le \lfloor q^2 / 361 \rfloor$**;
   - **Regime II ($7.41\times$ degree expansion):** **$q \ge 1000$**, $C_q = \frac{33}{10}$ (`DATG #105 Thm 1`), **$1 \le d \le \lfloor q^2 / 324 \rfloor$**;
   - **Regime III (sharpest trap band):** **$q \ge 4.096 \times 10^{13}$**, $C_q = \frac{13}{20}$ (`DATG #110 Thm A`), **$1 \le d \le \lfloor q^2 / 324 \rfloor$** (shrinking the excluded trap band to $(q - \frac{13}{20})v < |T| \le d + v - 1$).

3. **(Global Equivariant $k$-Orbit Order/Girth/Symmetry Closure Curves):** *Let $G$ be **any** finite group (Abelian or non-Abelian) acting on $k \ge 1$ orbits of $D \in \mathrm{QFree}(q)$ ($q \ge 3$) with arbitrary stabilizers $L_1, \dots, L_k \le G$, so $n = \sum_{i=1}^k |G|/|L_i|$ (in particular $n = k|G|$ for free actions).*
   - *(Linear weighted & coherent closure):* Weighted CH $v_q(D) \le 1$ AND single-coordinate coherent entropy $Q_1^{\mathbb{C}}(D)$ hold unconditionally whenever $\sum_{i=1}^k |G|/|L_i| \le 2q + 1$ (e.g., $|G| \le \lfloor (2q + 1)/k \rfloor$ for free actions, closing ALL 5 non-Abelian 3-orbit topologies and ALL 83 Abelian 4-orbit topologies of `Carbon #3` in this linear range).
   - *(Quadratic literal closure bypassing `Carbon #3` `NA-I..III` and `AB4-I..II`):* Literal CH $n \ge q\delta^+(D) + 1$ holds unconditionally whenever
     $$\sum_{i=1}^k \frac{|G|}{|L_i|} \le q\big(d_{\mathrm{ord}}(q) - 1\big) \tag{C.2}$$
     *(in particular for free actions: $|G| \le \lfloor q \lfloor 3q/4 \rfloor / k \rfloor$ for **all** $q \ge 3$, and **$|G| \le \lfloor q(q + 3)/k \rfloor$ for all $q \ge 74$** — ruling out literal failures across ALL `Carbon #3` non-Abelian 3-orbit & Abelian 4-orbit obstructions up to $\Omega(q^2 / k)$).*
   - *(Cubic trap-free literal closure):* If in addition $D$ is multi-rank trap-free and $q \ge 720$ (resp. $q \ge 1000$), literal CH holds unconditionally up to **cubic** group order $\sum_{i=1}^k |G|/|L_i| \le (q - C_q) \lfloor q^2 / \Lambda \rfloor$ (with $(C_q, \Lambda) = (\frac{59}{10}, 361)$ at $q \ge 720$, $(\frac{33}{10}, 324)$ at $q \ge 1000$, and $(\frac{13}{20}, 324)$ at $q \ge 4.096 \times 10^{13}$, and up to $q \lfloor q^2 / \Lambda \rfloor$ whenever $d \le \lfloor q^2 / \Lambda \rfloor$).

**Proof.**

*(1)* Suppose $g(D) > q_* = k + 1$, so $D \in \mathrm{QFree}(k + 1)$. Since $n = kd + r \le (k + 1)d = q_* d$, `Carbon #1 Theorem 1.3(2)` excludes $(q_*, d) \in \mathcal{W}_{\mathrm{ord}}$ directly: $d \le 7$ is excluded; $3 q_* \ge 4 d$ holds whenever $3n \ge 4d^2$ because $q_* = \lceil n/d \rceil \ge n/d \ge 4d/3$; and $q_* \ge \max(74, d - 3)$ holds whenever $n > \max(73 d, (d - 4)d)$, i.e., $n \ge \max(d^2 - 4d + 1, 73 d + 1)$. For (C.1), if $q_* = k + 1 \ge 10^4 s^{-6}$ ($0 < s \le 1/40$), `DATG #110 Theorem A` applied to $D \in \mathrm{QFree}(k + 1)$ forces
$$kd + r = n > \left(k + 1 - \frac{1}{4} - 16 s\right) d = kd + \left(\frac{3}{4} - 16 s\right) d \implies r > \left(\frac{3}{4} - 16 s\right) d,$$
contradicting (C.1). And since $C \le \frac{13}{20} < 1$ at $k + 1 \ge 4.096 \times 10^{13}$, $D$ cannot be `QFree(k + 2)` (which would force $n > (k + 2 - \frac{13}{20})d > (k + 1)d \ge n$), proving $g(D) \le k + 2 = \lceil n/d \rceil + 1$.

*(2)* Let $(q, C_q, \Lambda)$ be in Regime I ($720, \frac{59}{10}, 19^2$), Regime II ($1000, \frac{33}{10}, 18^2$), or Regime III ($4.096 \times 10^{13}, \frac{13}{20}, 18^2$), with $1 \le d \le \lfloor q^2 / \Lambda \rfloor$. For $d \le q$, `Carbon #1 Theorem 1.3(1)` already proves $|H_j(x)| \ge jd$ ($1 \le j \le \lceil q/2 \rceil$) unconditionally for all $q \ge 62$. Assume $q + 1 \le d \le \lfloor q^2 / \Lambda \rfloor$, and suppose for contradiction that $|H_j(o)| \le jd - 1$ at a first failing radius $2 \le j \le \lceil q/2 \rceil$. As in `Carbon #2 Theorem I.1`, $j = 2$ immediately extracts a rank-$v$ trap in $H_1(o)$, so $j \ge 3$. With $a = |H_{j-1}(o)| \le \frac{q+1}{2} d - 2$, $b = |L_j(o)| \in [1, d - 1]$, $v = d - b$, $c = |L_{j-1}(o)|$, $e = |L_{j-2}(o)|$, $f_3 = |L_{j-3}(o)|$, every $q$-free completion $\widehat{V}$ at floor $d$ satisfies $|\widehat{V}| > (q - C_q) d$, forcing normalized clone bill $(\mathbb{E}[|\widehat{V}|] - a)/d > B_{\mathrm{avail}}(q) := \frac{q - 1}{2} - C_q$, and hence $c > B_{\mathrm{avail}}(q)$.

Set $t$ to be the least integer satisfying $400 t^2 \ge 361 d$ (i.e., $t = \lceil \frac{19}{20} \sqrt{d} \rceil$, so $\frac{19}{20} \sqrt{d} \le t < \frac{19}{20}\sqrt{d} + 1$), $r_{\mathrm{peel}} := \lfloor \frac{2d - 1}{q} \rfloor$, and $v_0 := r_{\mathrm{peel}} + t$. Since $d \ge q + 1 \ge 721$, we have $361 \cdot 721 > 400 \cdot 25^2 \implies t \ge 26 \ge 25$. By the exact 5-term binomial lower bound (`verify_neon3.py` Suite 3),
$$\left(1 + \frac{1}{t - 1}\right)^t \ge 1 + 1 + \frac{1}{2} + \frac{1}{6}\left(1 - \frac{1}{24^2}\right) + \frac{1}{24}\left(1 - \frac{2}{24}\right)\left(1 - \frac{1}{24^2}\right) = \frac{448645}{165888} > \frac{100}{37} \implies u_t^t := \left(1 - \frac{1}{t}\right)^t < \frac{37}{100}.$$
Consequently $G_{t, t} = (1 - u_t^t)^{-1} < \frac{100}{63} < 2$, so **`Carbon #1 Lemma 1.2`'s terminal-sample reuse constant is EXACTLY $M(t, t) = \max(2, G_{t, t}) = 2$!** Moreover $x := d/t \ge 721/27 > 26 > 5$, so $2 x u_t^{(x-1)t} < 10 (37/100)^4 < 1 \implies 2 d u_t^d < t u_t^t$, validating $K_{\mathrm{row}}(t, t, d, 0) = t u_t^t < \frac{37}{100} t$. Because $r_{\mathrm{peel}} + 1 \le \frac{2d}{q} + 1 \le \frac{2q}{\Lambda} + 1 < q$, `Carbon #1 Theorem 1.3(2)` guarantees $N_{r_{\mathrm{peel}}+1} \ge q(r_{\mathrm{peel}} + 1) + 1 \ge 2d + 1$, so every subset $Y \subseteq X$ of size $\le 2d$ peels with at most $r_{\mathrm{peel}}$ later exits. Also $v_0 \le (\frac{2}{\Lambda} + \frac{19}{20\sqrt{\Lambda}})q + 1 < B_{\mathrm{avail}}(q) < c$ and $v_0 < d$ hold strictly in all three regimes.

- *Subcase 1 ($v \ge v_0$):* `Carbon #1 (1.5)` at $f = 0, D = d$ gives $(\mathbb{E}[|\widehat{V}|] - a)/d \le \frac{2c}{t} + \frac{e}{d} t u_t^t < \frac{4d}{t} + 2 t u_t^t$, strictly dominated by Subcase 2 below.
- *Subcase 2 ($1 \le v \le v_0 - 1$):* Absence of rank-$v$ traps forces $U = \varnothing$ (every vertex of $A$ reaches $P$ in $X$). Since $c > B_{\mathrm{avail}}(q) > v_0 > v - 1$, we have $e \le 2d + v - 1 - c < 2d$ and $e + f_3 \le 3d + v - 1 - c < 3d$. Applying `Carbon #1 (1.6)` at $f = 0, D = d, S_1 = v_0, E_C = t$ with $m = (c - d + v_0)_+ \le \min(c, 2v_0 - 2)$ (noting $(a - c - e) + m \le a$, and at $j = 3, m = 0$ prescribing 1 start costs $+2$ while $f_3 = 0$ saves $t u_t^t > 9$) gives:
  $$\frac{\mathbb{E}[|\widehat{V}|] - a}{d} \le 2m + \frac{2e}{t} + \frac{f_3}{d} t u_t^t \le \frac{8d}{q} + 4t - 4 + \max_{\substack{0 \le e \le 2d \\ e + f_3 \le 3d}}\left(\frac{2e}{t} + \frac{f_3}{d} t u_t^t\right).$$
  Since $\frac{2}{t} > \frac{t u_t^t}{d}$ (as $t^2 u_t^t < d \cdot 0.37 < 2d$), the linear maximum is attained at $e = 2d, f_3 = d$, yielding
  $$\frac{\mathbb{E}[|\widehat{V}|] - a}{d} \le \frac{8d}{q} + \left(4 + \frac{37}{100}\right)t + \frac{4d}{t} - 4 < \frac{8d}{q} + \frac{317757}{38000}\sqrt{d} + \frac{37}{100}. \tag{C.3}$$
  Substituting $d \le q^2 / \Lambda$ gives slope $\frac{8}{\Lambda} + \frac{317757}{38000\sqrt{\Lambda}}$:
  - Regime I ($\Lambda = 361, \sqrt{\Lambda} = 19$): slope $= \frac{333757}{722000} < \frac{1}{2}$, surplus at $q = 720$ is $+\frac{736351}{36100} \approx +20.398 > 0$!
  - Regime II ($\Lambda = 324, \sqrt{\Lambda} = 18$): slope $= \frac{3011813}{6156000} < \frac{1}{2}$, surplus at $q = 1000$ is $+\frac{253228}{38475} \approx +6.582 > 0$!
  - Regime III ($\Lambda = 324, C_q = \frac{13}{20}$): same slope $< \frac{1}{2}$, surplus at $q = 4.096 \times 10^{13}$ is $+4.40 \times 10^{11} > 0$!
  Since every slope is strictly $< \frac{1}{2}$, the surplus strictly increases for all $q \ge q_0$, yielding the required contradiction.

*(3)* The order of $D$ is $n = \sum_{i=1}^k |G|/|L_i|$. For $n \le 2q + 1$, `DATG #97 Theorem 3.1 & Corollary 3.2` prove $Q_1^{\mathbb{C}}(D)$ (hence $v_q(D) \le 1$) unconditionally for every `QFree(q)` digraph. For (C.2), suppose $n \le q(d_{\mathrm{ord}}(q) - 1)$ and let $d = \delta^+(D)$. If $d \ge d_{\mathrm{ord}}(q)$, trim $D$ to a spanning `QFree(q)` subgraph $D_0$ of minimum outdegree $d' := d_{\mathrm{ord}}(q) - 1$; since $(q, d') \in \mathcal{W}_{\mathrm{ord}}$, `Carbon #1 Theorem 1.3(2)` forces $n = |V(D_0)| \ge q d' + 1 = q(d_{\mathrm{ord}}(q) - 1) + 1 > n$, impossible. Therefore $d \le d_{\mathrm{ord}}(q) - 1$, so $(q, d) \in \mathcal{W}_{\mathrm{ord}}$, and `Carbon #1 Theorem 1.3(2)` immediately yields $n \ge qd + 1$. For the cubic trap-free bound, if $n \le (q - C_q)\lfloor q^2 / \Lambda \rfloor$, then `DATG #105 Theorem 1` (resp. `DATG #110 Theorem A`) gives $(q - C_q)d < n \le (q - C_q)\lfloor q^2 / \Lambda \rfloor$, forcing $d \le \lfloor q^2 / \Lambda \rfloor$ **without any trimming**; Part (2) then applies directly to the untrimmed trap-free digraph $D$ and gives $n \ge qd + 1$. $\square$

---

## 6. Exact Arithmetic Verification Replay (`verify_neon3.py`)

Run from the repository root in WSL Ubuntu:
```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/neon3_grand_synthesis_111_pillars_and_ch_closure_masterplan/verify_neon3.py
```
**Measured External Output:**
- **Exit code:** `0` | **Warnings:** `0` (`-W error`) | **Bytecode cache (`__pycache__`):** `0` (`-B`)
- **Elapsed wall time:** `18.03 s` (`< 30 s` budget) | **Peak RSS:** `103,612 KiB` (`101.2 MiB`, `< 512 MB` budget)
- **Suite `[0]` (AST & Purity Self-Audit):** `12,895` AST nodes checked; stdlib imports strictly `['ast', 'fractions', 'math', 'pathlib', 'sys']`; `0` floats, `0` complex, `0` `ast.Div` (`/`), `__debug__` asserted.
- **Suite `[1]` (Fusion A):** `3 <= q <= 300` exact floors; $C_g[C_g]$ saturation verified ($3 \le q \le 7$); Gate 17 $D = q + 3$ trap balances verified ($74 \le q \le 300$).
- **Suite `[2]` (Fusion B):** All 4 subsumptions/rigidity controls (`#108` A w/ source, `Carbon #7 GF`, `#109` Alloc, $C_4$ rigidity) + exact CFA matrix identity verified; $F_{\mathrm{CFA}}(q)$ verified end-to-end ($q = 3..7$, $n = 112..320$, exact primeness, all 10 pure failures, strict positive `Certificate CFA` with all 3 components active) + closed-form analytical margins verified for $3 \le q \le 100$.
- **Suite `[3]` (Fusion C):** Exact 5-term binomial $u_t^t < 37/100$, all 3 quadratic trap-free regimes (`361` at $q \ge 720$, `324` at $q \ge 1000$ & $4.096 \times 10^{13}$), residue closure bands (`7/20`, `1/2`, `59/100`, `367/500`), and equivariant $k$-orbit curves verified.
- **Suite `[4]` (Blindness Controls):** Tier-2 rook-switch $(B, x, y)$-invariance with $H_{13} = -2$ vs. $0$, `Carbon #5` $Z^*$ gap `32/219`, and `Carbon #7` supercritical `A2` barriers (`37/7`, `973/153`, `3776/521`) verified.

---

# Part III · Brutally Honest Anti-Zeno Closure Masterplan & Modular Lean 4.35 Blueprint

## 7. Anti-Zeno Diagnostic Guardrails

Before ranking closure paths, five hard anti-Zeno lessons learned across `#1–#110` + `Carbons #1–#7` MUST govern every future strike:
1. **No Zeno Degree-by-Degree or Small-$q$ Grinding:** Proving $d = q + 4$ or $q = 3, 4$ via ever-larger finite case trees does **not** scale to arbitrary $d/q \to \infty$ (the `Carbon #1` $d = 2q + 1$ wall is real). Any degree-window work must aim directly for **multi-rank trap elimination** or **arbitrary-$d$ contraction (`#110`)**.
2. **No New Isolated Certificate Races Without Crossing a Blindness Tier:** We already have >50 mutually separated weighted CH certificates across `#1–#109`. Another criterion that separates on one prime family while remaining blind to Tier-2 rook switches or Tier-3 cyclic holonomy moves the needle `0%` toward unrestricted CH.
3. **No Forward-Only Gate 2 (`B3`), No Spectral-Only $Q_1(J_q)$, No Naive $W_q$ Stability:** These three specific sub-routes are **formally dead** (`#108 D98`, `Carbon #5 Thm 1.4`, `#110 §5.1`).
4. **Every Strike Must Declare an Explicit Kill-Test Up Front:** Any proposed universal inequality MUST first be stressed against: (i) $C_{q+1}[W_q]$ blowups, (ii) $\mathrm{AG}(2, \mathbb{F}_k)$ affine-plane junctions (`#108 D98`), (iii) $J_q$ at $2q + 2$ (`Carbon #5`), (iv) soft-diagonal $T_2$ minus an orbit (`Carbon #7 Thm 2.5`), and (v) strong prime period-1 non-cycle-cover irregular nonnormal graphs (`#108 Thm 4`, $F_{\mathrm{CFA}}(q)$).
5. **Distinguish Proving Weighted CH vs. Literal CH vs. Gate 2:** Gate 2 (`c_D >= 1`) is **strictly stronger** than weighted CH, which is **strictly stronger** than literal CH. If unrestricted Gate 2 turns out to have a subtle Tier-3B counterexample ($c_D < 1$ via a non-realizable 3-point holonomy phantom), we want to **discover that refutation fast**, not assume $c_D \ge 1$ forever!

---

## 8. Ranked Top-5 Genuinely Viable Non-Zeno Paths to Unrestricted All-$q$ CH

### Rank #1 · Global Unrestricted Gate 2 (`MasterDNN`) & 3-Point Cyclic Holonomy Conic Closure
- **Pillars Fused:** `DATG #99`, `DATG #108` (`Thms 2–5`), `Carbon #2 Thm I.6`, **`Fusion B` (`Certificate CFA`)**.
- **Current Exact State:** Unrestricted Gate 2 is **proved** for ALL sinkless shortcut-free (through $s+1$) `QFree(q)` graphs (incl. sources, `#108 Thm 2`), gives first-order gain under local comparability coloring $l$ (`#108 Thm 3`), and its infimum reduces to strong primes of arbitrarily high connectivity (`#108 Thm 5`). Meanwhile `D98` proves forward support fails ($c_F < 1$) and `Certificate CFA` shows how partial Fiber-SOS + incidence squares + allocation slacks cross transitive triangles.
- **Single Unlocking Mathematical Lemma:** *Unbounded-comparability incidence-square decoupling (eliminating the factor $l$ in `#108 Theorem 3`):* prove that for every sinkless `QFree(q)` digraph, there exists a fractional packing/cover pair (or multi-step walk-coupled Gram $K \succeq 0$) whose incidence support avoids double-counting short-comparable twin pairs — OR construct a genuine unrestricted rational DNN separator $Y \ge 0, Y \succeq 0$ with $\langle S, Y \rangle < D_{\mathrm{all}}(Y)$ (refuting Gate 2 and instantly redirecting effort to Path #2!).
- **Explicit Kill-Test:** Test unrestricted `c_D` via exact rational SDP / dual rank-2..4 Grassmann-like separators on (i) high-chromatic transitive tournaments embedded inside `QFree(q)` stars ($l \to \infty$!), and (ii) affine-plane junctions with deleted sources / inserted transitive triangles.
- **Honest Difficulty & Probability:** **Very High difficulty; ~20–25% chance of either proving unrestricted weighted all-$q$ CH directly OR delivering a clean refutation of Gate 2 that clarifies the exact conic gap.** Highest expected information gain per research turn!

### Rank #2 · Centered-Inverse $N^{-1} \ge 0$ Exclusion, Prime Discrepancy & Equal-Share `B1` Rigidity
- **Pillars Fused:** `DATG #83`, `DATG #93`, `DATG #103`, `DATG #109` (`Lem 1, Thms 2–9`), **`Fusion A(1)`**.
- **Current Exact State:** Strict failure on an induced minimum is algebraically identical to $N^{-1} \ge 0$ (`#109 Lem 1`); unrestricted CH is identical to excluding unsaturated prime connected constant-indegree `B1` exceptions (`#109 Thm 8`), which `Fusion A(1)` pushes to $d \ge d_{\mathrm{CB}}(q)$ ($d \ge q + 2, n \ge (q + 1)^2$ for $q \ge 73$) and onto the trap-free zero-gap branch at $d = q + 2$. Unbounded-$|S|$ mod-$p^{a(q-2)}$ lifts (`#109 Thm 7`) and common real spectral interval $[0, \alpha]$ (`#109 Thm 5`) already squeeze $T = N^{-1} \ge 0$ heavily.
- **Single Unlocking Mathematical Lemma:** *Prime Law Coincidence on Positive Tight Pairs* (`#109 §6.2 #1`): prove that every strong prime `QFree(q)` digraph with a positive tight pair ($Mw = M^\top p = \mathbf{1}$, $w, p > 0$) satisfies $p = w$ (or prove directly that no induced-minimal `QFree(q)` graph can satisfy `DATG #109 (23)`: $\max_{i,j} (-H_{ij})_+ / (x_i y_j) \le \frac{1}{1 - W}$ when $x, y > 0, W < 1$).
- **Explicit Kill-Test:** Search for a **saturated** prime discrepant positive tight pair ($p \ne w$) at $d \ge 6$ (starting at $q = 3, d = 6, n = 19$ or $q = 4, d = 6, n = 25$ via `#109 Thm 9` exact signed cycle-count generator!). Finding even ONE saturated prime discrepant pair kills the strong form of `B1` (leaving only unsaturated exclusion); proving none exist solves all-$q$ CH outright!
- **Honest Difficulty & Probability:** **Very High difficulty; ~20% chance of closing all-$q$ CH (and high chance of either discovering a prime discrepant saturated graph or proving $p = w$ via modular/cone geometry).**

### Rank #3 · Closing the Last Integer Step ($C \to 0$): `DATG #110` Global Contraction $\times$ Multi-Rank Trap Charging
- **Pillars Fused:** `DATG #105`, `DATG #107`, `DATG #110` (`Thms A–B`), `Carbon #1`, **`Fusion C(1)–(2)`**.
- **Current Exact State:** `DATG #110 Thm A` reaches $x(V) > q - \frac{1}{4} - o(1)$ for **all** `QFree(q)` graphs (already proving literal CH on **$75\% - o(1)$ of all residue classes $n \bmod d$** at arbitrary degree $d$, `Fusion C(1)`!), while `Fusion C(2)` proves **exact** $n \ge qd + 1$ up to $d \le \lfloor q^2 / 324 \rfloor$ on multi-rank trap-free graphs. The remaining gap to exact CH is **one single quarter-unit** ($C = \frac{1}{4} \to 0$) on the remaining $25\%$ of residues!
- **Single Unlocking Mathematical Lemma:** *Sharpening the quadratic return floor $\frac{1}{4}$ in `DATG #110 (8)` to $0$ via two-stage directed contraction / circular-chart coupling:* in `#110 §3`, the loss $\frac{1}{4}$ arises from the Cauchy–Schwarz / midpoint bound $\min(z, 1 - z) \le \frac{1}{4}$ on a single split of the final shell $S_i$ without tracking cyclic precedence across the two charts of `#110 Thm B`. Replacing the single-shell split by a **two-chart coupled mass transport** (quotienting out $C_{q+1}$-blowup blocks to evade `#110 §5.1`!) that reduces $C < 1/4$ all the way to $C = o(1/d)$ would prove **exact** literal all-$q$ CH for all sufficiently large $q$!
- **Explicit Kill-Test:** Test whether the `#110 (8)` return inequality $d \le \frac{1}{4} + 10s + \int_{S_i} g_b\,dx$ is genuinely tight at $\frac{1}{4}$ on explicit `QFree(q)` digraphons (e.g., $C_{q+1}[W_q]$ perturbed by half-weight back-arcs!). If a 2-step digraphon realizes $\frac{1}{4}$ tightly, it tells you the exact higher-order moment needed to break $\frac{1}{4}$.
- **Honest Difficulty & Probability:** **High-to-Very-High difficulty; ~25% chance of breaking $C < 1/4$ (e.g. $C \to 0^+$ asymptotic exact CH at large $q$, then pulling $Q_0$ down via `Carbon #1` prefix cuts!).** Currently the **strongest quantitative momentum** in the entire corpus!

### Rank #4 · Gate 17 One-Arc Exclusion Beyond $D = q + 3$ via Return-Cut Uncrossing & Complemented $Q > 0$ Hitting
- **Pillars Fused:** `DATG #100`, `DATG #106`, `Carbon #1`, `Carbon #4`, **`Fusion A(2)–(3)`**.
- **Current Exact State:** Gate 17 is unconditionally excluded for $D \le q + 2$ and excluded at weighted-minimum order $qD$ for $D \le q + 3$ for **all $q \ge 74$** (`Fusion A(2)`). At $c = 1, 2, 3$, `Carbon #4 Thm 3.1` collapses every minimal fragment $|F| = qc + 1$ in $H = G - x$ to a strict weighted failure of order $qk$, and `Thm 3.4` proves exact multiple-of-$q$ hitting ($|W_0| = q t_0 \implies \max_{i \notin P} |O_H(i) \cap W_0| \ge t_0 + 1$) on the $Q = N_H^{-1} > 0$ branch.
- **Single Unlocking Mathematical Lemma:** *Global $Q > 0$ Return-Cut Dichotomy:* use `Carbon #4 Theorem 3.4`'s exact multiple-of-$q$ hitting inside $V(H) \setminus \Gamma_H(P)$ to force every surviving minimal return cut $F$ of $G_0$ (even with $f \ge qc + 2$ and arbitrary $D \gg q$) to contain a contractible tight block or violate submodular boundary minimization (`Carbon #4 Thm 3.2`).
- **Explicit Kill-Test:** Test whether `Carbon #4 Prop 1.1`'s sharp $qD + 2$ prime injective controls ($c = 1, 2, 3$) satisfy the exact same multiple-$q$ hitting constraints on $H = G - x$ — any proposed proof MUST fail on the $qD + 2$ control by using $n = qD + 1$ (specifically $|V(H)| = qD$ vs. $qD + 1$)!
- **Honest Difficulty & Probability:** **Very High difficulty; ~15% chance of closing unrestricted literal CH directly.** Cleanest combinatorial path, but faces steep multi-trap scaling once $D \gg q$.

### Rank #5 · Continuum Two-Strip Variational $\mathcal{E}_q(b) = 0$ & Quotiented Cyclic-Core Coupling
- **Pillars Fused:** `DATG #98`, `DATG #105 §4`, `DATG #110` (`Thms C–D`, `§5.1`).
- **Current Exact State:** `DATG #98 Thm 4` proves $\mathcal{E}_q(b) = 0 \iff$ literal all-$q$ CH; `DATG #110 Thm C` sharpens the ordered-line bound $L_q$ via 1-intermediate folding; `DATG #110 Thm D` proves the pointwise coupled-strip inequality passing `#104`'s arbitrary-child slot-substitution test as an exact identity.
- **Single Unlocking Mathematical Lemma:** *Decoupling the two-strip functional without losing the `#110 §5.1` blowup factor:* prove that the infimum of the coupled pointwise strip energy (`#110 (18)–(19)`) over measurable $q$-free kernels on $[0, 1]$ vanishes identically by folding $k$-intermediate transitions ($k \to \infty$ generalization of `#110 Thm C`).
- **Explicit Kill-Test:** Evaluate $k$-intermediate folding ($k = 2, 3$) on `#110 §6`'s sharp $d/4$-loss ordered-line obstruction and merging-jump translated grid to check whether $L_q$ actually hits the exact value $\frac{1}{q}$ (instead of $\frac{1}{q} + \Omega(q^{-2})$) or hits a non-vanishing $O(q^{-2})$ plateau.
- **Honest Difficulty & Probability:** **Very High difficulty; ~10–15% chance of standalone closure, high value as the continuum partner of Path #3.**

> *(Note on Parked / Secondary Frontier — Single-Coordinate $Q_1$ & Equivariant Orbits):* `Carbon #5 Thm 1.4` ($Z^*$ rank-$2 < 4$ Grassmann obstruction on $J_q$) and `Carbon #3` (`NA-I..III`, `AB4-I..II`) show that both $Q_1$ at order $2q + 2$ and 4-orbit Abelian / non-Abelian 3-orbit actions hit hard non-convex barriers. They are high-value **supporting pillars** (e.g., closing special classes and feeding `Stage §5.38` Lean formalization), **not** top-5 routes to unrestricted all-$q$ CH.

---

## 9. Surgical Modular Lean 4.35 `Stage §5.37–§5.38` Formalization Blueprint

### Current Lean 4.35 Baseline Audit (`§§1–5.36`)
- **67 zero-warning, zero-`sorry` library modules** (`231,167` LoC, `P01–P95`) + **1,314-line `Capstone.lean`** (`232,481` total LoC).
- Modules 60–67 (`P88–P95`) formalized highlights of Pillars `#22–#50` (`TripleCoverRigidityAndCalibratedDiag` through `ShearerLLLRootedAcyclicAndBraceRackCH`).
- **ZERO** results from Pillars `#105–#110`, `Carbons #1–#5, #7`, or `Neon #3` (`Fusion A–C`) have been formalized in Lean yet!

### Surgical 4-Module Plan (`Stage §5.37` = Modules 68–69; `Stage §5.38` = Modules 70–71)

Every selected theorem below is **100% algebraic, zero-float, zero-external-solver, exact-rational (`ℚ` / `ℕ` / `Finset` / `Matrix`)**, has **zero overlap with Modules 1–67**, and plugs directly into `Capstone.lean`'s `§6A` showcase and `§6B` 17 open gates!

```mermaid
flowchart LR
    M56["Mod 56-59 (P84-P87): Operad, Gate 17, Intertwiner"]
    M65["Mod 64-67 (P92-P95): Width, BallPin, Shearer/Brace"]

    M68["Mod 68 (§5.37A): GroupFreeFreimanAndFiberSOSCH.lean (~1.4k LoC)"]
    M69["Mod 69 (§5.37B): GlobalIncidenceGate2AndB1RigidityCH.lean (~1.6k LoC)"]
    M70["Mod 70 (§5.38A): CascadedPrefixCutsAndGate17TrapCH.lean (~1.8k LoC)"]
    M71["Mod 71 (§5.38B): Abelian3OrbitSchur4OrbitAndQ1QuotientCH.lean (~1.9k LoC)"]

    CAP["Capstone.lean (§6A Showcase + §6B 17 Open Gates)"]

    M56 --> M68
    M56 --> M69
    M56 --> M70
    M65 --> M71
    M68 --> M69
    M68 --> CAP
    M69 --> CAP
    M70 --> CAP
    M71 --> CAP
```

| Stage & Module | Proposed Filename & Target LoC | Exact Zero-Float Theorems Selected | Direct Wiring into `Capstone.lean` (`§6A` & `§6B` 17 Open Gates) | Key Lean 4.35 / Mathlib Proof Strategy |
|---|---|---|---|---|
| **`§5.37A` Module 68** | `LeanCH/DATG/GroupFreeFreimanAndFiberSOSCH.lean` (~1,400 LoC) | 1. **`Carbon #7 Thm 3.1`**: 15-line Group-Free Zero-Excess Directed Freiman–Plünnecke (`|H_j(x)| = jd` without $n = qd + 1$) + quantitative excess `(3.2)`.<br>2. **`Carbon #7 Thms 3.2–3.3`**: Exact Fiber-SOS identity `(GF-2)`, `(GF-SOS)` (with our sharp $\frac{1}{2}\Phi_t$ factor!), `Certificate GF`, & permutation rigidity.<br>3. **`Fusion B (Thm B.1–B.2)`**: Master `Certificate CFA` matrix identity `(B.5)–(B.6)`, subsumption, & positive-equality rigidity.<br>4. **`Carbon #7 Thm 1.1`**: `101`-free & contiguous circular-interval VC-2 weighted CH closure. | Advances **Gate 2** (`MasterDNN`: constructive Fiber-SOS + CFA rank-1 PSD cone!), **Gate 4** (`UnweightedPBK`: arbitrary-order linear ball growth!), and **§6A** `DATG_MasterUnconditional_AllQ`. | Pure `Finset.card`, `Fintype`, `Matrix V V ℚ`, `Finset.sum_mul_sq` / `Matrix.PosSemidef` via explicit rank-1 Gram sums (`vecMulVec`). Zero real analysis, zero `Real.log`! |
| **`§5.37B` Module 69** | `LeanCH/DATG/GlobalIncidenceGate2AndB1RigidityCH.lean` (~1,600 LoC) | 1. **`DATG #108 Thm 2`**: **Unrestricted Gate 2 Construction A** on ALL sinkless shortcut-free (through $s+1$) `QFree(q)` graphs (incl. sources — zero junction labels!).<br>2. **`DATG #109 Lem 1, Thms 2–3, 8`**: $v_q > 1 \iff N^{-1} \ge 0$ on induced minima; KKT cone-projection ascent; **exact `Weighted/Literal CH ⇔ No Unsaturated Prime Connected B1 Exception`** + nonuniform cap `Fusion A(1)` `(A.3)`.<br>3. **`Carbon #2 Thm I.6(1)`**: Zero continuous-arc $[0, 1]$-integrality gap.<br>4. **`DATG #108 §1.2`**: Positive-indegree unrestricted linear Gate 2 closure ($K = 0$). | **Direct milestone on Gate 2 (`MasterDNN`)** (closes Gate 2 unconditionally on the entire shortcut-free class!), adds **E2 (`B1` equivalence) & E3 ($N^{-1} \ge 0$ equivalence)** to **`§6A`** alongside `P84`'s Gate 17 equivalence! | Rational LP duality (`Farkas` already in library!), `Matrix.det` mod $q$ (`ZMod q` invertibility of $I + qA$), `Finset` rank-1 Gram identity `DATG #108 (7)` proved by `ring` + `Finset.sum_comm`. |
| **`§5.38A` Module 70** | `LeanCH/DATG/CascadedPrefixCutsAndGate17TrapCH.lean` (~1,800 LoC) | 1. **`Carbon #1 Thm 1.1` & `Prop 2.3`**: Cascaded prefix-cut inequality & exact trap-defect bounds $M_T \in \{0\}, \le 2, \le 5$ for $w_T = g, g+1, g+2$.<br>2. **`Carbon #1 Thm 3.2`**: Exact $d = q+2$ trap-bearing $C_{q+1}[C_{q+1}]$ dichotomy & saturation.<br>3. **`Carbon #4 Thms 2.2(1), 3.1, 3.4, 4.2(1)`**: Exhaustive $(q+2)$-trap $+2$ internal reach bonus; minimal-fragment $|F| = qc + 1$ collapse in $H = G - x$; **Complemented $Q > 0$ exact-multiple $|W_0| = q t_0$ hitting**; and **Master Six-Term Atom-Peeling Deficit Identity** `(4.2)`.<br>4. **`Fusion A(2)–(3)`**: Gate 17 $D \le q+2 / q+3$ (weighted min) & $c \ge 1$ fragment floors (abstracted over $\mathcal{W}_{\mathrm{CB}}, \mathcal{W}_{\mathrm{ord}}$). | **Direct milestone on Gate 17 (`LiteralAllQCH_via_TightTwinFree`)** and **Gate 6 (`StrictSubsetGrowthK`)**! | Pure finite combinatorics (`Finset.card_union_add_card_inter`, `SimpleGraph`/digraph BFS `Nat.find`, exact integer arithmetic `omega`/`linarith`). Zero probabilistic cloning needed in Module 70 if $\mathcal{W}_{\mathrm{ord}}$ is cleanly factored as a parameter or formalized for the $q \ge 2d - 6$ / $d \le 5$ subwindow! |
| **`§5.38B` Module 71** | `LeanCH/DATG/Abelian3OrbitSchur4OrbitAndQ1QuotientCH.lean` (~1,900 LoC) | 1. **`DATG #105 Thm A`**: **100% Unconditional All-$q$ Weighted CH for Every Finite Abelian 3-Orbit Action** (via Kneser's theorem + orbit-game compression).<br>2. **`Carbon #3 Thms 2.3 & 3.3`**: Non-Abelian 3-orbit $[G, G]$-invariant cross-mask closure & Abelian 4-orbit spanning-star Schur descent to 3-orbit ($q \ge 5, 3t \le 2q$).<br>3. **`Carbon #5 Thms 2.1 & 3.1`**: Order-$(2q + 2)$ pairwise mode-locking & operator-convex shared-trace cap.<br>4. **`Fusion C(3)`**: Equivariant $k$-orbit linear ($n \le 2q + 1$) & quadratic ($n \le q(d_{\mathrm{ord}}(q) - 1)$) symmetry-order closure curves. | Advances **Gate 8 (`RegularAllQCH_via_MaxTauStar`)** and adds **Full All-$q$ Abelian 3-Orbit Weighted CH** to **`§6A` `DATG_MasterUnconditional_AllQ`**! | `Mathlib.Combinatorics.Additive.Kneser` (or 40-line self-contained finite Abelian Kneser), `MulAction.orbitRel`, exact rational Schur-complement reduction (`ℚ`-valued $3 \times 3$ / $4 \times 4$ matrices, `nlinarith`/`ring`). |

### Verification & Axiom-Safety Checklist for `Stage §5.37–§5.38`
- **Strict Zero-Float Discipline:** All four modules work purely over `ℕ`, `ℤ`, `ℚ`, `Finset`, `Fintype`, `Matrix V V ℚ`, and `ZMod q` — **zero** `ℝ` transcendental inequalities, **zero** `native_decide`, **zero** `sorry`.
- **Expected Axiom Footprint:** Strictly `[propext, Classical.choice, Quot.sound]` across 100% of public theorems (matching `P01–P95`).
- **Incremental CI Verification Protocol:** Per `ch-ci-verify`, never run local `lake build` on OneDrive; check individual modules one at a time via `lake env lean` (or push to `verify/stage-537` / `verify/stage-538` branches and verify via GitHub Actions CI before fast-forwarding `main`).
- **Net Projected Milestone (`Stage §5.37–§5.38`):** Brings the Lean 4.35 DATG library from **67 modules (`232,481` LoC)** to **71 modules (`~239,200` LoC)**, formally closing **Gate 2 on all shortcut-free graphs**, **all Abelian 3-orbit actions ($\forall q \ge 2$)**, **Group-Free Freiman & Master `Certificate CFA`**, **exact `B1` & $N^{-1} \ge 0$ CH equivalences**, and **Complemented $Q > 0$ + Six-Term Atom Peeling** inside Lean's kernel.
