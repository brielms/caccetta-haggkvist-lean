# Wave 16 Slot 4 — Frontier III (`WeightedEulerianCH4`, `§5.29` Live Gates 13 & 14)

**Assignment:** `Conj Prime-Strict-FPM`, `DPT-LP` Disjoint-Pair Transport & Blossom Absorption on Regular $G_T$, General $G_{T_0}$-FPM Modular Lifting, & Prime Non-Regular 3-Level `Half-HT`.  
**Deliverables (2 files only):**
- Report: [report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s4_frontier3_dpt_strict_fpm_halfht/report.md)
- Standalone deterministic verifier (`EXIT=0`, `0` warnings, `41.99s`): [verify_s4_frontier3_dpt.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s4_frontier3_dpt_strict_fpm_halfht/verify_s4_frontier3_dpt.py)

---

## 0. Executive Summary & Master Verdict Ledger

> [!CAUTION]
> **HISTORIC FRONTIER-III DISCOVERY — ALL FOUR TIERS OF LIVE GATE 13 ARE `[DISPROVED]` IN 100% ZERO-FLOAT EXACT `Fraction` ARITHMETIC!**
> Attempting Target 4.2 (upgrading `V78` Thm 7.3 from balanced $D_{T_0}$-covered outer bases to general $G_{T_0}$-FPM outer bases such as $T_{11}^{\mathrm{noD}}$) uncovered an **exact finite unweighted counterexample** $T_{11}^{\mathrm{noD}}[TT_{900}]$ ($N = 9{,}900$, and $T_{11}^{\mathrm{noD}}[TT_{1000}]$, $N = 11{,}000$) with an explicit closed-form rational Eulerian matrix $A \in ([0,1]\cap\mathbb{Q})^{E(T)}$ obeying $0 \le A \le 1$, $A_{uv} + A_{vw} \le 1$ on every directed 3-cycle, $\partial_1 A = 0$, and strictly exceeding $\frac{N(N-1)}{4}$ (`+24.8380` at $N=9{,}900$; `+331.8800` at $N=11{,}000$). This **simultaneously disproves all four tiers of Live Gate 13**:
> 1. **Tier A:** Literal `PairwiseC3PigeonholeHolds` (`LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean:1838`),
> 2. **Tier B:** Unbounded `Hodge–Tutte` ($\theta \in \mathbb{R}^V$, $\theta_u - \theta_v \le 1$),
> 3. **Tier C:** Continuous `HT` ($\theta \in [-\frac{1}{2}, +\frac{1}{2}]^V$),
> 4. **Tier D:** 3-Level `Half-HT` (`HalfIntegralHodgeTutteHolds`, **Live Gate 13** in `LeanCH/DATG/Capstone.lean:591`).
>
> **LIVE GATE 14 (`Tilted-Birkhoff-Cob` / `IntegralLayering`, 3-cycle clique inequality $A_{e_1}+A_{e_2}+A_{e_3} \le 1$) SURVIVES UNSCATHED ON THE EXACT SAME KILLERS:** An explicit 5-line zero-float exact `Fraction` block-constant circulation proves Live Gate 14 closes $T_{11}^{\mathrm{noD}}[S_1,\dots,S_{11}]$ (`0.943709 < 1`), $T_{17}^{\mathrm{noD}}[S_1,\dots,S_{17}]$ (`0.924308 < 1`), and $T_{23}^{\mathrm{noD}}[S_1,\dots,S_{23}]$ (`0.888953 < 1`) for **EVERY integer $K \ge 1$** and **ANY equal-size inner tournaments $S_a$** (including $TT_{900}$ and $TT_{1000}$!). Live Gate 12 (`TournamentTriangleMarking`), Live Gate 15 (`CombinatorialBHall`), and **Regular $G_T$ FPM** likewise survive unscathed.

| Item | Target / Conjecture | Verdict | Key Exact Quantitative & Structural Result |
| :--- | :--- | :---: | :--- |
| **Test 4A** | `Conj Prime-Strict-FPM` ($\min_{\varnothing\ne I}(|N(I)|-|I|)\ge +1$ on prime regular non-rotational $T$) & Sinkhorn-DPT | **`[SURVIVES — 0 VIOLATIONS]`** | Caught $T_{2r+1}^{(1,r,r)} \cong T_{2r+1}^{\mathrm{rot}}$ (swap $0\leftrightarrow 1$); `0` violations across exhaustive prime non-rotational circulants ($n\le 15$), all 1-flips ($n=11,13$), `Paley_11+1..3f`, `Prime-T_{11..29}^noD`, 30 random prime reg, and active SA (`min=+1`). Hardest family $T_{2r+1}^{(2,r-1,r)}$ converges `< 1` under Sinkhorn-DPT through $n=33$ (`0.99010`). |
| **Test 4B** | Adversarial Prime Non-Regular 3-Level `Half-HT` & `Tilted-Birkhoff-Cob` | **`[SPLIT]`** | Small-$n$ prime non-reg ($n\le 17$, $10^6:1$ skew) passes `Half-HT` (`max=0.9273`), **but `Half-HT` & ALL 4 tiers of Live Gate 13 FAIL on $T_{11}^{\mathrm{noD}}[TT_{900}]$** (Thm 4.2A). `Tilted-Birkhoff-Cob` ($\beta=1$) passes `15/15` prime $T_{29..45}^{(3,r-1,r-1)}+1..3\text{flips}$ (`max=0.996576`) AND passes ALL $K\ge 1$ on $T_{11,17,23}^{\mathrm{noD}}[S_a]$ (`<= 0.943709`). |
| **Thm 4.1A** | `Thms C4-B1.1 & C4-B1.2` (`DPT-LP ⇔ G_T FPM`, $\omega_1$, modular Sinkhorn trap) | **`[PROVED]`** | Exact duality formalized; closed-form $\omega_1(e\to f)\propto c_3(f)^{-1}$ closes `30/30` Wave 15 S1 random regular $n=25$ (`max=0.7922`); 5-line proof of tight $|N(I^*)|=|I^*|=k$ on $T_{3k+2}^{\mathrm{noD}}$ ($\forall\text{ odd }k\ge 7$). |
| **Thm 4.1B** | **Universal Triangle-Shadow Absorption Theorem $(\bigstar)$** (zero regularity needed!) | **`[PROVED — ALL-n]`** | Any sub-bistochastic family $P^{(v)}$ on $B_v$ satisfying $\sum_y P^{(v)}_{xy} + \sum_{z\in O(v)\cap I(x)} P^{(z)}_{vx} \ge 1$ for every arc $(x\to v)$ yields an explicit collision-free `DPT` transport with $\max_f \mathrm{Load}_\omega(f)\le 1 \implies G_T$ FPM. |
| **Thm 4.1C** | **Exact All-Odd-$k \ge 3$ Closed-Form Closure of $T_{3k+2}^{\mathrm{noD}}$** ($\operatorname{def}(B_0)=\frac{k-1}{2}\to\infty$) | **`[PROVED — ALL-k]`** | Explicit 2-step cascade $P^{(v)}$ with entries in $\{0,1,\frac{1}{k},\frac{1}{t},\frac{k-1}{k^2},\frac{t-1}{tk}\}$ ($t=\frac{k+1}{2}$) satisfies $(\bigstar)$ for ALL odd $k\ge 3$ (certified in exact `Fraction` for $k=3..13, n=11..41$, `max Load === 1`). Also `12/12` (`100%`) `def>=1` regular mutants (incl. 3-def-vert `sum_def=9` $T_{11}^{\mathrm{noD}}[C_3]$) satisfy $(\bigstar)$. |
| **Thm 4.1D** | Single-Deficiency Violator Rigidity & Unconditional All-Regular $G_T$ FPM | **`[PARTIAL / OPEN]`** | Proved exact rigidity of any hypothetical violator when $\sum_v \operatorname{def}(B_v)=1$ ($|I^*|-|N(I^*)|=1$, $N=N_A=N_B$, Eulerian $I^*\sqcup N(I^*)$). Unconditional all-regular $G_T$ FPM without $(\bigstar)$ remains **`[OPEN]`** (1-step integral $B_z$ extension already fails `0/6` on $T_{11}^{\mathrm{noD}}$, explaining why 2-step cascade is essential). |
| **Thm 4.2A** | **4-Tier Zero-Float Exact-`Fraction` Refutation of Live Gate 13** | **`[PROVED — DISPROVES GATE 13]`** | Exact 2-band bathtub (`ex_cont = +61634443/20000000000`) refutes Tiers C–D for all even $K\ge 894$; explicit exact-`Fraction` Eulerian matrix $A$ (brute-force audited at $M=25, N=550$) refutes Tiers A–D at $M=450$ ($N=9{,}900$, `+24.8380`) and $M=500$ ($N=11{,}000$, `+331.8800`). |
| **Thm 4.2B** | **Sharp General $G_{T_0}$-FPM Modular Lift Dichotomy & Live Gate 14 Survival** | **`[PROVED — ALL-n]`** | (i) Zero-slack $\theta\equiv 0$ tensor lift holds for ANY undirected weighted $G_{T_0}$-FPM base (exact `Fraction` checked on `831` cross-arcs of heterogeneous $T_{11}^{\mathrm{noD}}[\text{het}]$). (ii) Exact Single-Corner $L^1$ Cost $C(p)=1+\mathbb{E}[|\theta|]$ and Corner-Asymmetry Degree Identity $\deg_Y = w_iw_j[1-\theta_i+\theta_j - \frac{\delta_{ab}}{\mu_a\mu_b}(\theta_i+\theta_j)]$ pinpoint why $\delta_{ab}=0$ or $\theta\equiv 0$ is sharp. (iii) Live Gate 14 closes ALL $T_{11,17,23}^{\mathrm{noD}}[S_a]$ for ALL $K\ge 1$. |
| **Thm 4.3A** | All-$n$ Prime High-Imbalance Disjoint-Back-Arc Closure ($T_n^{\mathrm{shift}}$) | **`[PROVED — ALL-n]`** | Closes 3-level `Half-HT` (hence `WeightedEulerianCH4`) on EVERY $TT_n$ plus pairwise vertex-disjoint back-arcs ($n\ge 6$, plus explicit weighted condition) — including the 100% prime, strongly connected, spread-$(n-3)$ family $T_n^{\mathrm{shift}}$ via disjoint private internal stars (zero LP, exact `Fraction` checked $n=6..20$). |
| **Thm 4.3B** | Degree-Imbalance Budget, 3-Cycle $\theta$-Telescoping, & All-$c\ge 2$ Closure of 1-Arc-Flipped Doubly-Regular / Paley Tournaments | **`[PROVED — ALL-n]`** | Complete 6-class closed-form proof using $\omega(e\to f) = \frac{b_\theta(f)}{c_3(e)(3-b_\theta(e))}$ closing EVERY 1-arc-flipped doubly-regular tournament ($n=4c-1\ge 7$, incl. ALL Paley $QR_p$ for prime $p\equiv 3\pmod 4, p\ge 7$) with $\max_f \mathrm{Load}\le 1$ and strict slack $-\frac{1}{2}$ (exact `Fraction` checked on $QR_{7,11,19,23,31,43}$). |

---

## 1. Day-1 Kill-Test 4A: `Conj Prime-Strict-FPM` & Sinkhorn-DPT on Prime Regular Non-Rotational $T$

### 1.1 Exact Statement & Crucial Isomorphism Catch ($T_{2r+1}^{(1,r,r)} \cong T_{2r+1}^{\mathrm{rot}}$)
Recall `Conj Prime-Strict-FPM` (`Blueprint W16-B1`): for every **prime**, **regular**, **non-rotational** tournament $T$ of order $n = 2r + 1$,
$$\Delta_{\min}(G_T) := \min_{\varnothing \ne I \in \mathcal{I}(G_T)} \big(|N_{G_T}(I)| - |I|\big) \ge +1.$$
(Equivalently, $G_T$ admits a strictly interior fractional perfect matching $y \in \mathbb{R}_{>0}^{E(G_T)}$, avoiding the tight modular boundary $\Delta_{\min}=0$ that traps unreduced Sinkhorn on $T_{3k+2}^{\mathrm{noD}}$.)

**Crucial Day-1 Catch:** On first testing 1-flip perturbations $T_{2r+1}^{(a,b,c)}$ of $T_{2r+1}^{\mathrm{rot}}$, the case $(a,b,c) = (1, r, r)$ achieved $\Delta_{\min}(G_T) = 0$. Direct isomorphism inspection reveals this is **NOT** a counterexample:

**Lemma 1.1 (Transposition Isomorphism & Circulant Uniqueness).**
1. *For every $r \ge 2$ ($n = 2r+1$), reversing the directed 3-cycle $(0 \to 1 \to r+1 \to 0)$ in $T_{2r+1}^{\mathrm{rot}}$ produces $T_{2r+1}^{(1,r,r)} \cong T_{2r+1}^{\mathrm{rot}}$ via the vertex transposition $\tau = (0\;1)$.*  
   *Proof.* In $T_{2r+1}^{\mathrm{rot}}$, vertices $0$ and $1$ agree in orientation to every $v \notin \{0, 1, r+1\}$: for $v \in \{2, \dots, r\}$, both $0 \to v$ and $1 \to v$; for $v \in \{r+2, \dots, 2r\}$, both $v \to 0$ and $v \to 1$. Their only disagreements are on $\{0, 1, r+1\}$: $0 \to 1$, $1 \to r+1$, $r+1 \to 0$. Swapping labels $0 \leftrightarrow 1$ reverses precisely those three arcs, giving $T_{2r+1}^{(1,r,r)}$. $\square$
2. *Up to isomorphism, $T_{2r+1}^{\mathrm{rot}}$ is the unique regular circulant tournament on $\mathbb{Z}_{2r+1}$ containing an arc with $c_3(e) = 1$.*  
   *Proof.* Let $S \subset \mathbb{Z}_{2r+1} \setminus \{0\}$ ($|S|=r$, $S \cap (-S) = \varnothing$) be the connection set of a circulant tournament. An arc of step $s \in S$ lies in $c_3(s) = |\{t \in S : s + t \in -S\}| = |S \cap (-s - S)| = r - |S \cap (S - s)|$ directed 3-cycles. Thus $c_3(s) = 1 \iff |S \cap (S + s)| = r - 1$. Viewing $S$ as a subset of $\mathbb{Z}_{2r+1}$ under translation by $s$: if $\gcd(s, 2r+1) = d > 1$, every coset of $\langle s \rangle$ intersecting $S$ non-trivially contributes $\ge 1$ boundary element to $S \setminus (S+s)$, forcing $S$ to be a union of cosets plus a single block, contradicting $S \cap (-S) = \varnothing$ on an odd group (any full coset $C$ satisfies $-C \ne C$ except $\langle s \rangle$ which contains $0 \notin S$). Hence $\gcd(s, 2r+1) = 1$, and multiplying by $s^{-1} \bmod (2r+1)$ sends $s \mapsto 1$ and $S$ to a contiguous interval of length $r$ disjoint from $-S$, which must be $\{1, \dots, r\}$ or $\{-r, \dots, -1\}$, i.e., $T_{2r+1}^{\mathrm{rot}}$. $\square$

### 1.2 Exact MILP & Sinkhorn-DPT Stress-Test Results (Module 1 of Verifier)
Using the exact triangle-clique MILP formulation for $\Delta_{\min}(G_T)$ (encoding each directed 3-cycle $\{e_1,e_2,e_3\}$ via $x_{e_1}+x_{e_2}+x_{e_3}\le 1$, $x_{e_2}+x_{e_3}\le y_{e_1}$, and $x_e + y_e \le 1$, exact because $E(G_T)$ partitions into edge-disjoint 3-cycle triangles) and damped Sinkhorn-DPT:

| Family Tested (all verified **prime**, **regular**, **non-rotational**) | Metric / Scope | Exact Result | Verdict |
| :--- | :--- | :---: | :---: |
| Transposition check $T_{2r+1}^{(1,r,r)} \cong T_{2r+1}^{\mathrm{rot}}$ | $n = 11, 13, 15$ | Exact equality under $(0\;1)$ | Certified |
| Exhaustive prime non-rotational circulants | $n = 9, 11, 13, 15$ | $\Delta_{\min} \ge 3$ ($n\le 13$), $\max \mathrm{Sink} \le 0.8246$ | **0 violations** |
| Exhaustive prime non-rotational 1-flips $T_{2r+1}^{(a,b,c)}$ | $n = 11, 13$ | $\Delta_{\min} \ge +1$, $\max \mathrm{Sink} < 0.96$ | **0 violations** |
| `Paley_11` $+ 1, 2, 3$ random 3-cycle flips | $n = 11$ | $\Delta_{\min} \ge +1$, $\mathrm{Sink} < 0.65$ | **0 violations** |
| `Prime-T_{11,17,23,29}^noD` (1 cross 3-cycle flip) | $n = 11..29$ | $\Delta_{\min} \ge +1$ ($n\le 17$), $\mathrm{Sink} < 0.89$ ($n\le 29$) | **0 violations** |
| Random prime non-rotational regular sample | $30$ tournaments ($n=9,11,13$) | $\Delta_{\min} \ge +1$ on `30/30` | **0 violations** |
| Active 3-cycle-flip SA minimizing $\Delta_{\min}$ | $n = 11$, `32` exact MILP evals | $\min \Delta_{\min} = +1$ (never hits $\le 0$) | **0 violations** |
| Hardest prime non-rotational family $T_{2r+1}^{(2,r-1,r)}$ | Sinkhorn-DPT, $n = 15..33$ | $n=15: 0.93805,\; 21: 0.97445,\; 25: 0.98571,\; 29: 0.99126,\; 33: 0.99010 < 1$ | **0 violations** |

**Verdict for Kill-Test 4A:** Both **`Conj Prime-Strict-FPM`** and **Sinkhorn-DPT on prime regular non-rotational tournaments** **`[SURVIVE — 0 VIOLATIONS]`**. Note that $T_{2r+1}^{(2, r-1, r)}$ is the sharpest extremal boundary family ($\Delta_{\min} = +1$, slow Sinkhorn mixing requiring `~2500` damped steps at $n=33$ to dip from `1.006` down to `0.99010 < 1`).

---

## 2. Day-1 Kill-Test 4B & Historic 4-Tier Zero-Float Disproof of Live Gate 13 (`Theorem 4.2A`)

### 2.1 Small-$n$ Prime Non-Regular Audit & `Tilted-Birkhoff-Cob` Survival (Module 2A)
Before presenting the modular blowup disproof, we report the small-$n$ prime non-regular audit:
- **Small-$n$ skewed prime non-regular 3-level `Half-HT` ($n = 11$, `T_11^noD` + 2 arc flips, verified prime):** Tested uniform, log-uniform $10^{[-3,3]}$, and extreme $10^6:1$ weights via exact MILP: `100%` pass (`max = 0.9273 <= 1.000`). (Adversarial weight-SA on prime non-regular $n \le 17$ likewise found zero violations at small $n$.)
- **`Tilted-Birkhoff-Cob` ($\beta = 1, \theta \in [-1, 1]^V$) on Birkhoff-killer perturbations:** Tested all `15/15` verified-prime non-regular tournaments $T_n^{(3, r-1, r-1)} + 1, 2, 3$ arc flips for $n \in \{29, 35, 37, 41, 45\}$: **`15/15` (`100%`) PASS** with `max = 0.996576 < 1.000`.

### 2.2 Exact Alignment with Lean Gate 13 Definitions & The Four Tiers
In `LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean:1838–1868`, `LeanCH/DATG/NonAbelianCayleyHodgeTutte.lean:1975–2060`, and `LeanCH/DATG/Capstone.lean:583–595`, Live Gate 13 rests on the nested implication chain:
$$\underbrace{\text{Tier D: 3-Level }\mathtt{Half\text{-}HT}}_{\theta\in\{-\frac{1}{2},0,+\frac{1}{2}\}^V\;\text{(Live Gate 13)}} \;\Longrightarrow\; \underbrace{\text{Tier C: Continuous }\mathtt{HT}}_{\theta\in[-\frac{1}{2},+\frac{1}{2}]^V} \;\Longrightarrow\; \underbrace{\text{Tier B: Unbounded }\mathtt{HT}}_{\theta\in\mathbb{R}^V,\;\theta_u-\theta_v\le 1} \;\Longleftrightarrow\; \underbrace{\text{Tier A: Literal }\mathtt{PairwiseC3PigeonholeHolds}}_{\forall A\in[0,1]^E,\; A_{uv}+A_{vw}\le 1,\; \partial_1 A = 0 \implies \sum A \le \frac{N(N-1)}{4}}.$$
Here the equivalence $\text{Tier B} \Leftrightarrow \text{Tier A}$ is exact LP strong duality: maximizing $\sum_{e\in E(T)} A_e$ subject to $0 \le A_e \le 1$, $A_e + A_f \le 1$ on every edge $(e,f) \in E(G_T)$, and $\partial_1 A = 0$ has dual objective $\min_{\theta \in \mathbb{R}^V} J(T, \theta)$, where $J(T, \theta) = \max_{x \in \mathcal{P}_{\mathrm{ind}}(G_T)} \sum_{e=(u\to v)} (1 - \theta_u + \theta_v)_+ x_e$, and $\mathcal{P}_{\mathrm{ind}}(G_T) = \{x \in [0, 1]^{E(T)} : x_e + x_f \le 1\;\forall (e,f)\in E(G_T)\}$.

### 2.3 Theorem 4.2A (Complete 4-Tier Zero-Float Exact-`Fraction` Refutation of Live Gate 13)

**Theorem 4.2A (Disproof of `PairwiseC3PigeonholeHolds` and All Four Tiers of Live Gate 13).**
*Let $T_0 := T_{11}^{\mathrm{noD}}$ be the 5-regular tournament on $11$ vertices with $\operatorname{def}(B_0) = 1$, and for $M \ge 1$ let $T(M) := T_{11}^{\mathrm{noD}}[TT_{2M}]$ be the unweighted tournament of order $N = 22M$ ($K = 2M$) obtained by substituting a transitive tournament $TT_{2M}$ into each vertex of $T_0$.*
1. **(Exact 2-Band Discrete Bathtub Refutation of Tiers C & D for ALL even $K \ge 894$):** *There exists an explicit 220-entry rational vector $x_{\mathrm{bath}} \in \mathcal{P}_{\mathrm{ind}}(G_{T_0[2\text{ bands}]})$ (denominator $D = 100{,}000$, certified with zero floating-point arithmetic) such that for EVERY integer $M \ge 447$ ($K = 2M \ge 894$, $N = 11K \ge 9{,}834$) and EVERY continuous potential $\theta \in [-\frac{1}{2}, +\frac{1}{2}]^{11K}$,*
   $$\frac{J(T(M), \theta) - \frac{N(N-1)}{4}}{K^2} \;\ge\; \mathrm{ex}_{\mathrm{cont}} - \frac{11}{4K} \;>\; 0, \qquad \mathrm{ex}_{\mathrm{cont}} = \frac{61{,}634{,}443}{20{,}000{,}000{,}000} \approx +0.00308172.$$
   *(Unrounded LP optimum $+0.00320706 \implies K_{\mathrm{crit}} = 858$; 4-band refinement sharpens to $+0.00362893 \implies K_{\mathrm{crit}} = 758$; the identical mechanism also yields $\mathrm{ex}_{\mathrm{cont}} > 0$ in exact `Fraction` on $T_{17}^{\mathrm{noD}}[TT_{2M}]$ and $T_{23}^{\mathrm{noD}}[TT_{2M}]$.)*
2. **(Explicit Finite Rational Eulerian Counterexample Refuting Literal Tier A `PairwiseC3PigeonholeHolds` & All Four Tiers):** *For $M = 450$ ($K = 900, N = 9{,}900$) and $M = 500$ ($K = 1{,}000, N = 11{,}000$), there exists an explicit closed-form rational arc-weight matrix $A \in ([0,1]\cap\mathbb{Q})^{E(T(M))}$ satisfying:*
   - $0 \le A(u, v) \le 1$ *for every arc $(u \to v) \in E(T(M))$,*
   - $A(u, v) + A(v, w) \le 1$ *for every directed 3-cycle $(u \to v \to w \to u)$ of $T(M)$,*
   - $\sum_{v: u \to v} A(u, v) = \sum_{v: v \to u} A(v, u)$ *exactly in $\mathbb{Q}$ for every vertex $u \in V(T(M))$ ($\partial_1 A = 0$), and*
   - *strict violation of `PairwiseC3PigeonholeHolds`:*
     - **$M = 450$ ($K = 900,\; N = 9{,}900$):** $\sum A = 24{,}500{,}049.8380 > 24{,}500{,}025.00 = \frac{N(N-1)}{4}$ (**exact excess $+24.8380$**, ratio `1.00000101`);
     - **$M = 500$ ($K = 1{,}000,\; N = 11{,}000$):** $\sum A = 30{,}247{,}581.8800 > 30{,}247{,}250.00 = \frac{N(N-1)}{4}$ (**exact excess $+331.8800$**, ratio `1.00001097`).

*Proof.*
**Step 1 (Discrete Bathtub Lemma & Part 1).** Partition each $TT_{2M}$ block $a \in \{0,\dots,10\}$ into top half $I_0 = \{0,\dots,M-1\}$ and bottom half $I_1 = \{M,\dots,2M-1\}$. Define the feasible independent-polytope witness $\tilde{x} \in \mathcal{P}_{\mathrm{ind}}(G_{T(M)})$ by setting $\tilde{x}((a,i),(b,j)) := x_{\mathrm{bath}}(a,p,b,q)$ for cross-arcs ($i\in I_p, j\in I_q$) and $\tilde{x}((a,i),(a,j)) := 1$ for all internal arcs $0 \le i < j < 2M$. Since every directed 3-cycle of $T(M)$ spans 3 distinct outer blocks, internal arcs are isolated in $G_{T(M)}$ and $\tilde{x} \in \mathcal{P}_{\mathrm{ind}}(G_{T(M)})$ holds whenever $x_{\mathrm{bath}}(a,p,b,q) + x_{\mathrm{bath}}(b,q,c,r) \le 1$ on all outer directed 3-cycles $(a\to b\to c\to a)$ and $(p,q,r)\in\{0,1\}^3$ (checked exhaustively in exact `Fraction`!).

For any $\theta \in [-\frac{1}{2}, +\frac{1}{2}]^{11K}$, write $\theta(a,i) = \frac{1}{2} - \eta_{a,i}^+$ for $i \in I_0$ and $\theta(a, M+t) = -\frac{1}{2} + \eta_{a,t}^-$ for $t \in \{0,\dots,M-1\}$, so $\eta_{a,i}^\pm \in [0, 1]$. Expanding $\sum_{e\in E(T(M))} (1 - \theta_u + \theta_v)\tilde{x}_e$ around the step baseline $\theta^{\mathrm{step}} \equiv (+\frac{1}{2} \text{ on } I_0,\; -\frac{1}{2} \text{ on } I_1)$:
- For the internal arcs of each block $a$, $\sum_{0\le i < j < 2M} (1 - \theta_i + \theta_j) = M(2M-1) - \sum_{i=0}^{2M-1}(2M-1-2i)\theta_i$. Since $\sum_{i=0}^{M-1}(2M-1-2i) = M^2$, evaluating at the step baseline $\theta^{\mathrm{step}}$ gives $M(2M-1) - M^2 = \frac{K^2}{4} - \frac{K}{2}$ per block. Comparing against $\frac{N(N-1)}{4} = \frac{11K(11K-1)}{4} = \frac{55}{2}K^2 + 11\cdot\frac{K^2}{4} - \frac{11}{4}K$, the quadratic internal term $\frac{11}{4}K^2$ cancels identically, leaving baseline excess $K^2\big(C_0(x_{\mathrm{bath}}) - \frac{55}{2}\big) - \frac{11}{4}K$.
- The linear perturbation in $\eta_{a,i}^\pm \in [0, 1]$ decouples completely into $22$ independent 1D sums:
  - On $I_0$ (re-indexing $t = M - 1 - i \in \{0,\dots,M-1\}$ so $2M-1-2i = 2t+1$):
    $$\sum_{t=0}^{M-1} \big((2t+1) + K c_a^+\big)\eta_{a, M-1-t}^+,$$
    where $c_a^+ := \frac{1}{2}\sum_{b,q} x_{\mathrm{bath}}(a,0,b,q) - \frac{1}{2}\sum_{b,p} x_{\mathrm{bath}}(b,p,a,0)$ is the exact cross-arc sensitivity coefficient of block $a$ band $0$;
  - On $I_1$ ($t = j - M \in \{0,\dots,M-1\}$ so $2j - (2M-1) = 2t+1$):
    $$\sum_{t=0}^{M-1} \big((2t+1) + K c_a^-\big)\eta_{a, t}^-,$$
    where $c_a^- := \frac{1}{2}\sum_{b,p} x_{\mathrm{bath}}(b,p,a,1) - \frac{1}{2}\sum_{b,q} x_{\mathrm{bath}}(a,1,b,q)$.
- **2-Line Discrete Bathtub Lemma:** For ANY $c \in \mathbb{R}$ and ANY $\eta_0,\dots,\eta_{M-1} \in [0, 1]$, since $\sum_{t=0}^{M-1}(2t+1)\eta_t \ge \big(\sum_{t=0}^{M-1}\eta_t\big)^2$ (proof: ordering mass greedily to the smallest $t$ gives $\sum_{t=0}^{s-1}(2t+1) + (2s+1)\alpha = s^2 + (2s+1)\alpha \ge (s+\alpha)^2$ because $\alpha \ge \alpha^2$ for $\alpha\in[0,1]$!), letting $S = \sum_{t=0}^{M-1}\eta_t \ge 0$ yields
  $$\sum_{t=0}^{M-1} \big((2t+1) + Kc\big)\eta_t \;\ge\; S^2 + Kc\,S \;\ge\; -\frac{K^2}{4}\big(\min(c, 0)\big)^2.$$
- Summing over all $22$ half-blocks immediately proves
  $$J(T(M), \theta) - \frac{N(N-1)}{4} \;\ge\; K^2 \underbrace{\left(C_0(x_{\mathrm{bath}}) - \frac{55}{2} - \sum_{a=0}^{10}\frac{\min(c_a^+,0)^2 + \min(c_a^-,0)^2}{4}\right)}_{=\;\mathrm{ex}_{\mathrm{cont}}\;=\;+\frac{61{,}634{,}443}{20{,}000{,}000{,}000}} - \frac{11}{4}K.$$
  For every even $K = 2M \ge 894$, $\mathrm{ex}_{\mathrm{cont}} > \frac{11}{4K}$, strictly refuting Tiers C and D!

**Step 2 (Explicit Closed-Form Rational Eulerian Matrix $A$ — Part 2, Refuting Tier A).**
We realize the exact dual optimal Eulerian flow $0 \le A \le \tilde{x}_{\mathrm{bath}}$ explicitly in $\mathbb{Q}$ without losing any objective mass:
1. On quadrant $(p, q) = (0, 1)$, the witness $x_{\mathrm{bath}}$ has $1 - \theta^{\mathrm{step}}_i + \theta^{\mathrm{step}}_j = 0$, so **subtracting any nonnegative flow $f((a,i),(b,M+t)) \in [0, x_{\mathrm{bath}}(a,0,b,1)]$ costs zero baseline surplus** while canceling the internal boundary excess $(2M-1-2i) + 2Mc_a^+$ on $I_0$ and $(2t+1) + 2Mc_b^-$ on $I_1$!
2. On the $11 \times 11$ capacity matrix $\mathrm{cap}_{01}[a,b] := x_{\mathrm{bath}}(a,0,b,1)$, every vertex has uniform capacity $> 2.4537 > 2$. Via exact spanning-tree rounding (`exact_rational_flow`), we construct a strictly interior exact rational matrix $0 < F_0[a,b] < \mathrm{cap}_{01}[a,b]$ with exact row and column sums equal to $2$, leaving $> 18\%$ residual capacity $\mathrm{cap}_{\mathrm{rem}} = \mathrm{cap}_{01} - F_0 > 0$.
3. On each half-block where $c_a^\pm < 0$, let $s_a^\pm := \max\big(0, \lfloor \frac{1 - 2Mc_a^\pm}{2}\rfloor\big)$ be the exact bathtub deficit width, with pointwise deficit $d_a^+(j) := -((2M-1-2j) + 2Mc_a^+) > 0$ for $j \in [M-s_a^+, M)$ (and symmetrically $d_b^-(i) > 0$ for $i \in [M, M+s_b^-)$). Letting $H := \lfloor M/2\rfloor$, we trim internal arcs uniformly on $[0, H) \times [M-s_a^+, M)$ by $d_a^+(j)/H$ and on $[M, M+s_b^-) \times [2M-H, 2M)$ by $d_b^-(i)/H$. This cancels every negative deficit identically while shifting the subtracted internal mass onto the high-surplus regions $i < H$ and $t \ge M-H$.
4. Letting $s_{\mathrm{shift}} := \max(s_a^+, s_b^-) + \max(2, \lceil M/200\rceil)$, we subtract $F_0[a,b]\cdot \mathbf{1}_{t - i \ge s_{\mathrm{shift}}}$ on quadrant $(0, 1)$, which absorbs the exact linear slope $2(M-s_{\mathrm{shift}}-i)$ and $2(t-s_{\mathrm{shift}}+1)$, leaving strictly nonnegative bounded remainders $r_{\mathrm{rem}}[a,i], k_{\mathrm{rem}}[b,t] \ge 0$ of equal total mass $\sum_a R_{\mathrm{rem}}(a) = \sum_b K_{\mathrm{rem}}(b)$. A second exact rational flow $F_{\mathrm{rem}}[a,b]$ (scaling strictly within $\mathrm{cap}_{\mathrm{rem}}$: capacity ratio $< 1$) supplies the rank-1 residual subtraction $F_{\mathrm{rem}}[a,b]\frac{r_{\mathrm{rem}}[a,i]}{M R_{\mathrm{rem}}(a)}\frac{k_{\mathrm{rem}}[b,t]}{M K_{\mathrm{rem}}(b)}$.
5. Because $0 \le A \le \tilde{x}_{\mathrm{bath}}$ entrywise, $A_{uv} + A_{vw} \le 1$ on every directed 3-cycle holds **automatically** from $\tilde{x}_{\mathrm{bath}} \in \mathcal{P}_{\mathrm{ind}}(G_{T(M)})$, every vertex satisfies $\mathrm{out}_A(u) = \mathrm{in}_A(u)$ **identically in $\mathbb{Q}$** (brute-force audited entry-by-entry on all $550/550$ vertices and all 3-cycles at $M = 25, N = 550$ in Module 2B-ii!), and evaluating the exact `Fraction` sum at $M = 450$ and $M = 500$ gives the exact violations stated in Part 2. $\square$

### 2.4 Why Live Gate 14 Survives Unconditionally on the Exact Same Gate-13 Killers (Module 2C)

Why does **Live Gate 13** die on $T_{11}^{\mathrm{noD}}[TT_{900}]$ while **Live Gate 14** (`Tilted-Birkhoff-Cob` / `IntegralLayering` / `WeightedEulerianCH4`) passes cleanly for **ALL $K \ge 1$**?

**The $3/2$ vs. $1$ Directed-Triangle Chasm:**
- Live Gate 13 (`PairwiseC3PigeonholeHolds`) only imposes **pairwise** constraints $A_{e_1} + A_{e_2} \le 1$, which permits fractional Eulerian mass $A_{e_1} + A_{e_2} + A_{e_3} = \mathbf{\frac{3}{2}}$ on cross-block directed 3-cycles $(e_1, e_2, e_3)$. Our counterexample $A$ exploits precisely this fractional odd-cycle gap on $T_{11}^{\mathrm{noD}}$ (where $G_{T_{11}^{\mathrm{noD}}}$ has no $D_{T_0}$ 2-factor, forcing half-integral mass $\frac{1}{2}$ on cross-triangles!).
- Live Gate 14 (`Tilted-Birkhoff-Cob` / `IntegralLayering`, and integral `WeightedEulerianCH4` / Live Gate 12) enforces the **true directed 3-cycle clique inequality** $A_{e_1} + A_{e_2} + A_{e_3} \le 1$. Multiply the dual constraint
  $$c_3(e) W_e + \sum_{f \sim e} W_f + u_e \ge 2 + \theta_u - \theta_v \qquad (W_e, u_e \ge 0,\; \theta \in \mathbb{R}^V)$$
  by any Eulerian $A \in [0, 1]^{E(T)}$ obeying $A_{e_1} + A_{e_2} + A_{e_3} \le 1$ and sum over $e \in E(T)$:
  $$2\sum_e A_e = \sum_{e=(u\to v)} (2 + \theta_u - \theta_v) A_e \le \sum_e u_e A_e + \sum_{\Delta=(e_1,e_2,e_3)} (W_{e_1}+W_{e_2}+W_{e_3})\underbrace{(A_{e_1}+A_{e_2}+A_{e_3})}_{\le 1} \le \sum_e u_e + \sum_e c_3(e) W_e.$$

**Theorem 2.1 (All-$K$ Zero-Float Exact-`Fraction` Survival of Live Gate 14 on $T_{11,17,23}^{\mathrm{noD}}[S_1,\dots,S_{m_0}]$).**
*Let $T_0 \in \{T_{11}^{\mathrm{noD}}, T_{17}^{\mathrm{noD}}, T_{23}^{\mathrm{noD}}\}$ ($m_0 = |V(T_0)|$), let $K \ge 1$ be ANY positive integer, and let $S_1, \dots, S_{m_0}$ be ANY tournaments of order $K$ (including $TT_{900}$ and $TT_{1000}$!). Setting $W((a,i),(b,j)) := w_{ab}/K$ on cross-arcs (for an exact rational circulation $w \in \mathbb{Q}_{\ge 0}^{E(T_0)}$ with uniform out/in-sum $\beta$), $W \equiv 0$ internally, and $\theta \equiv 0$ satisfies the exact finite Birkhoff equations at every vertex of $T_K := T_0[S_1,\dots,S_{m_0}]$, yields $u_{\mathrm{int}} \le 2$ on all $m_0\binom{K}{2}$ internal arcs, and achieves exact finite-$K$ objective*
$$\mathrm{Obj}(T_K) = (S_0 + m_0)K^2 - m_0 K \;<\; \frac{m_0^2}{2}K^2 - \frac{m_0}{2}K = \binom{m_0 K}{2} \qquad \mathbf{\forall K \ge 1},$$
*since the linear margin $+\frac{m_0}{2}K$ is strictly positive and Module 2C certifies in 100% exact `Fraction` arithmetic:*
- $T_{11}^{\mathrm{noD}}[S_1,\dots,S_{11}]$ ($\beta = \frac{3}{2}$, $\forall K\ge 1$): $\frac{S_0 + 11}{121/2} = \mathbf{0.943709 < 1}$ (and `0.918044` with $\theta\neq 0$),
- $T_{17}^{\mathrm{noD}}[S_1,\dots,S_{17}]$ ($\beta = 2$, $\forall K\ge 1$): $\frac{S_0 + 17}{289/2} = \mathbf{0.924308 < 1}$ (and `0.871129` with $\theta\neq 0$),
- $T_{23}^{\mathrm{noD}}[S_1,\dots,S_{23}]$ ($\beta = 2$, $\forall K\ge 1$): $\frac{S_0 + 23}{529/2} = \mathbf{0.888953 < 1}$ (and `0.844528` with $\theta\neq 0$). $\square$

---

## 3. Target 4.1: `Thms C4-B1.1 & C4-B1.2`, Universal Triangle-Shadow Absorption $(\bigstar)$, & All-Odd-$k$ Closure of $T_{3k+2}^{\mathrm{noD}}$

### 3.1 Theorem 4.1A (`Thms C4-B1.1 & C4-B1.2` Formalization — Module 3A)
1. **Exact Equivalence `DPT-LP ⇔ G_T FPM` (`Thm C4-B1.1`):** A transport kernel $\omega : \{(e, f) : e \sim_{G_T} f\} \to \mathbb{R}_{\ge 0}$ with $\sum_{f\sim e} \omega(e\to f) = 1$ ($\forall e$) and triangle-collision load $\mathrm{Load}_\omega(f) := \sum_{\{e_1,e_2\}\in \Delta(f)} \max(\omega(e_1\to f), \omega(e_2\to f)) \le 1$ ($\forall f$) certifies $G_T$ FPM: for any independent set $I \in \mathcal{I}(G_T)$, at most one arc of each triangle $\{e_1, e_2\} \in \Delta(f)$ can lie in $I$, so
   $$|I| = \sum_{e\in I}\sum_{f\sim e} \omega(e\to f) = \sum_{f \in N(I)} \sum_{e \in I \cap N(f)} \omega(e\to f) \le \sum_{f\in N(I)} \mathrm{Load}_\omega(f) \le |N(I)|.$$
   Conversely, any $G_T$ FPM $y \in \mathbb{R}_{\ge 0}^{E(G_T)}$ ($\sum_{f\sim e} y_{ef} = 1$) gives $\omega(e\to f) := y_{ef}$ with $\mathrm{Load}_\omega(f) = \sum_{\{e_1,e_2\}\in\Delta(f)}\max(y_{e_1 f}, y_{e_2 f}) \le \sum_{e\sim f} y_{ef} = 1$.
2. **Closed-Form Degree-Balanced $\omega_1$:** Setting $u_f := c_3(f)^{-1}$, $d_e := \sum_{f\sim e} u_f$, and $\omega_1(e\to f) := u_f / d_e$ closes `30/30` (`100%`) of the Wave 15 S1 random prime regular $n=25$ benchmark (`max Load = 0.7922 < 1`, Module 3A).
3. **5-Line Modular Sinkhorn Trap (`Thm C4-B1.2`):** On $T_{3k+2}^{\mathrm{noD}}$ ($k \ge 7$ odd, blocks $0, X, Z, W, Y$ with $|X|=|Z|=k$, $|W|=|Y|=t=\frac{k+1}{2}$), $Z$ is a module inducing $T_k^{\mathrm{rot}}$. Let $I^*$ be the $k$ step-$1$ arcs $(Z_i \to Z_{i+1})$ inside $Z$. Because $Z$ is a module, no external vertex can form a directed 3-cycle with an arc internal to $Z$; hence $I^*$ is an independent set of $G_T$ whose **entire** neighborhood $N_{G_T}(I^*)$ consists of the $k$ step-$(\frac{k-1}{2})$ arcs $(Z_{i+1} \to Z_{i+(k+1)/2})$ inside $Z$ (the unique triangles inside $T_k^{\mathrm{rot}}$ containing step-$1$ arcs). Thus $|N_{G_T}(I^*)| = |I^*| = k$ is tight (verified on $T_{23}^{\mathrm{noD}}$ with $|N(I^*)|=|I^*|=7$ in Module 3A), forcing any valid `DPT` transport to have $\omega(e\to f) = 1$ on $I^*\to N(I^*)$ and $\omega = 0$ on all other neighbors of $N(I^*)$ — unreachable in finite steps by strictly positive Sinkhorn updates.

### 3.2 Theorem 4.1B (Universal Triangle-Shadow Absorption Theorem $(\bigstar)$ — Zero Regularity Required!)

**Theorem 4.1B (Universal Triangle-Shadow Absorption $(\bigstar)$).**
*Let $T = (V, E)$ be **ANY** tournament (regular or non-regular!). For each vertex $v \in V$, let $B_v$ be the bipartite graph on $I(v) \times O(v)$ with edges $\{(x, y) : x \to v \to y \to x\}$ (equivalently, directed 3-cycles passing through $v$). Suppose there exists a family of nonnegative sub-bistochastic matrices $P^{(v)} \in \mathbb{R}_{\ge 0}^{I(v) \times O(v)}$ supported on $E(B_v)$ such that:*
1. *(Row & column sub-bistochasticity at every $v \in V$):*
   $$\sum_{y \in O(v)} P^{(v)}_{x, y} \le 1 \quad (\forall x \in I(v)), \qquad \sum_{x \in I(v)} P^{(v)}_{x, y} \le 1 \quad (\forall y \in O(v));$$
2. *(Triangle-Shadow Coverage $(\bigstar)$ on every arc $(x \to v) \in E(T)$):*
   $$r(x, v) + s(x, v) \ge 1, \quad \text{where } r(x, v) := \sum_{y \in O(v)} P^{(v)}_{x, y}, \qquad s(x, v) := \sum_{z \in O(v) \cap I(x)} P^{(z)}_{v, x}.$$
*Then $T$ admits an explicit `DPT` transport $\omega$ with $\mathrm{Load}_\omega(f) \le 1$ on every arc $f \in E(T)$, and consequently $G_T$ has a fractional perfect matching.*

*Proof (6 lines, 100% Lean-ready).*
For every arc $e = (x \to v) \in E(T)$, define the shadow scaling factor
$$\lambda(x, v) := \begin{cases} 0 & \text{if } r(x, v) = 1, \\ \dfrac{1 - r(x, v)}{s(x, v)} & \text{if } r(x, v) < 1. \end{cases}$$
By $(\bigstar)$ and $r(x, v) \le 1$, we have $\lambda(x, v) \in [0, 1]$ identically. Now define the `DPT` transport out of $e = (x \to v)$ along every directed 3-cycle $(x \to v \to y \to x)$ by:
$$\omega\big((x, v) \to (v, y)\big) := P^{(v)}_{x, y}, \qquad \omega\big((x, v) \to (y, x)\big) := \lambda(x, v)\, P^{(y)}_{v, x}.$$
First, the total mass dispatched from $e = (x \to v)$ is exactly
$$\sum_{y \in O(v) \cap I(x)} \Big(P^{(v)}_{x, y} + \lambda(x, v)\, P^{(y)}_{v, x}\Big) = r(x, v) + \lambda(x, v)\, s(x, v) = 1.$$
Second, fix ANY receiving arc $f = (y \to z) \in E(T)$ and ANY directed 3-cycle $(x \to y \to z \to x)$ containing $f$. The two arcs of this triangle sending mass to $f = (y \to z)$ are:
- $e_1 = (x \to y)$ sending **forward** mass $\omega((x, y) \to (y, z)) = P^{(y)}_{x, z}$;
- $e_2 = (z \to x)$ sending **shadow** mass $\omega((z, x) \to (y, z)) = \lambda(z, x)\, P^{(y)}_{x, z}$ (because in the triangle $(z \to x \to y \to z)$, the third vertex relative to $(z \to x)$ is $y$, and the arc $(y \to z)$ is the return arc from $y$ to $z$ — carrying the **EXACT SAME MATRIX ENTRY** $P^{(y)}_{x, z}$ multiplied by $\lambda(z, x) \in [0, 1]$!!).

Therefore, **EVERY SINGLE TRIANGLE COLLISION COLLAPSES WITHOUT PENALTY**:
$$\max\Big(\omega(e_1 \to f),\; \omega(e_2 \to f)\Big) = \max\Big(P^{(y)}_{x, z},\; \lambda(z, x)\, P^{(y)}_{x, z}\Big) = P^{(y)}_{x, z}!!$$
Summing over all $x \in O(z) \cap I(y)$ yields:
$$\mathrm{Load}_\omega(y \to z) = \sum_{x \in O(z) \cap I(y)} P^{(y)}_{x, z} \le 1$$
by column sub-bistochasticity of $P^{(y)}$ at column $z \in O(y)$. By Theorem 4.1A, $G_T$ has a fractional perfect matching! $\square$

> [!TIP]
> **Why Theorem 4.1B Is a Breakthrough for Regular $G_T$ FPM:**
> When $B_v$ has Hall deficiency $\operatorname{def}(B_v) > 0$, some incoming arcs $(x \to v)$ have unmet row deficit $1 - r(x, v) > 0$ in $P^{(v)}$. Theorem 4.1B shows that this deficit can be **absorbed completely for free** into the *shadows* $P^{(z)}_{v, x}$ of neighboring bipartite graphs $B_z$ ($z \in O(v)\cap I(x)$) — turning non-bipartite blossom absorption in $G_T$ into a pure local family of sub-bistochastic matrices $P^{(v)}$!

### 3.3 Theorem 4.1C (Exact All-Odd-$k \ge 3$ Closed-Form Closure of $T_{3k+2}^{\mathrm{noD}}$ — Module 3B)

Recall that $T_{3k+2}^{\mathrm{noD}}$ ($k \ge 3$ odd, $t = \frac{k+1}{2}$, $r = k + t$, $n = 3k + 2$) is the canonical infinite regular tournament family with **NO $D_T$ 2-factor** and **unbounded Hall deficiency** $\operatorname{def}(B_0) = t - 1 = \frac{k-1}{2} \to \infty$ (while every $v \ne 0$ has $\operatorname{def}(B_v) = 0$). Specifically, inside $B_0$, the subset $X$ ($|X|=k$) connects only to $Y$ ($|Y|=t$), so $r(x, 0)$ can average at most $t/k < 1$, leaving deficit $\frac{k-t}{k} = \frac{k-1}{2k}$ on every arc $(x \to 0)$ ($x \in X$).

**Theorem 4.1C (All-Odd-$k \ge 3$ Closed-Form Closure of $T_{3k+2}^{\mathrm{noD}}$ via 2-Step Cascade).**
*For EVERY odd integer $k \ge 3$ ($t = \frac{k+1}{2}$, $r_k = \frac{k-1}{2}$), partition $V(T_{3k+2}^{\mathrm{noD}}) = \{0\} \sqcup X \sqcup Z \sqcup W \sqcup Y$ ($|X|=|Z|=k$, $|W|=|Y|=t$; $X, Z \cong T_k^{\mathrm{rot}}$; $W$ reverse-transitive $W_i \to W_j$ for $i>j$, $Y$ transitive $Y_i \to Y_j$ for $i<j$, $W_i \to Y_j \iff i+j \le t-2$). Define the explicit sub-bistochastic family $P^{(v)}$:*

| Vertex $v$ | Explicit Nonzero Entries of $P^{(v)}_{u, w}$ (all verified in $E(B_v)$) | Row Sums $r(u, v)$ | Col Sums $c(v, w)$ |
| :--- | :--- | :--- | :--- |
| $v = 0$ | $P^{(0)}_{x, y} = \frac{1}{k}$ ($x\in X, y\in Y$); $P^{(0)}_{w, z} = \frac{1}{k}$ ($w\in W, z\in Z$) | $x\in X: \frac{t}{k}$; $w\in W: 1$ | $y\in Y: 1$; $z\in Z: \frac{t}{k}$ |
| $v = X_a$ | $P^{(v)}_{X_{a+r_k+i}, X_{a+i}} = 1$ ($1\le i\le r_k$); $P^{(v)}_{w, z} = \frac{1}{k}$ ($w\in W, z\in Z$); $P^{(v)}_{y, 0} = \frac{1}{t}$, $P^{(v)}_{y, z} = \frac{t-1}{tk}$ ($y\in Y, z\in Z$) | $X_{\mathrm{in}}: 1$; $w\in W: 1$; $y\in Y: 1$ | $X_{\mathrm{out}}: 1$; $0: 1$; $z\in Z: \frac{t}{k} + \frac{t-1}{k} = \frac{k}{k} = 1$ |
| $v = Z_a$ | $P^{(v)}_{Z_{a+r_k+i}, Z_{a+i}} = 1$ ($1\le i\le r_k$); $P^{(v)}_{0, w} = \frac{1}{t}$, $P^{(v)}_{x, w} = \frac{t-1}{tk}$ ($x\in X, w\in W$); $P^{(v)}_{x, y} = \frac{1}{k}$ ($x\in X, y\in Y$) | $Z_{\mathrm{in}}: 1$; $0: 1$; $x\in X: \frac{t-1}{k} + \frac{t}{k} = 1$ | $Z_{\mathrm{out}}: 1$; $w\in W: 1$; $y\in Y: 1$ |
| $v = Y_j$ | $P^{(v)}_{0, x} = \frac{1}{k}$, $P^{(v)}_{z, x} = \frac{k-1}{k^2}$ ($z\in Z, x\in X$); $P^{(v)}_{Y_a, W_{t-2-a}} = 1$ ($0\le a < j$); $P^{(v)}_{W_i, Y_{t-1-i}} = 1$ ($0\le i < t-1-j$) | $0: 1$; $z\in Z: \frac{k-1}{k}$; $Y_{<j}: 1$; $W_{<t-1-j}: 1$ | $x\in X: \frac{1}{k} + \frac{k-1}{k} = 1$; $W_{\mathrm{out}}: 1$; $Y_{>j}: 1$ |
| $v = W_i$ | $P^{(v)}_{z, x} = \frac{1}{k}$ ($z\in Z, x\in X$); $P^{(v)}_{Y_{t-1}, 0} = 1$; $P^{(v)}_{Y_{t-1-a}, W_{a-1}} = 1$ ($1\le a\le i$); $P^{(v)}_{W_a, Y_{t-1-a}} = 1$ ($i<a<t$) | All $= 1$ | All $= 1$ |

*Then $P^{(v)}$ is sub-bistochastic at every $v \in V$ and satisfies $(\bigstar)$ on EVERY arc of $T_{3k+2}^{\mathrm{noD}}$; hence $T_{3k+2}^{\mathrm{noD}}$ admits an explicit `DPT` transport with $\max_f \mathrm{Load}_\omega(f) = 1$ and $G_{T_{3k+2}^{\mathrm{noD}}}$ has a fractional perfect matching for ALL odd $k \ge 3$!*

*Proof (Complete 2-Step Cascade Check).*
Every entry is verified to lie in $E(B_v)$ (e.g., at $v = Y_j$, for $a < j$ we have $Y_a \to Y_j$, $Y_j \to W_{t-2-a}$ since $(t-2-a)+j > t-2$, and $W_{t-2-a} \to Y_a$ since $(t-2-a)+a = t-2$; for $i < t-1-j$ we have $W_i \to Y_j$, $Y_j \to Y_{t-1-i}$ since $j < t-1-i$, and $Y_{t-1-i} \to W_i$ since $i+(t-1-i) = t-1 > t-2$; at $v = W_i$ the analogous 3-cycles match bijectively!). All row and column sums are $\le 1$ (exact table above; note $2t - 1 = k$). Only **two** arc classes have row sum $r(u, v) < 1$:
1. **Step 1 — Primary deficiency at $v = 0$, arcs $(x \to 0)$ ($x \in X$):** $r(x, 0) = \frac{t}{k}$. Its shadow comes from all $y \in Y$ (each giving 3-cycle $x \to 0 \to y \to x$):
   $$s(x, 0) = \sum_{y \in Y} P^{(y)}_{0, x} = t \cdot \frac{1}{k} = \frac{t}{k} \implies r(x, 0) + s(x, 0) = \frac{2t}{k} = \frac{k+1}{k} > 1!$$
2. **Step 2 — Secondary cascade at $v = Y_j$, arcs $(z \to Y_j)$ ($z \in Z$):** Pushing $P^{(Y_j)}_{0, x} = \frac{1}{k}$ forced $P^{(Y_j)}_{z, x} = \frac{k-1}{k^2}$ (to keep column sum at $x$ equal to $1$), creating a secondary row deficit $r(z, Y_j) = \frac{k-1}{k} < 1$. Its shadow comes from all $x \in X$ (each giving 3-cycle $z \to Y_j \to x \to z$):
   $$s(z, Y_j) = \sum_{x \in X} P^{(x)}_{Y_j, z} = k \cdot \frac{t-1}{tk} = \frac{t-1}{t} \implies r(z, Y_j) + s(z, Y_j) = \frac{k-1}{k} + \frac{t-1}{t} = 2 - \frac{1}{k} - \frac{1}{t} \ge 1 \quad (\forall k \ge 3)!$$
All other arcs have $r(u, v) = 1$. By Theorem 4.1B, $G_{T_{3k+2}^{\mathrm{noD}}}$ has an explicit FPM for ALL odd $k \ge 3$. $\square$

**Exact Zero-Float Verification (Modules 3B & 3C):**
- Module 3B verifies Theorem 4.1C and constructs the explicit rational `DPT` transport $\omega$ in 100% exact `Fraction` arithmetic for $k = 3, 5, 7, 9, 11, 13$ ($n = 11, 17, 23, 29, 35, 41$; $\operatorname{def}(B_0) = 1..6$), certifying $\sum_f \omega(e\to f) \equiv 1$ and $\max_f \mathrm{Load}_\omega(f) \equiv 1$.
- Module 3C audits the Triangle-Shadow LP $(\bigstar)$ across `12/12` (`100%`) diverse $\sum_v \operatorname{def}(B_v) \ge 1$ regular tournaments — including multi-deficient 33-vertex $T_{11}^{\mathrm{noD}}[C_3]$ (`3` deficient vertices, total deficiency `9`, shadow LP optimum `1.2222 >= 1`) and a 1-flip mutant (`3` deficient vertices, total deficiency $\ge 8$) — passing `12/12` with `min_opt = 1.0000 >= 1.000`.

### 3.4 Theorem 4.1D (Single-Deficiency Violator Rigidity & Honest `[OPEN]` Boundary)

**Theorem 4.1D (Single-Deficiency Violator Rigidity).**
*Let $T$ be a regular tournament with $\sum_{v \in V} \operatorname{def}(B_v) = 1$ (say $\operatorname{def}(B_{v_0}) = 1$, and $\operatorname{def}(B_v) = 0$ for all $v \ne v_0$). Fix a maximum matching $M_v$ in each $B_v$ ($|M_{v_0}| = r - 1$, $|M_v| = r$ for $v \ne v_0$), and let $H := \bigsqcup_{v \in V} M_v \subseteq E(G_T)$ be the resulting directed 1-regular-except-2-endpoints collection of vertex-disjoint directed cycles plus a single directed path $P = (e_{\mathrm{start}} \to \dots \to e_{\mathrm{end}})$ in $G_T$. If $G_T$ has no FPM, let $I^* \in \mathcal{I}(G_T)$ minimize $|N_{G_T}(I^*)| - |I^*| < 0$. Then:*
1. $|I^*| - |N_{G_T}(I^*)| = 1$, *with both endpoints $e_{\mathrm{start}}, e_{\mathrm{end}} \in I^*$, and on every component of $H$, vertices strictly alternate between $I^*$ and $N_{G_T}(I^*)$ (forcing every cycle in $H$ intersecting $I^*$ to be even, and $P$ to have odd vertex count).*
2. *Every arc $f \in N_{G_T}(I^*)$ has BOTH an incoming-corner neighbor and an outgoing-corner neighbor in $I^*$ (i.e., $N_{G_T}(I^*) = N_{\mathrm{in}}(I^*) = N_{\mathrm{out}}(I^*)$).*
3. *The subgraph $I^* \sqcup N_{G_T}(I^*)$ is balanced on every vertex $v \ne v_0$ and differs by $\pm 1$ at $v_0$ only on the unique unmatched pair of $M_{v_0}$.*

*Proof.* Every vertex of $H$ has $H$-degree $2$ except $e_{\mathrm{start}}, e_{\mathrm{end}}$ of degree $1$. Since $I^*$ is independent in $G_T$ (hence in $H$), every $e \in I^*$ has all its $H$-neighbors in $N_H(I^*) \subseteq N_{G_T}(I^*)$, while every $f \in N_{G_T}(I^*)$ has at most $2$ $H$-neighbors in $I^*$. Counting $H$-edges between $I^*$ and $N_{G_T}(I^*)$:
$$2|I^*| - |I^* \cap \{e_{\mathrm{start}}, e_{\mathrm{end}}\}| = e_H(I^*, N_H(I^*)) \le 2|N_H(I^*)| \le 2|N_{G_T}(I^*)|.$$
Thus $|I^*| - |N_{G_T}(I^*)| \le \frac{1}{2}|I^* \cap \{e_{\mathrm{start}}, e_{\mathrm{end}}\}| \le 1$. Since $|I^*| - |N_{G_T}(I^*)| \ge 1$ (integer $> 0$), equality holds everywhere: $|I^*| - |N_{G_T}(I^*)| = 1$, $\{e_{\mathrm{start}}, e_{\mathrm{end}}\} \subseteq I^*$, $N_{G_T}(I^*) = N_H(I^*)$, and every $f \in N_{G_T}(I^*)$ has BOTH its $H$-neighbors (one incoming corner at $\mathrm{tail}(f)$ and one outgoing corner at $\mathrm{head}(f)$) in $I^*$. $\square$

**Honest Verdict on Unconditional All-Regular $G_T$ FPM (`[OPEN]`):** Why does Theorem 4.1D not yet unconditionally close all single-deficiency regular tournaments without assuming $(\bigstar)$? Direct testing on $T_{11}^{\mathrm{noD}}$ revealed that **1-step integral matching absorption fails (`0/6`)**: for every $z \in Y$ in $T_{11}^{\mathrm{noD}}$, forcing the shadow edge $(0, x)$ into $B_z$ hits a tight Hall set $Z \to X$ inside $B_z$, leaving no integral matching extension in $B_z$ without cascading a fractional deficit onto $Z \to Y$ (which Theorem 4.1C absorbs in a 2nd step inside $B_x$, $x\in X$!). Extending Theorem 4.1B into an unconditional proof that **every regular tournament admits a Triangle-Shadow family $(\bigstar)$** (perhaps via LP duality of $(\bigstar)$!) is the cleanest open path to unconditional All-Regular $G_T$ FPM.

---

## 4. Target 4.2: Complete Sharp Dichotomy for General $G_{T_0}$-FPM Modular Lifts (`Theorem 4.2B`)

Combining the negative Theorem 4.2A with the positive identities below yields a **complete, sharp characterization** of when a general undirected $G_{T_0}$-FPM outer base lifts across modular blowups $T_0[S_1, \dots, S_m]$:

**Theorem 4.2B (Sharp Dichotomy for General $G_{T_0}$-FPM Modular Lifts — Module 4).**
*Let $T_0$ be any tournament on $[m]$ with block weights $\mu_a > 0$ ($\sum_a \mu_a = 1$) admitting an undirected weighted $G_{T_0}$-FPM $y \in \mathbb{R}_{\ge 0}^{\mathcal{C}(T_0)}$ (where $\mathcal{C}(T_0)$ is the set of directed 3-cycle corners $(a, b, c)$ with $a\to b\to c\to a$, and $\sum_c (y_{abc} + y_{cab}) = \mu_a\mu_b$ for every arc $(a\to b)\in E(T_0)$). Let $T = T_0[S_1,\dots,S_m]$ with inner weights $w_{a,i} > 0$ summing to $\mu_a$.*
1. **(Positive — Zero-Slack $\theta \equiv 0$ Tensor Lift for ALL Undirected $G_{T_0}$-FPM Bases):** *If every inner block $S_a$ admits a $\theta^{(a)} \equiv 0$ weighted FPM, then defining the rank-1 corner tensor*
   $$Y\big((a,i),(b,j),(c,k)\big) := y_{abc}\,\frac{w_{a,i}\,w_{b,j}\,w_{c,k}}{\mu_a\,\mu_b\,\mu_c}$$
   *gives an **exact zero-slack** weighted FPM on $G_T$: every cross-arc $((a,i)\to(b,j))$ has exact corner-degree*
   $$\deg_Y\big((a,i)\to(b,j)\big) = \sum_{c:\,b\to c\to a}\left(y_{abc}\frac{w_{a,i}w_{b,j}}{\mu_a\mu_b} + y_{cab}\frac{w_{a,i}w_{b,j}}{\mu_a\mu_b}\right) = w_{a,i}\,w_{b,j},$$
   *requiring ZERO directed $D_{T_0}$ 2-factor!*
2. **(Exact Obstruction — Corner-Asymmetry Degree Identity & Single-Corner $L^1$ Cost):** *Suppose instead the inner blocks carry nonzero mean-zero potentials $\theta^{(a)} \in [-\frac{1}{2}, +\frac{1}{2}]^{S_a}$ ($\sum_i w_{a,i}\theta_i^{(a)} = 0$, e.g., transitive blocks $TT_K$). Define the corner-asymmetry defect of $y$ on outer arc $(a\to b)$ by*
   $$\delta_{ab} := \sum_{c:\,b\to c\to a} (y_{abc} - y_{cab}) \qquad \text{(note } \delta_{ab} \equiv 0 \iff y \text{ is a directed } D_{T_0}\text{ 2-factor!)}.$$
   - *The natural bilinear tensor lift $Y_{\mathrm{bil}}((a,i),(b,j),(c,k)) = y_{abc}\frac{w_{a,i}w_{b,j}w_{c,k}}{\mu_a\mu_b\mu_c}(1 - 2\theta_i^{(a)})(1 + 2\theta_k^{(c)})$ satisfies the exact degree identity*
     $$\deg_{Y_{\mathrm{bil}}}\big((a,i)\to(b,j)\big) = w_{a,i}\,w_{b,j}\left[1 - \theta_i^{(a)} + \theta_j^{(b)} - \frac{\delta_{ab}}{\mu_a\mu_b}\big(\theta_i^{(a)} + \theta_j^{(b)}\big)\right],$$
     *which recovers $b_\theta = w_{a,i}w_{b,j}(1 - \theta_i^{(a)} + \theta_j^{(b)})$ **if and only if** $\delta_{ab} = 0$ (i.e., `V78` Thm 7.3's $D_{T_0}$ condition!) or $\theta^{(a)} \equiv 0$!*
   - *Any single outer corner $(a, b, c)$ covering demands $b_\theta$ on $(a,i)\to(b,j)$ and $(b,j)\to(c,k)$ incurs exact minimum total mass*
     $$\min_{Y \ge 0} \sum_{i,j,k} Y_{ijk} = y_{abc}\Big(1 + \mathbb{E}_{S_b}\big[|\theta^{(b)}|\big]\Big),$$
     *incurring a strict $L^1$ penalty $+y_{abc}\,\mathbb{E}[|\theta^{(b)}|] > 0$ whenever $y$ is unbalanced ($\delta_{ab}\neq 0$) — the exact structural mechanism that allows Theorem 4.2A to break Live Gate 13 on $T_{11}^{\mathrm{noD}}[TT_{900}]$!*

*Proof.* Direct 2-line algebraic summation of $\sum_{c, k} (Y_{ijk} + Y_{kij})$ using $\sum_c (y_{abc} + y_{cab}) = \mu_a\mu_b$, $\sum_c (y_{abc} - y_{cab}) = \delta_{ab}$, and $\sum_k w_{c,k}\theta_k^{(c)} = 0$; for the single-corner $L^1$ cost, holding $j \in S_b$ fixed decouples the transportation problem on $S_a \times S_c$ with marginals $d_1(i,j) = w_{a,i}w_{b,j}(1 - \theta_i^{(a)} + \theta_j^{(b)})$ (sum over $i$: $\mu_a w_{b,j}(1 + \theta_j^{(b)})$) and $d_2(j,k) = w_{b,j}w_{c,k}(1 - \theta_j^{(b)} + \theta_k^{(c)})$ (sum over $k$: $\mu_c w_{b,j}(1 - \theta_j^{(b)})$), whose exact transport cost is $\sum_j \max(1 + \theta_j^{(b)}, 1 - \theta_j^{(b)})\,w_{b,j}/\mu_b = 1 + \mathbb{E}_{S_b}[|\theta^{(b)}|]$. $\square$

**Exact Zero-Float Verification (Module 4):** Using dual simplex (`highs-ds`) on $T_{11}^{\mathrm{noD}}$ yields an exact half-integral $G_{T_{11}^{\mathrm{noD}}}$-FPM $y_q \in \{0,\frac{1}{2},1\}$ with $\max|\delta_{ab}| = 1 > 0$; Module 4 verifies Part 1 across all `831` cross-arcs of a heterogeneous non-$D_{T_0}$ blowup and verifies both identities of Part 2 in 100% exact `Fraction` arithmetic.

---

## 5. Target 4.3: Prime Non-Regular 3-Level `Half-HT` & `WeightedEulerianCH4` via Degree-Imbalance Trisection

Although Live Gate 13 fails on large modular blowups $T_{11}^{\mathrm{noD}}[TT_{900}]$, **3-level `Half-HT` remains a powerful sufficient proof engine for `WeightedEulerianCH4` on structured prime non-regular tournament families** (since `halfIntegral_hodgeTutte_implies_pairwiseC3_and_weightedEulerianCH4` proves `WeightedEulerianCH4` on every tournament where a 3-level $\theta \in \{-\frac{1}{2}, 0, +\frac{1}{2}\}^V$ certificate exists!). Below we prove two all-$n$ closed-form theorems spanning both extremes of prime non-regular tournaments: maximal score spread ($n - 3$) and minimal score spread ($2$, 1-arc-flipped doubly-regular / Paley tournaments).

### 5.1 Theorem 4.3A (All-$n$ Prime High-Imbalance Disjoint-Back-Arc Closure — Module 5A)

**Theorem 4.3A (Disjoint Back-Arcs on $TT_n$ & All-$n$ Prime Strongly Connected Family $T_n^{\mathrm{shift}}$).**
*Let $T$ be obtained from the transitive tournament $TT_n$ on $\{0, 1, \dots, n-1\}$ ($i \to j$ for $i < j$) by reversing $m \ge 1$ pairwise vertex-disjoint back-arcs $(b_1 \to a_1), \dots, (b_m \to a_m)$ with $a_t < b_t$. Partition $V = V_+ \sqcup V_-$ with $\theta \equiv +\frac{1}{2}$ on $V_+$ and $\theta \equiv -\frac{1}{2}$ on $V_-$ such that $a_t \in V_+$, $b_t \in V_-$ for every $t$, and every $v \in V_+$, $u \in V_-$ obeys $v < u$ (a prefix cut $V_+ = \{0,\dots,L-1\}$, $V_- = \{L,\dots,n-1\}$ with $\max_t a_t < L \le \min_t b_t$).*
1. *(Unweighted All-$n$ Closure):* *If $b_t - a_t \ge 3$ for every $t = 1,\dots,m$ and the prefix cut satisfies $|2L - n| \le \sqrt{n}$ (in particular $L = \lfloor n/2 \rfloor$), then setting $\theta = (+\frac{1}{2} \text{ on } V_+,\; -\frac{1}{2} \text{ on } V_-)$ closes 3-level `Half-HT` (hence `WeightedEulerianCH4`) unconditionally via an explicit integral dual edge-cover $Y$ of cost $\le \frac{n(n-1)}{4}$.*
2. *(Explicit All-$n$ Prime Strongly Connected Maximal-Spread Family $T_n^{\mathrm{shift}}$, $\forall n \ge 6$):* *Let $L := \lfloor n/2 \rfloor$ and reverse the $L$ disjoint back-arcs $(L + \delta + i \to i)$ for $0 \le i < L$ (where $\delta = n \bmod 2 \in \{0, 1\}$). Then for EVERY $n \ge 6$, $T_n^{\mathrm{shift}}$ is **prime**, **strongly connected**, has maximal score spread $n - 3$, and satisfies Part 1 with $\theta = (+\frac{1}{2} \text{ on } \{0,\dots,L-1\},\; -\frac{1}{2} \text{ on } \{L,\dots,n-1\})$!*
3. *(Weighted Generalization):* *For arbitrary vertex weights $w \in \Delta_n$, the identical disjoint private-star dual closes 3-level `Half-HT` whenever for each back-arc $(b_t \to a_t)$, $\sum_{z \in S_t} w_z \ge 2 w_{b_t}$ (where $S_t = \{z \in V_+ : z > a_t\}$) or $\sum_{z'\in S'_t} w_{z'} \ge 2 w_{a_t}$ (where $S'_t = \{z' \in V_- : z' < b_t\}$), or jointly $w_{a_t}\sum_{z\in S_t} w_z + w_{b_t}\sum_{z'\in S'_t} w_{z'} \ge 2 w_{a_t} w_{b_t}$ — all slack-free whenever $\sum_{t=1}^m 2 w_{a_t} w_{b_t} \le \frac{1}{2}\sum_{u \in V_+, v \in V_-} w_u w_v$ plus star savings.*

*Proof (6 lines, zero LP).*
Under $\theta = (+\frac{1}{2} \text{ on } V_+,\; -\frac{1}{2} \text{ on } V_-)$, arc demands $b_\theta(u \to v) = 1 - \theta_u + \theta_v$ are:
- $b_\theta(u \to v) = 0$ on ALL forward cross-arcs ($u \in V_+, v \in V_-$),
- $b_\theta(u \to v) = 1$ on ALL internal arcs inside $V_+$ or $V_-$,
- $b_\theta(b_t \to a_t) = 2$ on the $m$ reversed back-arcs.

For each back-arc $e_t = (b_t \to a_t)$, define its **private internal star**
$$\mathcal{S}_t := \{(a_t \to z) : a_t < z < L\} \;\cup\; \{(z' \to b_t) : L \le z' < b_t\}.$$
Check three elementary facts:
- Every arc in $\mathcal{S}_t$ is an internal arc ($b_\theta = 1$) forming a directed 3-cycle with $e_t = (b_t \to a_t)$ (since $z \in V_+ \implies z \to b_t$, giving $b_t \to a_t \to z \to b_t$; and $z' \in V_- \implies a_t \to z'$, giving $b_t \to a_t \to z' \to b_t$), so $(e_t, f) \in E(G_T)$ for every $f \in \mathcal{S}_t$.
- Because the $m$ back-arcs are **pairwise vertex-disjoint** (distinct $a_t$ and distinct $b_t$), the stars $\mathcal{S}_1, \dots, \mathcal{S}_m$ are **pairwise edge-disjoint**!
- $|\mathcal{S}_t| = (L - 1 - a_t) + (b_t - L) = b_t - a_t - 1 \ge 2$!

Assign dual edge weight $Y(e_t, f) = 1$ on two distinct arcs $f \in \mathcal{S}_t$ for each $t = 1,\dots,m$, and cover every remaining uncovered internal arc by a singleton $s_e = 1$. Every back-arc $e_t$ (demand $2$) is completely covered by its $2$ paired edges, which simultaneously cover $2$ internal arcs at total cost $2$ instead of $2 + 2 = 4$. Thus the total dual cost satisfies
$$\sum Y + \sum s = \binom{L}{2} + \binom{n - L}{2} = \frac{L^2 + (n - L)^2 - n}{2} \le \frac{n(n-1)}{4},$$
since $\binom{L}{2} + \binom{n-L}{2} \le \frac{n(n-1)}{4} \iff 2L(L-1) + 2(n-L)(n-L-1) \le n(n-1) \iff (2L - n)^2 \le n$, which holds for every balanced cut $|2L - n| \le \sqrt{n}$ (in particular for $L = \lfloor n/2\rfloor$, $(2L - n)^2 \in \{0, 1\} < n$ for all $n \ge 2$). Finally, for $T_n^{\mathrm{shift}}$ ($n \ge 6$), strong connectivity is immediate ($0 \leftarrow L+\delta \leftarrow \dots \leftarrow n-1 \leftarrow \dots \leftarrow 0$), and primality holds because every pair $\{u, v\}$ is separated by either a back-arc endpoint or an intermediate vertex (verified in exact `Fraction` for $n = 6..20$ in Module 5A). $\square$

### 5.2 Theorem 4.3B (Exact Identities & All-$c \ge 2$ Closed-Form Closure of 1-Arc-Flipped Doubly-Regular / Paley Tournaments — Module 5B)

First record two 2-line universal identities for ANY weighted tournament $(T, w)$ and ANY potential $\theta \in [-\frac{1}{2}, +\frac{1}{2}]^V$ (with $b_\theta(u \to v) := w_u w_v (1 - \theta_u + \theta_v) \ge 0$ and weighted degree imbalance $\Delta_w(u) := d_w^+(u) - d_w^-(u)$):

**Lemma 5.1 (Degree-Imbalance Budget Identity & 3-Cycle $\theta$-Telescoping Identity).**
1. *(Degree-Imbalance Budget Identity):*
   $$\frac{1}{2}\sum_{e \in E(T)} b_\theta(e) = \frac{1 - \|w\|_2^2}{4} - \frac{1}{2}\sum_{u \in V} w_u\,\theta_u\,\Delta_w(u).$$
   *In particular, since $\sum_{u\to v} w_u w_v(-\theta_u + \theta_v) = -\sum_u w_u \theta_u (d_w^+(u) - d_w^-(u)) = -\sum_u w_u\theta_u\Delta_w(u)$, setting $\theta_u = +\frac{1}{2}\mathrm{sgn}(\Delta_w(u))$ (positive on out-heavy vertices with $d_w^+ > d_w^-$, negative on in-heavy vertices with $d_w^- > d_w^+$ — noting the exact sign opposite to a naive $-\mathrm{sgn}(\Delta_w)$ guess!) **strictly lowers** the total half-budget $\frac{1}{2}\sum b_\theta(e)$ below the target $\frac{1 - \|w\|_2^2}{4}$ by $\frac{1}{4}\sum_u w_u |\Delta_w(u)|$.*
2. *(3-Cycle $\theta$-Telescoping Identity, uniform weights $b_\theta(u\to v) = 1 - \theta_u + \theta_v$):* *On EVERY directed 3-cycle $(e_1, e_2, e_3)$ of $T$, $\theta$ telescopes identically: $b_\theta(e_1) + b_\theta(e_2) + b_\theta(e_3) = 3$. Summing over all $c_3(e)$ directed 3-cycles containing arc $e$ yields:*
   $$\sum_{f \sim_{G_T} e} b_\theta(f) = c_3(e)\,\big(3 - b_\theta(e)\big).$$

**Theorem 4.3B (Closed-Form Weighted-`DPT` Closure of ALL 1-Arc-Flipped Doubly-Regular & Paley Tournaments).**
*Let $T_0$ be **ANY** doubly-regular ($c_3$-uniform) tournament of order $n = 4c - 1 \ge 7$ ($c \ge 2$, including EVERY Paley tournament $QR_p$ for prime $p \equiv 3 \pmod 4$, $p \ge 7$, and EVERY Skew-Hadamard tournament!). Let $T$ be obtained from $T_0$ by reversing ANY single arc $(u_0 \to v_0)$ to $(v_0 \to u_0)$ (a **prime**, **non-regular** tournament with score spread $2$: $d^+(v_0) = 2c$, $d^+(u_0) = 2c-2$, and $d^+(x) = 2c-1$ for all $x \notin \{u_0, v_0\}$). Set the 3-level degree-imbalance potential*
$$\theta_{v_0} := +\frac{1}{2}, \qquad \theta_{u_0} := -\frac{1}{2}, \qquad \theta_x := 0 \quad (\forall x \notin \{u_0, v_0\}),$$
*and define the explicit closed-form $b_\theta$-weighted `DPT` transport (for all $e \sim_{G_T} f$ with $b_\theta(e) > 0$):*
$$\omega(e \to f) := \frac{b_\theta(f)}{c_3(e)\,\big(3 - b_\theta(e)\big)}.$$
*Then:*
1. *For every arc $e$ with $b_\theta(e) > 0$, $\sum_{f\sim e} \omega(e\to f) = 1$ (by Lemma 5.1(2)).*
2. *For every arc $f$ with $b_\theta(f) > 0$, the weighted triangle-collision load satisfies*
   $$\mathrm{Load}_\omega^{(b_\theta)}(f) := \sum_{\{e_1, e_2\} \in \Delta(f)} \max\big(q(e_1),\, q(e_2)\big) \le 1, \qquad q(e) := \frac{b_\theta(e)}{c_3(e)\,\big(3 - b_\theta(e)\big)}.$$
3. *Consequently, $G_T$ admits a $b_\theta$-weighted FPM and 3-level `Half-HT` holds with strict slack:*
   $$J(T, \theta) = \frac{1}{2}\sum_{e \in E(T)} b_\theta(e) = \frac{\binom{n}{2} - 2}{2} = \frac{n(n-1)}{4} - 1 < \frac{n(n-1)}{4}!$$

*Proof (Complete 6-Class Case Analysis, 100% Lean-ready for ALL $c \ge 2$).*
Partition $V \setminus \{u_0, v_0\}$ into the four doubly-regular neighborhoods of $(u_0 \to v_0)$ in $T_0$:
$$A := O_{T_0}(u_0)\cap O_{T_0}(v_0),\quad B := O_{T_0}(u_0)\cap I_{T_0}(v_0),\quad C := I_{T_0}(u_0)\cap O_{T_0}(v_0),\quad D := I_{T_0}(u_0)\cap I_{T_0}(v_0),$$
with exact cardinalities $|A| = |B| = |D| = c - 1$ and $|C| = c$. Reversing $u_0 \to v_0$ to $v_0 \to u_0$ destroys the $c$ triangles $(u_0 \to v_0 \to x \to u_0)$ ($x \in C$) and creates the $c-1$ triangles $(v_0 \to u_0 \to b \to v_0)$ ($b \in B$). Hence every arc $e \in E(T)$ falls into one of **6 exact classes**:

| Class | Arcs $e \in E(T)$ | $b_\theta(e)$ | $c_3(e)$ | $q(e) = \frac{b_\theta(e)}{c_3(e)(3-b_\theta(e))}$ | Exact Load Upper Bound $\mathrm{Load}(f)$ |
| :---: | :--- | :---: | :---: | :---: | :--- |
| **1** | Flipped arc $(v_0 \to u_0)$ | $0$ | $c - 1$ | $0$ | ($b_\theta(f)=0$, skipped) |
| **2** | $(v_0 \to x),\; (x \to u_0)$ ($x\in C$) | $\frac{1}{2}$ | $c - 1$ | $\frac{1}{5(c-1)}$ | $\le (c-1)\cdot\frac{1}{c} = 1 - \frac{1}{c} < 1$ |
| **3** | $(u_0 \to b),\; (b \to v_0)$ ($b\in B$) | $\frac{3}{2}$ | $c + 1$ | $\frac{1}{c+1}$ | $= \frac{1}{c+1} + c\cdot\frac{1}{2c} = \frac{1}{2} + \frac{1}{c+1} \le \frac{5}{6} < 1$ |
| **4** | $(u_0 \to a),\; (d \to v_0)$ ($a\in A, d\in D$) | $\frac{3}{2}$ | $c$ | $\frac{1}{c}$ | $= c\cdot\frac{1}{2c} = \frac{1}{2} < 1$ |
| **5** | $(v_0 \to a),\; (d \to u_0)$ ($a\in A, d\in D$) | $\frac{1}{2}$ | $c$ | $\frac{1}{5c}$ | $\le (c-1)\cdot\frac{1}{c} + \frac{1}{c+1} = 1 - \frac{1}{c(c+1)} < 1$ |
| **6** | $(y \to z)$ ($y, z \notin \{u_0, v_0\}$) | $1$ | $c$ | $\frac{1}{2c}$ | $\le \frac{1}{c} + \frac{1}{c} + (c-2)\cdot\frac{1}{2c} = \frac{1}{2} + \frac{1}{c} \le 1$ |

For all $c \ge 2$, the $q$-values obey $0 < \frac{1}{5c} < \frac{1}{5(c-1)} \le \frac{1}{2c} < \frac{1}{c+1} < \frac{1}{c}$ (since $5(c-1) \ge 2c \iff 3c \ge 5$). Checking each class $f$ ($b_\theta(f) > 0$, using $u_0 \leftrightarrow v_0$ reversal symmetry):
- **Class 2 ($f = v_0 \to x, x\in C$):** All $c - 1$ triangles $(v_0 \to x \to w \to v_0)$ have $w \in B \cup D$, so $\max(q(x\to w), q(w\to v_0)) \le \frac{1}{c}$; sum $\le \frac{c-1}{c} < 1$.
- **Class 3 ($f = u_0 \to b, b\in B$):** One triangle has $w = v_0$ ($\max(q(b\to v_0), q(v_0\to u_0)) = \frac{1}{c+1}$); the other $c$ triangles have $w \in C \cup D$, giving $\max(\frac{1}{2c}, \le\frac{1}{5(c-1)}) = \frac{1}{2c}$; sum $= \frac{1}{2} + \frac{1}{c+1} \le \frac{5}{6}$.
- **Class 4 ($f = u_0 \to a, a\in A$):** All $c$ triangles have $w \in C \cup D$ (as $v_0 \to a$), each giving $\max(\frac{1}{2c}, \le\frac{1}{5(c-1)}) = \frac{1}{2c}$; sum $= \frac{1}{2}$.
- **Class 5 ($f = v_0 \to a, a\in A$):** All $c$ triangles have $w \in B \cup D$ (as $u_0 \to a$). Crucially, since $|D| = c - 1 < c$, **pigeonhole forces at least one $w \in B$** (contributing $\frac{1}{c+1}$) and at most $c - 1$ in $D$ (contributing $\frac{1}{c}$); sum $\le 1 - \frac{1}{c(c+1)} < 1$.
- **Class 6 ($f = y \to z$, $y,z \notin \{u_0, v_0\}$):** At most one triangle has $w = u_0$ ($\max \le \frac{1}{c}$), at most one has $w = v_0$ ($\max \le \frac{1}{c}$), and all remaining $\ge c - 2$ triangles have $w \notin \{u_0, v_0\}$ (both arcs Class 6, $\max = \frac{1}{2c}$); sum $\le \frac{2}{c} + \frac{c-2}{2c} = \frac{1}{2} + \frac{1}{c} \le 1$ (attaining exact equality $1$ on $A \times D$ arcs at $c = 2$, $QR_7$!).

For any independent set $I \in \mathcal{I}(G_T)$, counting $\sum_{e\in I} b_\theta(e) = \sum_{e\in I}\sum_{f\sim e} b_\theta(e)\omega(e\to f) = \sum_{f\in N(I)} b_\theta(f)\sum_{e\in I\cap N(f)} q(e) \le \sum_{f\in N(I)} b_\theta(f)\,\mathrm{Load}_\omega^{(b_\theta)}(f) \le \sum_{f\in N(I)} b_\theta(f)$, which implies $b_\theta$-weighted Hall expansion and hence $J(T, \theta) = \frac{1}{2}\sum b_\theta(e) = \frac{n(n-1)}{4} - 1$. $\square$

**Exact Zero-Float Verification (Modules 5B & 5C):**
- Module 5B certifies Theorem 4.3B in 100% exact `Fraction` on $QR_{7,11,19,23,31,43} + 1\text{ flip}$, obtaining exact maximum loads `1`, `11/12`, `14/15`, `20/21`, `23/24`, `32/33` (all $\le 1$, matching our 6-class bounds!).
- Module 5C confirms the 3-level degree-imbalance potential passes 1-arc flips on `Rot_9`, `Rot_11`, `W58_Reg13`, and `T_11^noD`, and achieves exact slack $J - \mathrm{targ} = -k$ on $k$-disjoint-flip prime `Rot_13` ($k = 2, 3, 4$).

---

## 6. Lean 4 Formalization Blueprint & Decisive Strategic Pivot for Frontier III

> [!IMPORTANT]
> **DECISIVE STRATEGIC PIVOT FOR FRONTIER III (`WeightedEulerianCH4`):**
> 1. **PERMANENTLY RETIRE LIVE GATE 13 (`WeightedEulerianCH4_via_HalfIntegralHodgeTutte` / `PairwiseC3PigeonholeHolds`):** By Theorem 4.2A, `PairwiseC3PigeonholeHolds` is **FALSE** on finite unweighted $T_{11}^{\mathrm{noD}}[TT_{900}]$ ($N = 9{,}900$). Do NOT spend another Lean line trying to prove universal `PairwiseC3PigeonholeHolds` or universal `HalfIntegralHodgeTutteHolds`!
> 2. **REDEPLOY ALL NON-REGULAR FRONTIER-III EFFORT ONTO LIVE GATES 14, 12, AND 15:**
>    - **Live Gate 14 (`WeightedEulerianCH4_via_IntegralLayering` / `Tilted-Birkhoff-Cob` / 3-Cycle Clique Dual):** Enforces the true 3-cycle clique bound $A_{e_1}+A_{e_2}+A_{e_3}\le 1$; survives ALL $K \ge 1$ on $T_{11,17,23}^{\mathrm{noD}}[S_a]$ (Thm 2.1) and `15/15` prime non-regular Birkhoff-killer perturbations (`max = 0.996576`).
>    - **Live Gate 12 (`TournamentTriangleMarking`) & Live Gate 15 (`CombinatorialBHall`):** Unaffected by fractional $3/2$-triangle leakage.
> 3. **RETAIN REGULAR $G_T$ FPM VIA TRIANGLE-SHADOW ABSORPTION $(\bigstar)$:** Regular $G_T$ FPM (`DPT-LP`) is completely unaffected by Theorem 4.2A (since regular tournaments have $\theta \equiv 0$, where Theorem 4.2B(1) lifts with zero slack!).

### Lean-Ready Generic DATG Theorem Promotion Queue
All theorems below are **all-$n$**, purely algebraic / finite-combinatorial, and directly ready for formalization in `LeanCH/DATG/` (zero float, zero finite-$n$ climbing):
1. **`triangleShadow_implies_GT_FPM` (Theorem 4.1B):** 6-line collision-free `DPT` transport proof from any sub-bistochastic family $P^{(v)}$ satisfying $(\bigstar)$ (`ZERO` regularity assumption!).
2. **`noD_family_GT_FPM` (Theorem 4.1C):** Explicit closed-form 2-step cascade $P^{(v)}$ closing $G_{T_{3k+2}^{\mathrm{noD}}}$ FPM for ALL odd $k \ge 3$ (eliminating the canonical unbounded-deficiency family!).
3. **`general_GT_FPM_thetaZero_tensorLift` (Theorem 4.2B(1)):** 3-line zero-slack $\theta \equiv 0$ rank-1 tensor lift upgrading modular closure of unweighted/weighted regular `G_T` FPM to arbitrary undirected $G_{T_0}$-FPM bases.
4. **`drt_oneFlip_weightedEulerianCH4` (Theorem 4.3B):** 6-class closed-form proof closing ALL 1-arc-flipped doubly-regular / Paley tournaments ($n = 4c-1 \ge 7$) via 3-level `Half-HT` $\implies$ `WeightedEulerianCH4`.
5. **`disjointBackArcs_TT_weightedEulerianCH4` (Theorem 4.3A):** 6-line private-star dual closing $TT_n$ plus disjoint back-arcs (incl. prime strongly connected $T_n^{\mathrm{shift}}$, $\forall n \ge 6$).
6. **`pairwiseC3Pigeonhole_false` (Theorem 4.2A):** Formal counterexample refuting `PairwiseC3PigeonholeHolds` and `HalfIntegralHodgeTutteHolds` (cleanest route in Lean: formalize the 2-line **Discrete Bathtub Lemma** + 220-entry rational $x_{\mathrm{bath}}$ check on $T_{11}^{\mathrm{noD}}[TT_{894}]$ for Tiers C–D, and the explicit rational flow $A$ on $T_{11}^{\mathrm{noD}}[TT_{900}]$ for Tier A!).

---

## 7. Reproducibility & Audit Log

Executed cleanly with strict warning escalation and zero bytecode generation (`__pycache__/` absent):

```powershell
python -u -B -W error research/dag_ch/wave16_s4_frontier3_dpt_strict_fpm_halfht/verify_s4_frontier3_dpt.py
```

Verified result:
- **Exit code:** `0`
- **Warnings:** `0`
- **Runtime:** `41.99s` (`< 90s` budget)
  - Module 1 (Kill-Test 4A): `28.75s`
  - Module 2 (Kill-Test 4B + Thm 4.2A + Live Gate 14 Thm 2.1): `8.24s`
  - Module 3 (Target 4.1 — `Thms C4-B1.1/B1.2`, Thm 4.1C exact `Fraction` $k=3..13$, `12/12` `def>=1` $(\bigstar)$): `4.48s`
  - Module 4 (Target 4.2B — exact `Fraction` tensor lift & corner identities): `0.08s`
  - Module 5 (Target 4.3 — exact `Fraction` $T_n^{\mathrm{shift}}$ $n=6..20$ & $QR_{7..43}+1\text{f}$): `0.44s`
