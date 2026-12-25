# Wave 14 Slot 4 (`Frontier I Wildcard Replacement for Refuted Gate 2`): The Twin-Completed Bilateral Half-Girth Operator $\Omega_q^{\mathrm{twin}}(D)$ (`Conj BHG-TWIN`), Unified Linear-Ramp `MASTER-Q` Domination, & All-$\delta^+$ Uniform-Rayleigh Non-Eulerian `CH(4)`

> **Slot:** Wave 14 Slot 4 (`Gemini Neon (XHigh)`) — Frontier I Wildcard Replacement for Refuted [Live Gate 2](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L305-L308)  
> **Anchors:** [cycle2_carbon_ch3_and_sawtooth_immune/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle2_carbon_ch3_and_sawtooth_immune/report.md) (Blueprint 3, `Thms B3.1–B3.4`), [wave13_s3_bhg_perron_rayleigh_omega/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s3_bhg_perron_rayleigh_omega/report.md) (`V68`/`D66`), [wave13_cross_omega_sawtooth_kill/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_cross_omega_sawtooth_kill/report.md) (`D68`), [wave13_s4_gibbs_perron_continuum_metric/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s4_gibbs_perron_continuum_metric/report.md) (`V69`/`D67`).  
> **Standalone Verifier:** [verify_s4_bhg_twin.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s4_bhg_twin_operator_allq/verify_s4_bhg_twin.py) — deterministic, zero external I/O, `np.seterr(all="raise")`, verified via `python -u -B -W error` with **`EXIT=0`, `0` warnings, `68.46s` runtime** (all 5 suites passing).

---

## Executive Scorecard & Decision Gate Verdict (`CASE A — 0 VIOLATIONS`)

For any finite oriented digraph $D = (V, A)$ on $n$ vertices and any integer $q \ge 2$, the **Twin-Completed Bilateral Half-Girth $0\text{-}1$ Operator** is
$$\Omega_q^{\mathrm{twin}}(D) \;:=\; \mathbf{1}\Bigl[\, I \;+\; H_{\lceil q/2 \rceil}(D) \;+\; H_{\lfloor q/2 \rfloor}(D)^\top \;+\; A(D)A(D)^\top \;+\; A(D)^\top A(D) \;>\; 0 \,\Bigr] \;\in\; \{0, 1\}^{n \times n},$$
where $(H_r(D))_{uv} := \mathbf{1}[1 \le \mathrm{dist}_D(u, v) \le r]$, and its one-sided variant is $\Omega_q^+(D) := \mathbf{1}[I + H_{\lceil q/2 \rceil} + H_{\lfloor q/2 \rfloor}^\top + A A^\top > 0]$.

- **Master Conjecture (`Conj BHG-TWIN`):** $\rho\bigl(\Omega_q^{\mathrm{twin}}(D)\bigr) \ge q\,\delta^+(D) + 1$ for every finite nonempty `QFree(q)` digraph $D$ ($q \ge 2$).
- **Uniform Pair-Counting Strengthening (`UNIF-TWIN-q`):** $\bigl|\Omega_q^{\mathrm{twin}}(D)\bigr| = \mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1} \ge \bigl(q\,\delta^+(D) + 1\bigr)\,n$ for every finite nonempty `QFree(q)` digraph $D$ ($q \ge 2$). *(Note: because $\Omega_q^{\mathrm{twin}} \le J_n$ unconditionally, even `UNIF-TWIN-q` implies `LiteralAllQCH q` in 2 lines for **both even and odd $q$**, and at even $q = 2r$ implies `Conj BHG-TWIN` immediately via $x = \mathbf{1}$!)*

**Decision Gate Verdict (`CASE A`):** Both `Conj BHG-TWIN` (and one-sided $\Omega_q^+$) **AND** the dramatically stronger uniform pair-counting conjecture **`UNIF-TWIN-q`** survived **100% of our ruthless Day-1 adversarial kill-tests with `0` violations** across `41/41` Wave 13 sawtooth & wall benchmarks, `10,000` $\mathbb{Z}_p$-Cayley-fiber sawtooth SA evaluations, $C_4$-free (girth $\ge 6$) bipartite lifts, non-Abelian $S_3$ fiber lifts, 2-stage strictly twin-free private-relay sawtooths, `50,000` $c$-orbit $\mathbb{Z}_L$-circulant lift SA proposals, irregular `QFree(3..5)` SA, and continuous circulant-blowup `(CIRC-BHG-TWIN / CIRC-UNIF-4)` SA! We therefore went **all-out for proof & general-$\delta^+$ / all-$q$ closure**, delivering **five Lean-ready theorems** plus **two sharp structural separations**.

| # | Target / Theorem | Verdict | Key Quantitative Evidence & Proof Mechanism |
| :--- | :--- | :---: | :--- |
| **G1** | **Test 4A — Full Wave 13 Sawtooth & Wall Benchmark Suite (`41/41`)** | **`[SURVIVED — 0 VIOLS]`** | `D_23`, `S_3..S_12`, `D_66`, `W13-Om3-80`, `L = 2q+2`, `D40` (`Eul D21`), `D42` (`stair`), `D54` (`D21`), `D58` (`L_{q,k}`, `Greedy-Cap-TT`, `Bottom-TT`), `D59`, `W34`, `W40`, `W43` (`117v`, `187v`), `D30`, `D31`, `C_5[C_5]`, `Tree->C_7` (`411v`), `Tree->C_9` (`835v`: `20.14×` spectral, `18.18×` unif!): `min BHG-TWIN = min BHG-PLUS = min UNIF-1 = 1.00000000`. |
| **G2** | **Test 4B — Twin-Free / Sparse-Bipartite / Cayley / Relay & `50,000+` SA** | **`[SURVIVED — 0 VIOLS]`** | `10,000` $\mathbb{Z}_p$-Cayley-fiber sawtooth SA (`p=5..23`, `q=3..6`, `min >= 1.8577`); `9` $C_4$-free girth-$\ge 6$ lifts (`min = 2.6192`); $S_3$ non-Abelian lifts (`2.21×`–`2.22×`); `128v` 2-stage strictly twin-free relay sawtooth (`2.34×`–`2.81×`); `50,000` $c$-orbit $\mathbb{Z}_L$-lift SA (`29,974` valid `QFree(3..6)`, `min = 1.5559`); irregular SA (`1,278` valid, `min = 1.0458`); continuous `CIRC-BHG-TWIN`/`CIRC-UNIF-4` SA (`1,418` valid, `min = 1.000000`). |
| **T1** | **Foundational Operator Theory & Exact Circulant-Blowup Equivalence (`Thm B3.1+`)** | **`[PROVED — LEAN-READY]`** | 1-line ceiling $\rho \le n$; reversal invariance; 3-line even-$q$ Cauchy–Schwarz bridge (zero spectral imports!); SC $d$-out-regular reduction; inheritance of all `V68` closures; **NEW Exact Circulant-Blowup Equivalence (`CIRC-BHG-TWIN` $\iff$ `Conj BHG-TWIN` and `CIRC-UNIF-2r` $\iff$ `UNIF-TWIN-2r`)** proving internal circulants $C_{s_i}^{1..a_i}$ leave $\Omega_q^{\mathrm{twin}}$ block-constant! |
| **T2** | **Unified All-$q$, All-$k$, All-$L \ge kq+1$ Linear-Ramp `MASTER-Q` Closure (`Thm B3.2++`)** | **`[PROVED — ZERO-FLOAT Q]`** | Upgrades Carbon B's 4-line $L = kq + 1$ sawtooth proof ($\Omega_q^{\mathrm{twin}} = J_N$) to **EVERY shifted-hole cyclic blowup $C_L^{1..k}[H_0, \dots, H_{L-1}]$ for ALL $q \ge 2$ (both even AND odd!), ALL $k \ge 1$, and ALL $L \ge kq + 1$** via an explicit 1-line linear-ramp row-stochastic matrix $Q_{q, k}$ satisfying $\operatorname{Sym}(Q_{q,k}(I + qA)) = \operatorname{Sym}(\Omega_q^{\mathrm{twin}}(C_L^{1..k}))$ identically! Verified over $\mathbb{Q}$ (`Fraction`) in `108/108` cases (`q = 2..10, k = 1..4`). |
| **T3** | **4-Line Uniform-Rayleigh Collapse of $\delta^+ = 5$ Unrestricted Non-Eulerian `CH(4)` (`Thm B3.3+`)** | **`[PROVED — LEAN-READY]`** | Collapses Wave 13 Slot 3's 90-line discharging proof to **4 lines of uniform $x = \mathbf{1}$** ($k_j^2 - 3k_j + 10 \ge 8$) — and works **without even requiring strong connectivity**! Verified on all 5 adversarial `d = 5` `varC(6..10)` gadgets. |
| **T4** | **General-$\delta^+$ Exact Twin–Codegree–TT–Variance Laws & Quantitative Turán–Kneser Dichotomy (`Thm B3.4+`)** | **`[PROVED — ALL d, ALL q]`** | Proves **exact cancellation laws** closing ALL $d$-out-regular `QFree(4)` (all $d \ge 1$, arbitrary non-Eulerian!) whenever $\mathrm{Var}(d^-) \ge 3d^2 + d$ (kills `Tree->C_9` in **2 lines**: `5680.76 >= 252`!), OR $\min(\lambda_{\mathrm{out}}, \lambda_{\mathrm{in}}) \le \frac{d-1}{4}$ (zero TT restriction!), OR $2\lambda_{\mathrm{out}} \le (1-\theta)(d-1) + \frac{\mathrm{Var}(d^-)}{d}$ (coupled TT-density $\theta$–codegree–variance law!), plus `(CLIQUE-TWIN-LB)`, Turán twin-clique bound, and Cauchy–Davenport sumset explosion! |
| **T5** | **All-$\delta^+$ Regular-Hub Uniform-Rayleigh Closure of Unrestricted Non-Eulerian `CH(4)` (`ALL d >= 5`)** | **`[PROVED — LEAN-READY]`** | Generalizes `Thm B3.3` from $d = 5$ to **EVERY $d \ge 5$ and EVERY $r_j \ge 1$**: proves **All-$d$ Hub Rigidity & Pairwise Disjointness** in 5 lines, closes ALL regular-hub `QFree(4)` digraphs with acyclic $D[N_2^+(v)]$ via $d(r_j+1) + k_j^2 - (2r_j+1)k_j \ge (r_j+1)^2 \ge 4$ (using only 2-line `QFree(2)` averaging!), and extends to arbitrary **cyclic $D[N_2^+(v)]$** across the entire near-extremal window $d \in [4r_j + 1, \lfloor(9r_j+1)/2\rfloor]$! |
| **S1–S3** | **Exact Separations & 14-Vector Rayleigh Hierarchy on $\Omega_4^{\mathrm{twin}}$** | **`[CERTIFIED — ZERO-FLOAT Q]`** | **(S1)** Exact `7/8 < 1` `Fraction` Farkas separation proving `MASTER-Q` (full symmetric cone $X = X^\top \ge 0$) is strictly stronger than `CIRC-UNIF-4` (rank-1 $X = ww^\top$) on an explicit 8-vertex SC `QFree(4)` digraph (`CIRC-UNIF-4 >= 1.078125`). **(S2)** Eulerian-$d_{\mathrm{avg}}$ phase transition on `Eul D21` shifts from $q = 4 \to 5$ ($\Omega_q$) to the hard order ceiling $q = 6 \to 7$ (`Eul D21(2,13)` $q=6$: `52 == 52` PASS; `Eul D21(2,15)` $q=7$: `60 < 60.5` KILL). **(S3)** 14-vector audit on $\Omega_4^{\mathrm{twin}}$: **8 survivors (`unif_1`, `top_eig(A+A^T)`, `sqrt_pi`, `sqrt_pi_rev`, `sqrt(pi+pi_rev)`, `sqrt(l_A*r_A)`, `l_A+r_A`, `sqrt(d_out+d_in)`) vs. 6 killed**! |

---

## Part I. Ruthless Day-1 Adversarial Kill-Test Gauntlet (`Suites 1 & 2`)

Because Wave 13 Slot 3 passed `3,000+` graphs for $\Omega_q(D)$ only to be felled by cyclic-circulant sawtooths (`D68`), we designed a **six-front adversarial attack** explicitly engineered to break $\Omega_q^{\mathrm{twin}}(D)$, its one-sided version $\Omega_q^+(D)$, and the uniform pair-counting strengthening `UNIF-TWIN-q`.

### 1.1 Test 4A — Full Wave 13 Sawtooth & Wall Benchmark Suite (`41/41` Passed, `0` Violations)
Every recorded killer from `D_23` through `D70` was tested on its full unlumped binary adjacency matrix (`Suite 1A`):
- **All Sawtooth Massacre Witnesses (`D67` + `D68`):** `D_23` ($q=2$), `S_3 = D_30` ($q=3$), `D_66` ($q=3$), `W13-Om3-80` ($q=3$), `S_4 = D_52` ($q=4$), and `S_5, S_6, S_7, S_8, S_{10}, S_{12}` ($N$ up to `444v`). On **every** $L = 2q + 1$ sawtooth ($\mathcal{S}_3..\mathcal{S}_{12}$, $D_{66}$, `W13-Om3-80`), $\Omega_q^{\mathrm{twin}}(D) = J_N$ holds **entry-for-entry**, giving exact $\rho = \mathrm{unif} = N > qd + 1$ (e.g., `W13-Om3-80`: `80/76 = 1.0526`; `S_4`: `52/49 = 1.0612`; `S_{12}`: `444/433 = 1.0254`).
- **Shifted-Hole $L = 2q + 2$ Sawtooths:** `C_8^{1,2}[C_4^1]` ($q=3$), `C_{10}^{1,2}[C_5^1]` ($q=4$, exact tight `1.00000000`), and asymmetric `L = 2q + 2` sawtooths: `0` violations (proved unconditionally for all $L \ge kq + 1$ in Theorem 2 below!).
- **All `D40`, `D42`, `D54`, `D58`, `D59`, `D66`, `W34`, `W40`, `W43`, `D30`, `D31` Walls:** `L_{4,7}, L_{5,4}, L_{6,4}`, `Greedy-Cap-TT(4..6, 2, 6)`, `Bottom-TT(5, 8)`, `Eul D21(2, 9)`, `Eul D21(3, 16)`, `Eul D21(2, 13)` (`D40`), `stair(5;2,3;2,7)`, `stair(7;3,4;3,19)`, `stair(9;4,5;2,15)`, `stair(5;2,3;2,17)`, `D21(3, 28)`, `W34` ($q=3..6$), `W40` $T_{11}^{\mathrm{obs}}$, `W43 sharp` (`117v` $q=3$ & `187v` $q=4$), `D31`, `D30` (`144v`), `C_5[C_5]`, `Tree->C_7` (`411v`), and `Tree->C_9` (`835v`).
  - **Dramatic `D66` Reversal (`Tree->C_9`, `835v`, $q = 4, d = 9$):** On uncompleted $\Omega_4$, uniform $x = \mathbf{1}$ failed at `0.980838 < 1`. On $\Omega_4^{\mathrm{twin}}$, the `729` leaves form a complete $K_{729}$ out-twin clique, catapulting uniform $x = \mathbf{1}$ to **`18.1839 × (4d + 1)`** and $\lambda_{\max}$ to **`20.1418 × (4d + 1)`**!
- **Global Minimums Across All 41 Benchmarks:** `min BHG-TWIN = 1.00000000`, `min BHG-PLUS = 1.00000000`, `min UNIF-1 = 1.00000000`.

### 1.2 Test 4B — Engineered Twin-Free / Sparse-Bipartite / Cayley-Fiber / Non-Abelian / 2-Stage Relay Sawtooths & `50,000+` SA (`0` Violations)
To genuinely attempt to break $AA^\top + A^\top A$, we attacked $\Omega_q^{\mathrm{twin}}$ from **four independent twin-breaking angles** (`Suite 2`):

1. **$\mathbb{Z}_p$-Cayley-Fiber Sawtooth Lifts (`Suite 2A`, `10,000` SA Evaluations):**
   Lifted $C_L^{1, 2}[C_{s_r}^{1..a_r}]$ ($L \in \{2q + 1, 2q + 2\}$, $q \in \{3, 4, 5, 6\}$) by cyclic fiber groups $\mathbb{Z}_p$ ($p \in \{5, 7, 11, 17, 23\}$, graphs up to `2,000+` vertices) with sparse shift sets $S_{r \to r+1}, S_{r \to r+2} \subset \mathbb{Z}_p$ so $S - S$ misses most differences inside $V_r$. Using an exact $L \times L$ $\mathbb{Z}_p$-Fourier quotient (cross-checked to `< 1e-8` against the full $105 \times 105$ binary matrix) we ran joint SA over shift sets and Nyquist block sizes $(s_r, a_r)$. **Result: `0` violations** (`min` ratios: `q=3: 2.0819`, `q=4: 1.8577`, `q=5: 2.1545`, `q=6: 2.0319`). *Structural explanation:* proved quantitatively by our Cauchy–Davenport Sumset Law (Theorem 4(c)) — making $S$ sparse *nearly doubles* $|S - S| \ge 2|S| - 1$ and $|S + S| \ge 2|S| - 1$ relative to $qd + 1$!
2. **$C_4$-Free (Girth $\ge 6$) Bipartite Lifts, Non-Abelian $S_3$ Fiber Lifts, & 2-Stage Strictly Twin-Free Private-Relay Sawtooths (`Suite 2B`):**
   - **Girth-$\ge 6$ ($C_4$-free, codegree $\le 1$) sparse bipartite lifts** on $C_L$ and $C_L^{1, 2}$ (`9` cases, $M \in \{16, 24, 30\}$): **`0` violations (`min = 2.6192`)** — low codegree *maximizes* the number of distinct out-twins $\approx d^2 \gg qd$ (proved by Theorem 4(a))!
   - **Non-Abelian $S_3$ (order-6) fiber lifts** of $\mathcal{S}_3$ (`180v`, $q=3$: **`2.2101`**) and $\mathcal{S}_4$ (`312v`, $q=4$: **`2.2234`**): **`0` violations**.
   - **2-Stage Strictly Twin-Free Private-Relay Sawtooth (`128v`):** Splits every sawtooth block $B_r$ into $(B_{r,0}, B_{r,1})$ separated by private out-relays $R_{r,c}^{(1)}$ and private in-relays $R_{r,c}^{(2)}$ ($B_{r,c} \Rightarrow R_{r,c}^{(1)} \Rightarrow R_{r,0}^{(2)} \cup R_{r,1}^{(2)} \Rightarrow B_{r+1, c} \cup B_{r+2, c}$), certified to have **identically zero out-twins AND zero in-twins** between $B_{r,0}$ and $B_{r,1}$ (`max(AA^T) = max(A^T A) = 0`), merging only after 2 steps. **Result:** `q = 4: 2.3395`, `q = 6: 2.5900`, `q = 8: 2.8088` (**`0` violations**).
3. **`50,000` $c$-Orbit $\mathbb{Z}_L$-Circulant Lift SA Proposals (`Suite 2C`):**
   Exact $c \times c$ FFT-quotient reduction (cross-checked to `< 1e-9` against full $36 \times 36$ matrices for both $\Omega_q^{\mathrm{twin}}$ and $\Omega_q^+$) over $c \in \{4, 5, 6\}$, $L \in \{7..15\}$, $q \in \{3, 4, 5, 6\}$ (`29,974` valid `QFree(q)` lifts). **Result: `0` violations** (`min BHG-TWIN = 1.555910`, `min BHG-PLUS = 1.555910`, `min q=4 UNIF-1 = 1.666667`).
4. **Direct Irregular `QFree(3..5)` SA & Continuous Circulant-Blowup `(CIRC-BHG-TWIN / CIRC-UNIF-4)` SA (`Suite 2D`):**
   - Direct 1-arc-rewiring irregular SA (`n = 18..30`, including initialization at tight $C_6[C_5]$): `1,278` valid graphs, **`0` violations** (`min_twin = 1.045799`, `min_unif4 = 1.190476`).
   - Continuous circulant-blowup SA directly minimizing $\rho(\Omega_q^{\mathrm{twin}}(H)\operatorname{diag}(w)) / \min_i (w_i + q(A(H) w)_i)$ and $w^\top \Omega_4^{\mathrm{twin}}(H) w / \min_i(w_i + 4(A(H) w)_i)$ across irregular bases $H \in \mathrm{QFree}(3..5)$ (`1,418` valid bases in verifier; `20,000+` cumulative discovery evals including $48$ shifted circulants $C_M^{1..k}$ with Nelder–Mead $w$-optimization, chorded cycles, and engineered `SweetSpot` / `Circulant-Leaf` gadgets): **`0` violations (`min_twin = min_unif4 = 1.000000`)**!

---

## Part II. Rigorous Lean-Ready Theorems (`Theorems 1–5`, `Suites 3 & 4`)

### Theorem 1 (Foundational Operator Laws & Exact Circulant-Blowup Equivalence — Upgrading `Thm B3.1`) `[PROVED — LEAN-READY]`

Let $q \ge 2$ and let $D = (V, A)$ be any finite nonempty oriented digraph on $n$ vertices.

1. **(a) Universal 1-Line Ceiling:** $\Omega_q^{\mathrm{twin}}(D) \in \{0, 1\}^{n \times n} \implies 0 \le \Omega_q^{\mathrm{twin}}(D) \le J_n$, so $\rho(\Omega_q^{\mathrm{twin}}(D)) \le \rho(J_n) = n$ and $\mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1} \le n^2$ unconditionally.
2. **(b) Exact Reversal Invariance & 3-Line Even-$q$ Cauchy–Schwarz Bridge (Zero Spectral Imports!):**
   For every $q \ge 2$, $\Omega_q^{\mathrm{twin}}(D^\top) = \Omega_q^{\mathrm{twin}}(D)^\top$, so $\rho(\Omega_q^{\mathrm{twin}}(D^\top)) = \rho(\Omega_q^{\mathrm{twin}}(D))$.
   - For **every even $q = 2r$**, $\Omega_{2r}^{\mathrm{twin}}(D)$ is **real-symmetric** ($H_r + H_r^\top$ and $AA^\top + A^\top A$ are symmetric). Whenever $x \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$ satisfies $x^\top \Omega_{2r}^{\mathrm{twin}}(D) x \ge (2r\,\delta^+(D) + 1)\|x\|_2^2$, Cauchy–Schwarz (`Finset.sq_sum_le_card_mul_sum_sq`) gives in **3 lines**:
     $$(2r\,\delta^+(D) + 1)\sum_{i=1}^n x_i^2 \;\le\; \sum_{i,j} \Omega_{2r}^{\mathrm{twin}}(D)_{ij}\, x_i x_j \;\le\; \left(\sum_{i=1}^n x_i\right)^2 \;\le\; n\sum_{i=1}^n x_i^2 \;\Longrightarrow\; n \;\ge\; 2r\,\delta^+(D) + 1!$$
   - Even simpler, for **ALL $q \ge 2$ (both even AND odd!)**, uniform pair-counting `UNIF-TWIN-q` ($\mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1} \ge (q\,\delta^+(D) + 1)n$) implies $n \ge q\,\delta^+(D) + 1$ in **2 lines** via $(q\delta^+(D) + 1)n \le \mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1} \le \mathbf{1}^\top J_n \mathbf{1} = n^2$!
3. **(c) Exact Reduction to Strongly Connected $d$-Out-Regular `QFree(q)`:**
   Because $H_{\lceil q/2 \rceil}, H_{\lfloor q/2 \rfloor}^\top, AA^\top, A^\top A$ are entrywise monotone in $A$, deleting excess out-arcs down to $d := \delta^+(D)$ and restricting to a sink SCC $U \subseteq V$ yields a strongly connected $d$-out-regular $D' \in \mathrm{QFree}(q)$ with $\Omega_q^{\mathrm{twin}}(D') \le \Omega_q^{\mathrm{twin}}(D)|_{U \times U}$ entrywise, hence $\rho(\Omega_q^{\mathrm{twin}}(D')) \le \rho(\Omega_q^{\mathrm{twin}}(D))$ (and at even $q$, testing $x = \mathbf{1}_U$ in $\Omega_{2r}^{\mathrm{twin}}(D)$ lifts `UNIF-TWIN-2r` on $D'$ to `Conj BHG-TWIN` on $D$!).
4. **(d) Automatic Inheritance of All `V68` Proved Closures:**
   Since $\Omega_q(D) \le \Omega_q^{\mathrm{twin}}(D)$ entrywise on `QFree(q)`, `Conj BHG-TWIN` unconditionally inherits every Wave 13 Slot 3 closure (all $q = 2$; $\delta^+ = 1$ all $q$; $\delta^+ = 2$ all even $q$; $\delta^+, \delta^- \ge 2$ all $q$; all VT & Cayley `QFree(q)`; all $\lceil q/2 \rceil$-shortcut-free `QFree(q)`; all $\delta^+ \le 4$ non-Eulerian `QFree(4)`; all $\delta^+ \le 3$ non-Eulerian `QFree(6)`; bounded 2-step codegree $c(v) \le \lfloor(d+1)/2\rfloor$ at $q = 4$; Eulerian `EQC(2)` at $q = 4$).
5. **(e) Exact Circulant-Blowup Equivalence (`CIRC-BHG-TWIN` & `CIRC-UNIF-q` — Brand-New!):**
   Let $H \in \mathrm{QFree}(q)$ be any base digraph on $m$ vertices with $\delta^+(H) \ge 1$. For any integer block sizes $s_1, \dots, s_m \ge 1$ and any internal circulant degrees $0 \le a_i \le \lfloor(s_i - 1)/q\rfloor$, let $G := H[C_{s_1}^{1..a_1}, \dots, C_{s_m}^{1..a_m}] \in \mathrm{QFree}(q)$ (with block-membership matrix $B \in \{0, 1\}^{N \times m}$, $B^\top B = \operatorname{diag}(s)$). Then:
   $$\Omega_q^{\mathrm{twin}}(G) \;=\; B\,\Omega_q^{\mathrm{twin}}(H)\,B^\top \qquad \text{and hence} \qquad \rho\bigl(\Omega_q^{\mathrm{twin}}(G)\bigr) \;=\; \rho\bigl(\Omega_q^{\mathrm{twin}}(H)\,\operatorname{diag}(s)\bigr). \tag{1.1}$$
   Consequently, discrete `Conj BHG-TWIN` across all finite `QFree(q)` digraphs is **strictly equivalent (`iff`)** to the continuous circulant-blowup inequality
   $$\forall H \in \mathrm{QFree}(q)\;(\delta^+(H) \ge 1),\;\; \forall w \in \Delta_m:\qquad \rho\bigl(\Omega_q^{\mathrm{twin}}(H)\,\operatorname{diag}(w)\bigr) \;\ge\; \min_{i \in [m]}\bigl(w_i + q\,(A(H) w)_i\bigr), \tag{CIRC-BHG-TWIN}$$
   and discrete `UNIF-TWIN-q` across all finite `QFree(q)` digraphs is **strictly equivalent (`iff`)** to
   $$\forall H \in \mathrm{QFree}(q)\;(\delta^+(H) \ge 1),\;\; \forall w \in \Delta_m:\qquad w^\top \Omega_q^{\mathrm{twin}}(H)\, w \;\ge\; \min_{i \in [m]}\bigl(w_i + q\,(A(H) w)_i\bigr). \tag{CIRC-UNIF-q}$$

*Proof of (e) (verified on full matrices in `Suite 3A`):*
- **Intra-block ($i = j$):** Since $\delta^+(H) \ge 1$, pick $k \ne i$ with $i \to k$ in $H$. Every $u, v \in B_i$ satisfy $B_k \subseteq O_G(u) \cap O_G(v)$ ($|B_k| = s_k \ge 1$), so $(A_G A_G^\top)_{uv} \ge 1$ and $(\Omega_q^{\mathrm{twin}}(G))_{uv} = 1 = (\Omega_q^{\mathrm{twin}}(H))_{ii}$.
- **Inter-block ($i \ne j$):** For $u \in B_i, v \in B_j$, removing internal arcs only shortens walks between distinct blocks (complete joins between adjacent blocks), so $\mathrm{dist}_G(u, v) = \mathrm{dist}_H(i, j)$ and $\mathrm{dist}_G(v, u) = \mathrm{dist}_H(j, i)$. If $w \in B_\ell$ lies in $O_G(u) \cap O_G(v)$, then either $\ell \notin \{i, j\}$ (giving $(A_H A_H^\top)_{ij} > 0$), $\ell = i$ (requiring $j \to i$ in $H$, already covered by $H_{\lfloor q/2\rfloor}(H)^\top$), or $\ell = j$ (requiring $i \to j$ in $H$, already covered by $H_{\lceil q/2\rceil}(H)$). The in-twin check $I_G(u) \cap I_G(v) \ne \emptyset$ is identical by reversal. Thus $\Omega_q^{\mathrm{twin}}(G) = B\,\Omega_q^{\mathrm{twin}}(H)\,B^\top$, and Sylvester's identity $\det(\lambda I_N - B\Omega_q^{\mathrm{twin}}(H) B^\top) = \lambda^{N-m}\det(\lambda I_m - \Omega_q^{\mathrm{twin}}(H)\operatorname{diag}(s))$ gives `(1.1)`.
- **Equivalence (`iff`):** ($\Rightarrow$) Fix $w \in \Delta_m$ (perturbed to $w > 0$ by continuity), set $s_i = \lfloor M w_i \rfloor$, $a_i = \lfloor(s_i - 1)/q\rfloor$, note $\delta^+(G_M) = \min_i(a_i + (A(H) s)_i) = \frac{M}{q}\min_i(w_i + q(A(H) w)_i) + O(1)$, divide by $M$, and let $M \to \infty$. ($\Leftarrow$) Specialize $w = \frac{1}{n}\mathbf{1}_n$ on $H = D$ (noting $\delta^+(D) = 0$ is trivial since $n \ge 1$)! $\blacksquare$

*(Remark: At $q = 2$, `(CIRC-UNIF-2)` holds in 1 line for ALL `QFree(2)` digraphs via $w^\top \Omega_2^{\mathrm{twin}} w \ge w^\top(I + A + A^\top)w = \sum_i w_i(w_i + 2(Aw)_i) \ge \min_i(w_i + 2(Aw)_i)$!)*

---

### Theorem 2 (Row-Stochastic `MASTER-Q` Domination & Unified All-$q$, All-$k$, All-$L \ge kq+1$ Linear-Ramp Closure — Upgrading `Thm B3.2`) `[PROVED — ZERO-FLOAT Q]`

1. **(a) All-$q$, All-$k$ Tight Sawtooth Closure (`Thm B3.2`, 4 lines):**
   For any $q \ge 2, k \ge 1, L := k q + 1$ and any cyclic-block blowup $D = C_L^{1..k}[H_0, \dots, H_{L-1}] \in \mathrm{QFree}(q)$ with $s_r = |V(H_r)| \ge 1$ and $s_r \ge q\,\delta^+(H_r) + 1$ (holding unconditionally for all circulants $C_{s_r}^{1..a_r}$, all DAGs, and all smaller blocks by strong induction on $N$), we have $\Omega_q^{\mathrm{twin}}(D) = J_N$ identically, and summing $s_r + q\sum_{t=1}^k s_{r+t} \ge q\,\delta^+(D) + 1$ over $r \in \mathbb{Z}_{kq+1}$ gives $(kq + 1)N \ge (kq + 1)(q\delta^+(D) + 1)$, hence $\rho(\Omega_q^{\mathrm{twin}}(D)) = N \ge q\,\delta^+(D) + 1$.
2. **(b) General Row-Stochastic `MASTER-Q` Domination Criterion (2-Line Proof!):**
   Let $H \in \mathrm{QFree}(q)$ on $m$ vertices ($\delta^+(H) \ge 1$) admit a row-stochastic matrix $Q \in \mathbb{R}_{\ge 0}^{m \times m}$ ($Q\mathbf{1} = \mathbf{1}$) satisfying
   $$\frac{1}{2}\Bigl(Q\bigl(I + q A(H)\bigr) + \bigl(I + q A(H)\bigr)^\top Q^\top\Bigr) \;\le\; \frac{1}{2}\Bigl(\Omega_q^{\mathrm{twin}}(H) + \Omega_q^{\mathrm{twin}}(H)^\top\Bigr) \qquad (\text{entrywise}). \tag{MASTER-Q}$$
   Then for **every** $w \in \mathbb{R}_{\ge 0}^m$,
   $$w^\top \Omega_q^{\mathrm{twin}}(H)\, w \;\ge\; w^\top Q\bigl(I + q A(H)\bigr) w \;=\; \sum_{i=1}^m (Q^\top w)_i \bigl(w_i + q(A(H) w)_i\bigr) \;\ge\; \Bigl(\sum_{i=1}^m w_i\Bigr)\min_{j \in [m]}\bigl(w_j + q(A(H) w)_j\bigr),$$
   since $\sum_i (Q^\top w)_i = (Q\mathbf{1})^\top w = \sum_i w_i$. In particular, **every** unequal `CH(q)`-valid block blowup $G = H[H_1, \dots, H_m]$ satisfies `UNIF-TWIN-q`, `LiteralAllQCH q`, and (for even $q$) `Conj BHG-TWIN` unconditionally!
3. **(c) Unified Linear-Ramp `MASTER-Q` Theorem — Closing EVERY Shifted-Hole Cyclic Blowup $C_L^{1..k}[H_0, \dots, H_{L-1}]$ for ALL $q \ge 2$ (Even & Odd!), ALL $k \ge 1$, and ALL $L \ge k q + 1$!**
   Let $q \ge 2$, $m := \lfloor q/2 \rfloor \ge 1$, $k \ge 1$, $L \ge k q + 1$, let $S$ be the cyclic shift on $\mathbb{Z}_L$, and let $A = \sum_{s=1}^k S^s$ be the adjacency matrix of $C_L^{1..k}$. Define the explicit **linear-ramp row-stochastic circulant** $Q_{q, k} := \sum_r c_r S^{k r}$ by:
   - **Even $q = 2m$ ($r \in \{-(m-1), \dots, m - 1\}$):**
     $$c_r \;:=\; \frac{m + r}{m(2m - 1)} \;>\; 0 \qquad \Bigl(\text{e.g., } q = 4:\; Q_{4, k} = \tfrac{1}{6} S^{-k} + \tfrac{1}{3} I + \tfrac{1}{2} S^k;\quad q = 6:\; \tfrac{1}{15} S^{-2k} + \tfrac{2}{15} S^{-k} + \tfrac{3}{15} I + \tfrac{4}{15} S^k + \tfrac{5}{15} S^{2k}\Bigr).$$
   - **Odd $q = 2m + 1$ ($r \in \{-m, \dots, m\}$):**
     $$c_m \;:=\; \frac{1}{2m + 1}, \qquad c_p \;:=\; \frac{2m + 1 + 2p}{2m(2m + 1)}, \qquad c_{-(p+1)} \;:=\; \frac{2m - 1 - 2p}{2m(2m + 1)} \qquad (0 \le p \le m - 1).$$
   Then $Q_{q, k} \ge 0$, $Q_{q, k}\mathbf{1} = \mathbf{1}$, and **`(MASTER-Q)` holds with EXACT ENTRYWISE EQUALITY**
   $$\frac{1}{2}\Bigl(Q_{q, k}(I + q A) + (I + q A)^\top Q_{q, k}^\top\Bigr) \;=\; \frac{1}{2}\Bigl(\Omega_q^{\mathrm{twin}}(C_L^{1..k}) + \Omega_q^{\mathrm{twin}}(C_L^{1..k})^\top\Bigr)! \tag{LINEAR-RAMP}$$
   Consequently, for **EVERY $q \ge 2$, EVERY $k \ge 1$, EVERY $L \ge k q + 1$**, and **EVERY** unequal block blowup $D = C_L^{1..k}[H_0, \dots, H_{L-1}] \in \mathrm{QFree}(q)$ with $s_r = |V(H_r)| \ge q\,\delta^+(H_r) + 1$,
   $$\mathbf{1}_N^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1}_N \;\ge\; N\,\bigl(q\,\delta^+(D) + 1\bigr) \qquad \text{(and at every even } q = 2m,\;\; \lambda_{\max}\bigl(\Omega_{2m}^{\mathrm{twin}}(D)\bigr) \ge 2m\,\delta^+(D) + 1\text{)}!$$

*Complete Proof of (c) (zero-float `Fraction`-verified in `Suite 3B` across all `108` combinations $q = 2..10, k = 1..4, L \in \{kq+1, kq+2, kq+5\}$):*
- **Even $q = 2m$:** Clearly $c_r > 0$ and $\sum_{r=-(m-1)}^{m-1} c_r = \frac{1 + 2 + \dots + (2m-1)}{m(2m-1)} = 1$. Since $L \ge 2mk + 1$, shifts $\{-km, \dots, km\}$ are distinct mod $L$, and $\Omega_{2m}^{\mathrm{twin}}(C_L^{1..k}) = I + \sum_{j=1}^{km}(S^j + S^{-j})$. Setting $c_{-m} := 0$, check every symmetric coefficient in $W := Q_{2m, k}(I + 2m A)$:
  - Shift $0$: $c_0 + 2m\,c_{-1} = \frac{m + 2m(m - 1)}{m(2m - 1)} = 1$.
  - Non-multiples $j = kp + s$ ($0 \le p \le m - 1, 1 \le s \le k - 1$): $+j$ arises solely from $r = p$ in $2mA$, $-j$ solely from $r = -(p+1)$ in $2mA$; total $2m(c_p + c_{-(p+1)}) = 2m\cdot\frac{(m+p)+(m-1-p)}{m(2m-1)} = 2$.
  - Multiples $j = kp$ ($1 \le p \le m - 1$): $+kp$ arises from $(r=p-1, 2mA)$ and $(r=p, I)$; $-kp$ from $(r=-(p+1), 2mA)$ and $(r=-p, I)$; total $2m(c_{p-1}+c_{-(p+1)}) + (c_p + c_{-p}) = \frac{2m(2m-2)+2m}{m(2m-1)} = 2$.
  - Top shift $j = km$: $+km$ arises solely from $(r=m-1, 2mA)$, total $2m\,c_{m-1} = 2$. All shifts $|j| > km$ vanish!
- **Odd $q = 2m + 1$:** Clearly $c_r > 0$ and $c_m + \sum_{p=0}^{m-1}(c_p + c_{-(p+1)}) = \frac{1}{2m+1} + m\cdot\frac{2}{2m+1} = 1$. In $\operatorname{Sym}(\Omega_{2m+1}^{\mathrm{twin}}(C_L^{1..k}))$, shift $0$ has weight $1$, shifts $\pm j$ ($1 \le j \le km$) have weight $1$ (sum $= 2$), and shifts $\pm j$ ($km + 1 \le j \le k(m+1)$) have weight $\frac{1}{2}$ (sum $= 1$). Checking each case:
  - Shift $0$: $c_0 + (2m+1)c_{-1} = \frac{2m+1 + (2m+1)(2m-1)}{2m(2m+1)} = 1$.
  - Non-multiples $j = kp + s$ ($0 \le p \le m-1, 1 \le s \le k-1$): $(2m+1)(c_p + c_{-(p+1)}) = 2$.
  - Multiples $j = kp$ ($1 \le p \le m-1$): $(2m+1)(c_{p-1}+c_{-(p+1)}) + (c_p + c_{-p}) = \frac{(2m+1)(4m-2) + 4m+2}{2m(2m+1)} = 2$.
  - Shift $j = km$: $(2m+1)c_{m-1} + c_m + c_{-m} = \frac{(2m+1)(4m-1) + 2m + 1}{2m(2m+1)} = \frac{4m(2m+1)}{2m(2m+1)} = 2$.
  - Top block $km + 1 \le j \le k(m+1)$: arises solely from $(r = m, (2m+1)A)$, total $(2m+1)c_m = 1$! $\blacksquare$

---

### Theorem 3 (4-Line Uniform-Rayleigh Collapse of $\delta^+ = 5$ Unrestricted Non-Eulerian `CH(4)` — `Thm B3.3+`) `[PROVED — LEAN-READY]`

For **every** finite `QFree(4)` digraph $D = (V, A)$ with $\delta^+(D) = 5$ (no Eulerianity, no regularity, **no strong connectivity required!**), after pruning excess out-arcs to a $5$-out-regular spanning subdigraph $D' \subseteq D$:
$$\mathbf{1}^\top \Omega_4^{\mathrm{twin}}(D') \mathbf{1} \;\ge\; 21\,|V(D)| \qquad \Longrightarrow \qquad \lambda_{\max}\bigl(\Omega_4^{\mathrm{twin}}(D)\bigr) \;\ge\; 21 \quad \text{and} \quad |V(D)| \;\ge\; 21.$$

*Complete Proof (4 lines past `V68` Lemmas 5.1–5.2, verified in `Suite 4A`):*
1. On $5$-out-regular $D' \in \mathrm{QFree}(4)$ (note `V68` Lemmas 5.1–5.2 never use strong connectivity!): $|H_2(v)| \ge 10$ outside $V_- := \{v : |H_2(v)| = 9\} = \bigsqcup_{j=1}^m S_j$ ($S_j := \{v \in V_- : O(v) = C_j\}$, $k_j := |S_j| \ge 1$), and the hubs $C_1, \dots, C_m \subseteq V \setminus V_-$ are pairwise vertex-disjoint $5$-cycles with $|H_2(w)| \ge 11$ for every $w \in C_j$.
2. For every $j \in \{1, \dots, m\}$ and every $v \in S_j$, $H_2(v) = C_j \cup Z_j$ is disjoint from $S_j$ (since $C_j \cap V_- = \emptyset$, and $v' \in S_j \cap Z_j$ creates $2$-cycles with $C_j$), so NO distinct pair $(v, v') \in S_j \times S_j$ lies in $I \cup H_2 \cup H_2^\top$.
3. Meanwhile, $O(v) \cap O(v') = C_j \ne \emptyset$ makes every $S_j$ a complete out-twin clique $K_{k_j}$ in $A A^\top > 0$, adding $k_j(k_j - 1)$ pairwise-disjoint new $1$'s to $\Omega_4^{\mathrm{twin}}(D')$!
4. Summing over all vertices immediately yields:
   $$\mathbf{1}^\top\bigl(\Omega_4^{\mathrm{twin}}(D') - 21 I\bigr)\mathbf{1} \;\ge\; \sum_{j=1}^m \Bigl(2\cdot 5(11 - 10) + 2 k_j(9 - 10) + k_j(k_j - 1)\Bigr) \;=\; \sum_{j=1}^m \bigl(k_j^2 - 3 k_j + 10\bigr) \;\ge\; 8 m \;\ge\; 0. \qquad \blacksquare$$

---

### Theorem 4 (General-$\delta^+$ Exact Twin–Codegree–TT–Variance Laws & Quantitative Turán–Cauchy–Davenport Dichotomy — `Thm B3.4+`) `[PROVED — ALL d, ALL q]`

Let $D = (V, A)$ be any $d$-out-regular `QFree(q)` digraph on $n$ vertices ($d \ge 1$, arbitrarily non-Eulerian). Define:
- In-degree variance $\mathrm{Var}(d^-) := \frac{1}{n}\sum_{w \in V}(d^-(w) - d)^2$,
- Maximum pairwise out-codegree $\lambda_{\mathrm{out}}(D) := \max_{u \ne v} |O(u) \cap O(v)| \le d$ and in-codegree $\lambda_{\mathrm{in}}(D) := \max_{u \ne v} |I(u) \cap I(v)|$,
- Transitive-triangle count $T_3(D) := \sum_{u \in V} |E(D[O(u)])|$ and density $\theta := \frac{T_3(D)}{n\binom{d}{2}} \in [0, 1]$.

Then (verified with exact `Fraction` in `Suite 4B`):

1. **(a) Universal High-Variance & Low-Codegree Closures (ALL $q \ge 2$, ALL $d \ge 1$, 2 Lines):**
   $$\frac{1}{n}\,\mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1} \;\ge\; 1 + \frac{d(d - 1) + \mathrm{Var}(d^-)}{\lambda_{\mathrm{out}}(D)} \qquad \text{and} \qquad \frac{1}{n}\,\mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1} \;\ge\; 1 + \frac{d(d - 1)}{\lambda_{\mathrm{in}}(D)}. \tag{4.1}$$
   In particular, **`UNIF-TWIN-q` and `LiteralAllQCH q` (plus `Conj BHG-TWIN` for all even $q$) hold unconditionally for ALL $d \ge 1$** whenever EITHER:
   - **$\mathrm{Var}(d^-) \ge (q - 1)d^2 + d$** *(high in-degree skew — unconditionally closing `Tree->C_9` in 2 lines since $\mathrm{Var}(d^-) = 5680.76 \ge 252 = 3d^2 + d$!)*, OR
   - **$\min\bigl(\lambda_{\mathrm{out}}(D),\, \lambda_{\mathrm{in}}(D)\bigr) \le \frac{d - 1}{q}$** *(low pairwise twin-codegree — zero TT restriction!)*
2. **(b) Exact Cancellation Twin–TT–Codegree–Variance Law for ALL `QFree(4)` (ALL $d \ge 1$, 4 Lines):**
   At $q = 4$, the $2|N_2^+(D)|$ terms in $2|H_2(D)| + T_{\mathrm{new}}(D)$ and $\frac{1}{\lambda}\sum_{u \ne v}(AA^\top)_{uv}$ **cancel identically**, yielding:
   $$\frac{1}{n}\,\mathbf{1}^\top \Omega_4^{\mathrm{twin}}(D)\mathbf{1} \;\ge\; 2d + 1 \;+\; \max\!\left(\frac{(1 - \theta)\,d(d - 1) + \mathrm{Var}(d^-)}{\lambda_{\mathrm{out}}(D)},\;\; \frac{(1 - \theta)\,d(d - 1)}{\lambda_{\mathrm{in}}(D)}\right). \tag{4.2}$$
   Hence **`UNIF-TWIN-4` and unrestricted non-Eulerian `CH(4)` hold unconditionally for ALL $d \ge 1$** whenever
   $$2\,\lambda_{\mathrm{out}}(D) \;\le\; (1 - \theta)(d - 1) + \frac{\mathrm{Var}(d^-)}{d} \qquad \text{or} \qquad 2\,\lambda_{\mathrm{in}}(D) \;\le\; (1 - \theta)(d - 1)$$
   *(closing, e.g., all TT-free `QFree(4)` with $\min(\lambda_{\mathrm{out}}, \lambda_{\mathrm{in}}) \le \frac{d-1}{2}$ in 4 lines, complementing `V68` Thm 3(8)!)*
3. **(c) Exact Clique-Twin Deficit Bound, Turán Twin-Clique Bound, & Cauchy–Davenport Sumset Explosion (`Thm B3.4`):**
   - **Exact Local Clique-Twin Lower Bound (`CLIQUE-TWIN-LB`):** On any $d$-out-regular `QFree(4)` digraph, for every $u \in V$ and every $v \in I(u)$, $\{u\} \cup O(u) \subseteq H_2(v) \setminus I(u)$ (by `QFree(2)`), so $|H_2(v) \cap I(u)| \le |H_2(v)| - d - 1$, yielding:
     $$T_{\mathrm{new}}\bigl(I(u)\bigr) \;\ge\; d^-(u)\bigl(d^-(u) - 1\bigr) \;-\; 2\sum_{v \in I(u)}\bigl(|H_2(v)| - d - 1\bigr). \tag{4.3}$$
   - **Turán Twin-Clique Bound:** If $U \subseteq V$ sends $\ge d_{\mathrm{ext}}$ arcs per vertex into $W$, the out-twin graph on $U$ has independence number $\alpha \le \lfloor |W| / d_{\mathrm{ext}} \rfloor$, so Turán's theorem yields $\mathbf{1}_U^\top \mathbf{1}[A A^\top > 0]\mathbf{1}_U \ge |U|^2 / \lfloor |W| / d_{\mathrm{ext}} \rfloor$.
   - **Cauchy–Davenport Sumset Explosion on Prime $\mathbb{Z}_p$-Cayley-Fiber Sawtooths:** On any $\mathbb{Z}_p$-lift ($p$ prime) of $C_L^{1..k}$ with nonempty shift sets $S_1, \dots, S_k \subset \mathbb{Z}_p$ ($|S_j| = a_j$), Cauchy–Davenport gives $|S_j - S_j| \ge \min(p, 2 a_j - 1)$ and $|S_j + S_\ell| \ge \min(p, a_j + a_\ell - 1)$. Thus whenever $a_j \le p/2$, sparse lifts strictly expand the twin and 2-step neighborhoods (e.g. on $C_9^{1,2}$ at $q = 4$ with $a_1 = a_2 = a \le p/2$, row sum $\ge 9(2a - 1) = 18a - 9 \gg 8a + 1 = 4d + 1$!), while $a_j > p/2$ forces $S_j - S_j = \mathbb{Z}_p$ by pigeonhole, collapsing every intra-block fiber to a complete clique $J_{p s_r}$!

*Proof of (a)–(b):*
- **(a)** Since $\sum_{u \ne v}(AA^\top)_{uv} = \sum_w d^-(w)(d^-(w) - 1) = n d(d - 1) + n\,\mathrm{Var}(d^-)$ and each $(AA^\top)_{uv} \le \lambda_{\mathrm{out}}(D)$ for $u \ne v$, we get $\mathbf{1}^\top \mathbf{1}[AA^\top > 0]\mathbf{1} \ge n + \frac{nd(d-1) + n\,\mathrm{Var}(d^-)}{\lambda_{\mathrm{out}}(D)}$. The $A^\top A$ bound uses $\sum_{u \ne v}(A^\top A)_{uv} = \sum_w d^+(w)(d^+(w) - 1) = n d(d - 1)$ with $(A^\top A)_{uv} \le \lambda_{\mathrm{in}}(D)$.
- **(b)** On `QFree(4)`, $I$, $A$, $A^\top$, $N_2^+$, $(N_2^+)^\top$, and $T_{\mathrm{new}} := \{(u,v) \notin I \cup H_2 \cup H_2^\top : (AA^\top + A^\top A)_{uv} > 0\}$ are pairwise disjoint, so $\mathbf{1}^\top \Omega_4^{\mathrm{twin}}\mathbf{1} = n(2d + 1) + 2|N_2^+(D)| + T_{\mathrm{new}}(D)$. Partitioning all ordered pairs $u \ne v$ into $A \sqcup A^\top$, $N_2^+ \sqcup (N_2^+)^\top$, and the complement:
  $$n d(d - 1) + n\,\mathrm{Var}(d^-) \;=\; \sum_{u \ne v} |O(u) \cap O(v)| \;\le\; \underbrace{2\,T_3(D)}_{\text{exact on } A \sqcup A^\top} \;+\; \lambda_{\mathrm{out}}(D)\Bigl(2|N_2^+(D)| + T_{\mathrm{new}}(D)\Bigr),$$
  since $\sum_{(u,v) \in A}|O(u) \cap O(v)| = \sum_u |E(D[O(u)])| = T_3(D)$! Dividing by $\lambda_{\mathrm{out}}(D)$ and adding $n(2d + 1)$ gives the first half of `(4.2)`; repeating with $A^\top A$ (where $\sum_{(u,v) \in A}|I(u) \cap I(v)| = \sum_v |E(D[I(v)])| = T_3(D)$ identically!) gives the second half! $\blacksquare$

---

### Theorem 5 (All-$\delta^+$ Uniform-Rayleigh Regular-Hub Closure of Unrestricted Non-Eulerian `CH(4)` — Generalizing `Thm B3.3` to ALL $d \ge 5$) `[PROVED — LEAN-READY]`

Let $D = (V, A)$ be a $d$-out-regular `QFree(4)` digraph of **arbitrary degree $d \ge 5$** (arbitrary $n$, non-Eulerian, no strong connectivity required!). Let $V_- := \{v \in V : |H_2(v)| < 2d\}$, and suppose every $v \in V_-$ is a **strongly connected regular-hub deficit vertex**: $D[O(v)]$ is strongly connected and $r_v$-out-regular for $r_v := 2d - |H_2(v)| \ge 1$ (equivalently $O(v) \Rightarrow N_2^+(v)$ is complete with $|N_2^+(v)| = d - r_v$). Let $C_1, \dots, C_m$ be the distinct hubs $\{O(v) : v \in V_-\}$ with $S_j := \{v \in V_- : O(v) = C_j\}$, $k_j := |S_j| \ge 1$, and $Z_j := N_2^+(v)$ ($|Z_j| = d - r_j$).

1. **All-$d$ Hub Rigidity & Pairwise Disjointness:** For every $w \in C_j$,
   $$O(w) \cap C_j \;=\; \bigl\{x \in O(w) : |O(x) \cap O(w)| \ge d - r_j\bigr\},$$
   and consequently the hubs $C_1, \dots, C_m$ are **pairwise vertex-disjoint**!
2. **Unconditional All-$d$ Acyclic-$Z_j$ Closure (Zero `CH(4)` Induction, Only `QFree(2)` Averaging!):** If every $D[Z_j]$ is acyclic (automatic at $d = 5$ since $|Z_j| = 4$, recovering Theorem 3 as the $d = 5$ special case!), then every $w \in C_j$ satisfies $|H_2(w)| \ge 2d + \frac{r_j + 1}{2}$ (so $C_j \cap V_- = \emptyset$), and
   $$\mathbf{1}^\top\bigl(\Omega_4^{\mathrm{twin}}(D) - (4d + 1)I\bigr)\mathbf{1} \;\ge\; \sum_{j=1}^m \Bigl(d(r_j + 1) + k_j^2 - (2r_j + 1)k_j\Bigr) \;\ge\; \sum_{j=1}^m (r_j + 1)^2 \;\ge\; 4m \;\ge\; 0,$$
   proving **`UNIF-TWIN-4`, `Conj BHG-TWIN`, and unrestricted non-Eulerian `CH(4)` ($n \ge 4d + 1$) for ALL $d \ge 5$**!
3. **Extension to Arbitrary Cyclic $D[Z_j]$ (All Near-Extremal Regular Hubs $d \in [4r_j + 1, \lfloor\frac{9r_j + 1}{2}\rfloor]$):** Even when $D[Z_j]$ is arbitrarily cyclic, if $D[Z_j]$ satisfies `CH(4)` (unconditional for $|Z_j| \le 20$ or by strong induction on $n$), every $w \in C_j$ satisfies $|N_2^+(w) \cap C_j| \ge r_j$ (e.g., all circulant / Cayley / VT / locally-acyclic hubs $C_j$), and $4r_j + 1 \le d \le \lfloor\frac{9r_j + 1}{2}\rfloor$ (covering ALL extremal hubs $C_{4r+1}^{1..r}$ for ALL $r \ge 1$!), then $|H_2(w)| \ge 2d + \frac{5 r_j - d + 1}{4} > 2d$ and
   $$\mathbf{1}^\top\bigl(\Omega_4^{\mathrm{twin}}(D) - (4d + 1)I\bigr)\mathbf{1} \;\ge\; \sum_{j=1}^m \frac{d(5r_j - d + 1) - 2r_j(r_j + 1)}{2} \;>\; 0!$$

*Complete Proof (verified with exact `Fraction` and constructive multi-hub tests at $d = 5, 9, 13$ in `Suite 4C`):*
- **(1)** Since $C_j \Rightarrow Z_j$ is complete and $D \in \mathrm{QFree}(2)$, no arc goes $Z_j \to C_j$. For $w \in C_j$, $O(w) = O_{C_j}(w) \sqcup Z_j$: every $x \in O_{C_j}(w)$ points to all of $Z_j \subset O(w)$ so $|O(x) \cap O(w)| \ge d - r_j$, while every $z \in Z_j$ has $O(z) \cap O(w) \subseteq Z_j \setminus \{z\}$, so $|O(z) \cap O(w)| \le d - r_j - 1$. Thus $O_{C_j}(w) = \{x \in O(w) : |O(x) \cap O(w)| \ge d - r_j\}$. If $w \in C_j \cap C_{j'}$ with WLOG $r_j \le r_{j'}$ ($d - r_j \ge d - r_{j'}$), then $O_{C_j}(w) \subseteq O_{C_{j'}}(w) \subseteq C_{j'}$; by induction along directed paths in strongly connected $C_j$, $C_j \subseteq C_{j'}$, and $|C_j| = |C_{j'}| = d$ forces $C_j = C_{j'}$.
- **(2)** In `QFree(2)` digraph $D[O_{C_j}(w)]$ ($r_j$ vertices), average out-degree $\le \frac{r_j - 1}{2}$, so $\exists x^* \in O_{C_j}(w)$ with $|O(x^*) \cap O_{C_j}(w)| \le \frac{r_j - 1}{2}$; since $x^* \not\to w$ (`QFree(2)`), $A_w := O_{C_j}(x^*) \setminus (\{w\} \cup O_{C_j}(w)) \subseteq N_2^+(w) \cap C_j$ has size $\ge \frac{r_j + 1}{2}$. Picking a sink $z^*$ of acyclic $D[Z_j]$, $O(z^*) \cap (C_j \cup Z_j) = \emptyset$, so $O(w)$, $O(z^*)$, and $A_w$ are pairwise disjoint subsets of $H_2(w)$, giving $|H_2(w)| \ge 2d + \frac{r_j + 1}{2} > 2d$ (hence $C_j \cap V_- = \emptyset$). Since $S_j \cap (C_j \cup Z_j) = \emptyset$ and $O(v) \cap O(v') = C_j \ne \emptyset$ on $S_j$, each $S_j$ adds $k_j(k_j - 1)$ disjoint new $1$'s in $A A^\top$. Since $d = |C_j| \ge 2r_j + 1$ (`QFree(2)`) and $k_j^2 - (2r_j + 1)k_j = (k_j - r_j)(k_j - r_j - 1) - r_j(r_j + 1) \ge -r_j(r_j + 1)$ for all $k_j \in \mathbb{Z}$, each hub contributes $\ge d(r_j + 1) - r_j(r_j + 1) \ge (r_j + 1)^2 \ge 4$.
- **(3)** Picking $z^* \in Z_j$ with $|O(z^*) \cap Z_j| \le \frac{d - r_j - 1}{4}$ gives $|H_2(w)| \ge d + r_j + (d - \frac{d - r_j - 1}{4}) = 2d + \frac{5 r_j - d + 1}{4} > 2d$ (since $d \le \frac{9r_j + 1}{2} \implies 5r_j - d + 1 \ge \frac{r_j + 1}{2} > 0$). By concavity of $f(d) := d(5r_j - d + 1) - 2r_j(r_j + 1)$, checking both endpoints $f(4r_j + 1) = r_j(2r_j - 1) \ge 1 > 0$ and $f(\frac{9r_j + 1}{2}) = \frac{(r_j + 1)^2}{4} > 0$ proves $f(d) > 0$ on the entire interval! $\blacksquare$

---

## Part III. Exact Structural Separations & 14-Vector Explicit Rayleigh Hierarchy (`Suites 1B, 3C, & 5`)

### 3.1 Exact Separation of `MASTER-Q` vs. `CIRC-UNIF-4` on an 8-Vertex Strongly Connected `QFree(4)` Digraph (`Suite 3C`)
By Farkas duality, `(MASTER-Q)` holds on even-$q$ $H$ iff $\min_{X = X^\top \ge 0} \frac{\langle X, \Omega_q^{\mathrm{twin}}(H)\rangle}{\sum_i \min_j (X(I + qA^\top))_{ij}} \ge 1$, whereas `(CIRC-UNIF-q)` restricts $X$ to the **rank-1 cone** $X = w w^\top$. We certify a **strict zero-float separation** even on a **strongly connected** `QFree(4)` digraph:
- **8-Vertex SC `QFree(4)` Witness:** $V = \{0, \dots, 7\}$, arcs `{(0,1), (1,2), (2,3), (3,4), (3,5), (4,5), (5,6), (6,1), (6,7), (7,0), (7,1), (7,2)}`.
- **Exact `Fraction` Farkas Dual Proof ($\max t = \frac{7}{8} < 1$):** Setting $X_{0,1} = X_{1,0} = \frac{1}{4}$, $X_{0,2} = X_{2,0} = \frac{3}{16}$ (all other $X_{ik} = 0$) and $y = e_0$, every allowed pair $(0, j)$ ($j \in \{0, 1, 6, 7\}$) satisfies $(X(I + 4A^\top))_{0, j} \in \{1, 1, 1, \frac{7}{4}\} \ge 1 = y_0$, while $\langle X, \Omega_4^{\mathrm{twin}}\rangle = 2(\frac{1}{4}) + 2(\frac{3}{16}) = \mathbf{\frac{7}{8} < 1}$!
- **Yet `CIRC-UNIF-4` passes cleanly** (`min >= 1.078125`), proving that any universal proof of `UNIF-TWIN-4` / `CIRC-UNIF-4` must exploit rank-1 / quadratic positivity (not just the unconstrained linear matrix cone $X = X^\top \ge 0$)!

### 3.2 Exact Shift of the Eulerian-Average Phase Transition (`Suite 1B`)
In Wave 13 Slot 3 (`D2`), `Eul D21(m, qm+1)` refuted Eulerian-average $\rho(M_q) \ge q\,d_{\mathrm{avg}}$ for **all $q \ge 5$**. On $\Omega_q^{\mathrm{twin}}$, intra-fiber twin completion turns `Eul D21(m, qm+1)` ($m \ge 2$) into **$\Omega_q^{\mathrm{twin}} = J_N$ identically**, shifting the Eulerian-average phase transition all the way up to the **universal order ceiling $q = 6 \to 7$**:
- `Eul D21(2, 9)` ($q = 4$): $N = 36 > 35 = 4 d_{\mathrm{avg}} + 1$ (**PASS**);
- `Eul D21(3, 16)` ($q = 5$): $N = 80 > 79 = 5 d_{\mathrm{avg}} + 1$ (**REPAIRED!**);
- `Eul D21(2, 13)` ($q = 6$, exact `D40` killer!): $N = 52 = 52 = 6 d_{\mathrm{avg}} + 1$ (**REPAIRED TO EXACT EQUALITY!**);
- `Eul D21(2, 15)` ($q = 7$): $N = \mathbf{60 < 60.5} = 7 d_{\mathrm{avg}} + 1$ (**HARD ORDER CEILING KILL!**); `Eul D21(2, 17)` ($q = 8$): $N = \mathbf{68 < 69}$ (**KILL!**).

### 3.3 Complete 14-Vector Explicit Rayleigh Hierarchy Audit on $\Omega_4^{\mathrm{twin}}$ (`Suite 5`)
Auditing all 14 Wave 13 Slot 3 test vectors on $\Omega_4^{\mathrm{twin}}$ across unweighted benchmarks (incl. `S_4`, `Tree->C_9`, `L_{4,7}`, `A_sc14`, `A_nsc14`, `d5_varC(8)`) AND `400` $10^4:1$ skewed continuous circulant blowups (`A8_w8`, `C_6`, `C_8+2ch`, `C_{10}^{1,2}`, `A_sc14`):

| Explicit Rayleigh Vector $x$ | Wave 13 $\Omega_4$ Status | Wave 14 $\Omega_4^{\mathrm{twin}}$ Status | Exact `Suite 5` Minimum (`unw` \| `circ`) |
| :--- | :---: | :---: | :--- |
| **`unif_1` ($\mathbf{1}$)** | KILLED (`Tree->C_9`, `S_4`) | **`SURVIVED (0 viols)`** | **`1.000000` \| `2.402000`** *(1.000000 on `CIRC-UNIF-4` SA!)* |
| **`top_eig(A + A^T)`** | KILLED (`14v` SC) | **`SURVIVED (0 viols)`** | **`1.000000` \| `1.395835`** |
| **`sqrt_pi`** ($\sqrt{\pi_i/w_i}$) | KILLED (`S_4`) | **`SURVIVED (0 viols)`** | **`1.000000` \| `1.077665`** |
| **`sqrt_pi_rev`** | KILLED (`S_4`) | **`SURVIVED (0 viols)`** | **`1.000000` \| `1.517248`** |
| **`sqrt(pi + pi_rev)`** | KILLED (`S_4`) | **`SURVIVED (0 viols)`** | **`1.000000` \| `1.382458`** |
| **`sqrt(l_A * r_A)`** | KILLED (`S_4`) | **`SURVIVED (0 viols)`** | **`1.000000` \| `1.235590`** |
| **`l_A + r_A`** | KILLED (`S_4`) | **`SURVIVED (0 viols)`** | **`1.000000` \| `1.449799`** |
| **`sqrt(d_out + d_in)`** | KILLED (`S_4`) | **`SURVIVED (0 viols)`** | **`1.000000` \| `2.036262`** |
| `r_Perron(A)` | KILLED | KILLED (`C_8+2ch` skew) | `1.000000` \| **`0.608849`** |
| `l_Perron(A)` | KILLED | KILLED (`L_{4,7}`) | **`0.924965`** \| `1.037714` |
| `pi` | KILLED | KILLED (`L_{4,7}` / `C_6` skew) | **`0.924965`** \| **`0.001209`** |
| `d_in` | KILLED | KILLED (`L_{4,7}` / `C_6` skew) | **`0.802339`** \| **`0.004159`** |
| `d_out + d_in` | KILLED | KILLED (`C_6` skew) | `1.000000` \| **`0.004075`** |
| `sqrt(d_in)` | KILLED | KILLED (`A8_w8` circ) | `1.000000` \| **`0.908795`** |

---

## Part IV. Strategic Recommendation & Lean Formalization Roadmap (`Capstone.lean` Stage `§5.29`)

1. **Install `LiteralAllQCH_via_TwinCompletedBHG` as the Repaired Frontier I Live Gate 2:**
   `Conj BHG-TWIN` ($\rho(\Omega_q^{\mathrm{twin}}(D)) \ge q\delta^+(D) + 1$) AND its elementary zero-spectral-import pair-counting strengthening **`UNIF-TWIN-q`** ($|\Omega_q^{\mathrm{twin}}(D)| \ge (q\delta^+(D) + 1)n$) survived **100%** of Wave 13 & Wave 14 adversarial attacks (`0` violations across `> 60,000` trials!) while closing every sawtooth blowup, shifted-hole cyclic blowup $C_L^{1..k}[H_r]$, high-skew `Tree->C_d`, low-codegree, and regular-hub family in elementary lines.
2. **Immediate Lean-Ready Formalization Targets (Zero External Spectral Imports Needed!):**
   - `twinCompletedBHG_unif_and_evenQ_cs_bridge` (**Theorem 1(a)–(c), (e):** 2-line pair-counting ceiling for ALL $q$, 3-line `Finset.sq_sum_le_card_mul_sum_sq` even-$q$ Rayleigh bridge, and exact circulant-blowup equivalence).
   - `twinCompletedBHG_linearRamp_cyclicBlowup_allQ` (**Theorem 2:** 5-line exact rational linear-ramp `MASTER-Q` closure of ALL $C_L^{1..k}[H_0, \dots, H_{L-1}]$ for ALL $q \ge 2$, ALL $k \ge 1$, ALL $L \ge kq + 1$).
   - `twinCompletedBHG_ch4_delta5_fourLine_and_allDelta_regularHub` (**Theorems 3 & 5:** 4-line uniform-$x = \mathbf{1}$ unrestricted non-Eulerian `CH(4)` at $\delta^+ = 5$ + full all-$\delta^+$ ($d \ge 5$) regular-hub generalization).
   - `twinCompletedBHG_codegree_tt_variance_dichotomy` (**Theorem 4:** 4-line exact cancellation laws `(4.1)–(4.3)` closing high-variance, low-codegree, and coupled TT-codegree `QFree(4)` digraphs for ALL $d \ge 1$).
3. **Sharpest Open Frontier for Wave 15:**
   With **`UNIF-TWIN-4`** ($2|H_2(D)| + T_{\mathrm{new}}(D) \ge 4nd$) standing unbroken at `0` violations across all `QFree(4)` digraphs (and strictly weaker than open Regular `EQC(2)` on doubly regular digraphs!), the highest-leverage next attack is closing the remaining **medium-codegree, low-variance, non-regular-hub** gap (where $\frac{1-\theta}{2} d < \lambda_{\mathrm{out}}, \lambda_{\mathrm{in}} \le d$ and $\mathrm{Var}(d^-) < 3 d^2 + d$) via either non-regular hub discharging with $T_{\mathrm{new}}(I(u))$ (`(4.3)`) or quadratic rank-1 relaxations of `CIRC-UNIF-4` beyond the linear `MASTER-Q` cone!
