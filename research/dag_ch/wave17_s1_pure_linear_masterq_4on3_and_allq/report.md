# Wave 17 Slot 1 (`W17-S1`) — Pure-Linear `LiteralCH3` `Conj MASTER-Q-4on3` & All-$q$ Pure-Linear `Conj MASTER-Q-(q+1)-on-q` Closure Strike

> **Role:** Wave 17 Slot 1 (`Gemini Neon (XHigh)`) — Pure-Linear `MASTER-Q-4on3` & All-$q$ `MASTER-Q-(q+1)-on-q` Closure Strike  
> **Anchors:** [cycle5_carbon_masterq4on3_dnn_and_global_ch4/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle5_carbon_masterq4on3_dnn_and_global_ch4/report.md) (`§1`, `Thms C5-A1.1 & C5-A1.2`, `§4` `W17-A1`), [wave16_s3_ch3_master_q_4on3_linear_strike/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s3_ch3_master_q_4on3_linear_strike/report.md) (`Thms 3.1.1–3.1.7`, `EXACT-KERNEL-DUAL`, `(EXACT-DROP-COST-LAW)`).  
> **Standalone Deterministic Verifier:** [verify_s1_pure_linear_masterq.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s1_pure_linear_masterq_4on3_and_allq/verify_s1_pure_linear_masterq.py) — zero external I/O, `np.seterr(all="raise")`, exact `fractions.Fraction` + sparse `HiGHS` LP, verified via `python -u -B -W error` (**`EXIT=0`, `0` warnings, `4.77s` runtime**, zero `__pycache__/`).  
> **Remote Compute Hygiene:** Exhaustive $m \le 7$ census (`16,189` graphs $\times$ 4 kernels) + `69,819` surgical SA LPs (`Test 1A`) + `39,196` all-$q$ zoo & SA LPs (`Test 1B`) executed on Google Colab 8-CPU High-RAM (`-s wave17-s1-mq`), cleanly terminated via `colab stop -s wave17-s1-mq` (`Session terminated.`).

---

## 0. Executive Verdicts (Brutally Honest Summary)

| Mission / Target | Exact Verdict | Headline Certified Result & Honest Boundary |
| :--- | :---: | :--- |
| **Day-1 Kill-Test `Test 1A` (`B_1 + Q_4` & One-Sided $\Omega_4^+$ on `QFree(3)`)** | **100% SURVIVES (`0` VIOLATIONS)** | **`0 / 86,008` LPs below `1.000000`** (`16,189 / 16,189` **100% exhaustive** non-isomorphic `QFree(3)` ($\delta^+ \ge 1$) on $m \le 7$ + **`69,819`** surgical SA LPs on $8 \le m \le 24$ enforcing dense zeros in $\Omega_4^+$ & $|Q_4| \ge 4$ plus unrestricted-zero dense attacks): **ALL FOUR** of $c_{B_1 + Q_4}^*(\Omega_4^{\mathrm{twin}})$, $c_{B_1 + Q_4}^*(\Omega_4^-)$, $c_{B_1 + Q_4}^*(\Omega_4^+)$, and full one-sided $c_{\mathrm{MQ}, 4|3}^*(\Omega_4^+)$ survived **`100%` (`min = 1.00000000`)**! |
| **Day-1 Kill-Test `Test 1B` (All-$q$ Pure-Linear `Conj MASTER-Q-(q+1)-on-q`, $q \in \{4,5,6,7\}$)** | **100% SURVIVES (`0` VIOLATIONS)** | **`0 / 39,196` LPs below `1.000000`** (`101` structured adversarial graphs up to `30v` Tutte–Coxeter, `26v` $PG(2,3)$, `14v` Heawood, $F_q/F_q^\top$, $H_8/H_8^\top$, `A_kill13`, `GenK_{k,k}`, `TwinStarver`, `BranchPeel`, `MergedF_q`, `Unbal_C_{q+1}` + **`39,095`** 8-core zero-forced & unrestricted SA LPs up to $m = 32$) across **ALL THREE** of $\Omega_{q+1}^{\mathrm{twin}}$, $\Omega_{q+1}^+$, and $\Omega_{q+1}^-$ (`min = 1.00000000` for every $q \in \{4..7\}$)! Conversely, **bare** $\Omega_{q+1}^{\mathrm{bare}}$ is **killed analytically for ALL $q \ge 3$** on $C_{q+1}[I_2]$ at exact $\frac{2q^2+2}{q(2q+1)} < 1$! |
| **Target 1.1 (`Conj MASTER-Q-4on3` All-$n$ 2-Motif & Drop-Cost Closures)** | **5 NEW ALL-$n$ THEOREMS PROVED (EXACT $\mathbb{Q}$); SHARP FRONTIER ISOLATED** | Proved: **(1.1.A)** Exact 1-parameter $L_i(\theta_i)$ continuum + **Motif-B-free $G_6^*$ obstruction** (`B_1 = 917/918 < 1` despite ZERO Motif B, cured by exact denom-`219` `B_1 + Q_4 = 235/219 > 1`); **(1.1.B)** **6-line unconditional Weighted `CH(3)` on ALL bipartite digraphs** + 2-line Rank-1 closure of **ALL oriented complete bipartite $K_{a,b}$** (zero induction!); **(1.1.C)** **`TT-MAX-EULER-SUBGRAPH`** (varying-degree TT-rich supergraphs, generalizing `Thms 3.1.4 & 3.1.6`); **(1.1.D)** **`Q_4`-Separated Motif-A Closure** (out-closed & funnel); **(1.1.E)** **General Asymmetric Split-$W$ Drop-Cost Self-Healing inside $B_1$ on BARE $\Omega_4^{\mathrm{bare}}$** + exact all-$k$ formula $c_{B_1}^*(\mathrm{COMPL}(k)) = \frac{27k^2-68k+35}{3(9k^2-26k+15)} > 1$ ($k \ge 6$). *Honest remaining gap:* general non-Eulerian $\Omega_4^{\mathrm{twin}} \ne J_m$ with simultaneous Motif A chained into partially-dropped $Q_4$ (e.g., general $G_6^*$-like supergraphs). |
| **Target 1.2 (All-$q$ Pure-Linear `Conj MASTER-Q-(q+1)-on-q` Structural Closure Suite — ZERO PSD!)** | **7 ALL-$q$ THEOREMS PROVED (EXACT $\mathbb{Q}$); 2 SHARP BOUNDARIES ISOLATED** | Proved for **ALL $q \ge 2$**: **(1.2.1)** 3-line bridge `MASTER-Q-(q+1)-on-q => Weighted CH(q) ^ LiteralAllQCH q`; **(1.2.2)** Source-tolerant `EXACT-SUBST-LIFT` on one-sided $\Omega_{q+1}^+$ (even with sources $d_G^-(s) = 0$); **(1.2.3)** Exact all-$q$ bare refutation on $C_{q+1}[I_2]$ ($\frac{2q^2+2}{q(2q+1)} < 1$ vs $\frac{2q+2}{2q+1} > 1$, $\forall q \ge 3$); **(1.2.4)** Exact $C_{qd+1}^{1..d}$ closure ($Q = \frac{1}{qd+1} J_{qd+1}$ on $\Omega_{q+1}^{\mathrm{bare}} = J_{qd+1}$) + sparse all-$q$ cycle-cover $Q$; **(1.2.5)** **Exact closed-form varying-degree Eulerian $(q+1)$-partite / $r_{\mathrm{hi}}$-shortcut-free theorem** (in-twin only!), WITH **honest exact `373/384 < 1` boundary** killing uniform walk polynomials on `EulVar1(q=4)` (3-path shortcut parallel to 1-arc); **(1.2.6–1.2.7)** Exact Bare-$\Omega_{q+1}$ BFS Shell Identity + **Uniform-Ball Theorem** ($\frac{5}{4}$ at $q=2$ unconditional, $\frac{10}{9}$ at $q=3$, **BRAND NEW $\frac{65}{64} > 1$ unconditional all-$n$ `QFree(5)` closure at $q=4$!**) + **All-$q$ Sink-SCC Theorem** ($c_{\mathrm{MQ}}^{\mathrm{bare}} \ge c_q^{\mathrm{alt}} > 1$ for all acyclic-ball / Ferrers-DAG `QFree(q+1)` $\forall q \ge 2$) + Case-3 $\theta^* \le C_r/q$ rescue ($\ge 1 + \frac{1}{q}$). *Honest open lemma:* Case-3 strongly-connected cross-shell `QFree(q+1)` balls with $\theta^* > C_r/q$ for $q \ge 5$. |

---

## 1. Day-1 Falsifiable Kill-Tests (`Test 1A` & `Test 1B` — 125,204 Total Remote LPs, `0` Violations)

### 1.1 `Test 1A`: 100% Exhaustive $m \le 7$ Census (`16,189` Graphs) + `69,819` Surgical SA LPs ($8 \le m \le 24$)

On the 8-core Colab High-RAM VM (`-s wave17-s1-mq`), we enumerated **100% of all `16,189` non-isomorphic `QFree(3)` ($\delta^+ \ge 1$) digraphs on $m \le 7$** ($m=4: 1$, $m=5: 9$, $m=6: 265$, $m=7: 15{,}914$, matching Wave 16 S3 exactly) and evaluated **all four** restricted/one-sided kernels `B1_Q4 (twin)`, `B1_Q4 (in_twin)`, `B1_Q4 (out_twin)`, and `full (out_twin)`, followed by two rounds of multi-core simulated annealing (`15,611` LPs in Round 1 + `54,208` actual LPs in Round 2 = **`69,819` SA LPs** across $8 \le m \le 24$):

| Sweep Component | Graph Scope | Actual LPs | `B1_Q4 (twin)` Min (`Viols`) | `B1_Q4 (in_twin)` Min (`Viols`) | `B1_Q4 (out_twin)` Min (`Viols`) | `full (out_twin)` Min (`Viols`) |
| :--- | :--- |---:|---:|---:|---:|---:|
| **Exhaustive $m \le 7$ Census** | All `16,189` non-iso `QFree(3)` ($\delta^+ \ge 1$) | `16,189` ($\times 4$) | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** |
| **SA Round 1 ($8 \le m \le 24$)** | `B1_Q4` ZF + Free & `out_twin` ZF | `15,611` | **`1.000000` (`0`)** | — | — | **`1.045455` (`0`)** |
| **SA Round 2 — `b1q4_tw_zf`** | $10 \le m \le 24$, $\text{zeros}(\Omega_4^+) \ge 2m, |Q_4| \ge 4$ | `13,472` | **`1.000000` (`0`)** | — | — | — |
| **SA Round 2 — `out_zf`** | $10 \le m \le 24$, $\text{zeros}(\Omega_4^+) \ge 2m, |Q_4| \ge 4$ | `13,472` | — | — | — | **`1.000000` (`0`)** |
| **SA Round 2 — `b1q4_tw_free`** | $8 \le m \le 24$, dense $|Q_4| \ge 4$ (unrestricted zeros) | `14,432` | **`1.000000` (`0`)** | — | — | — |
| **SA Round 2 — `b1q4_in_free` / `out_free`** | $8 \le m \le 24$, dense $|Q_4| \ge 4$ | `12,832` | — | **`1.000000` (`0`)** | **`1.000000` (`0`)** | — |
| **TOTAL `Test 1A`** | **$4 \le m \le 24$** | **`86,008`** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** |

**Key Decision-Tree Trigger (`Branch A` Activated):** Even restricting row $i$'s primal support strictly to $K_{B_1 + Q_4}(i) := \bigl(B_1(i) \cup Q_4(i)\bigr) \cap K(i)$ — and **even on one-sided $\Omega_4^+$ alone** (where $I(i)$ is not even guaranteed to lie in $K^+(i)$!) — survived **`100%` (`0 / 86,008` violations)**! (Locally re-certified on all `275` graphs $m \le 6$ + deterministic zero-forced SA on $8 \le m \le 16$ in `Suite 1`.)

### 1.2 `Test 1B`: Brutal All-$q$ Kill-Test on Pure-Linear `Conj MASTER-Q-(q+1)-on-q` ($q \in \{4, 5, 6, 7\}$, $m \le 32$)

For $q \in \{4, 5, 6, 7\}$ ($p = q + 1$, $r_{\mathrm{hi}} = \lceil \frac{q+1}{2} \rceil$, $r_{\mathrm{lo}} = \lfloor \frac{q+1}{2} \rfloor$), we tested **all three** twin operators $\operatorname{Sym}(\Omega_{q+1}^{\mathrm{twin}})$, $\operatorname{Sym}(\Omega_{q+1}^+)$, and $\operatorname{Sym}(\Omega_{q+1}^-)$ across `101` structured adversarial digraphs (up to `30v` Tutte–Coxeter girth-8 cage, `26v` $PG(2,3)$, `14v` Heawood, $F_q/F_q^\top$, $H_8/H_8^\top$, `A_kill13`, `GenK_{3,3}(q)`/`GenK_{4,4}(q)`, `TwinStarver`, `BranchPeel`, `MergedF_q`, `Unbal_C_{q+1}`, $C_{qd+1}^{1..d}$) plus **`39,095` 8-core SA LPs** ($q + 4 \le m \le 32$, combining zero-forced $\text{zeros}(\Omega_{q+1}) \ge 2m$ and unrestricted dense perturbations):

| $q$ | $p = q+1$ | Zoo Graphs | SA LPs (R1 + R2) | `twin` Min (`Viols`) | `out_twin` Min (`Viols`) | `in_twin` Min (`Viols`) | `bare` Zoo Min (`C_{q+1}[I_2]`) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `4` | `5` | `29` | `9,747` (`2,001 + 7,746`) | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | `0.944444` (`17/18 < 1`) |
| `5` | `6` | `26` | `9,995` (`1,892 + 8,103`) | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | `0.945455` (`52/55 < 1`) |
| `6` | `7` | `24` | `9,731` (`1,706 + 8,025`) | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | `0.948718` (`37/39 < 1`) |
| `7` | `8` | `22` | `9,622` (`1,612 + 8,010`) | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | `0.952381` (`20/21 < 1`) |
| **Sum** | — | **`101`** | **`39,095`** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`< 1` for ALL $q \ge 3$!** |

Notable structured values (`Suite 3`): at $q = 4$, `H_8`, `H_8^T`, `A_kill13`, and `BranchPeel(4, d=4)` all hit the exact alternating-path floor **`69/64 = 1.078125`**; `F_4` hits `1.040039`, `Heawood_14v` hits `2.054839` (`1.980554` out-twin), `TutteCoxeter_30v` hits `1.767221` (`1.729590` out-twin), and at $q = 7$, `F_7 = 65/64 = 1.015625`, `BranchPeel(7, d=4) = 1.031237` (exact $c_7^{\mathrm{alt}}$), `TutteCoxeter_30v = 1.918321`.

**Key Decision-Tree Trigger (`Branch B` Activated):** Pure-linear `Conj MASTER-Q-(q+1)-on-q` survived **`100%` (`0 / 39,196` LPs)** for all $q \in \{4, 5, 6, 7\}$ even on one-sided $\Omega_{q+1}^+$, activating our full all-$q$ structural closure suite (`§3`)!

---

## 2. Target 1.1 — 2-Motif `(E1)–(E4) + (EXACT-DROP-COST-LAW)` All-$n$ Closure Suite for `Conj MASTER-Q-4on3`

Recall the Farkas dual for `Conj MASTER-Q-4on3` on any $H = ([m], E) \in \mathrm{QFree}(3)$ ($\delta^+(H) \ge 1$, assuming inductive Weighted `CH(3)` on proper induced subdigraphs): given $X = X^\top \ge 0$ with $y_i := \min_{j \in K(i)} \bigl(X_{ij} + 3\sum_{w \in O(j)} X_{iw}\bigr)$, we have the four local constraints:
- `(E1)_i`: $X_{ii} + 3\sum_{u \in O(i)} X_{iu} \ge y_i$;
- `(E2)_i`: $\sum_{u \in O(i)} X_{iu} + 3\sum_{w \in O(u_i^*) \setminus O(i)} X_{iw} \ge y_i$ ($u_i^* \in O(i)$ via Weighted `CH(3)` on $H[O(i)]$, $O(u_i^*) \setminus O(i) \subseteq N_2^+(i)$);
- `(E3)_i` ($I(i) \ne \emptyset$): $\sum_{v \in I(i)} X_{iv} + 3 X_{ii} + 3\sum_{k \in O(v_i^*) \setminus (\{i\} \cup I(i))} X_{ik} \ge y_i$ ($v_i^* \in I(i)$ via Weighted `CH(3)` on $H[I(i)]$);
- `(E4)_{i, j}` ($j \in K(i) \cap Q_4(i)$): $X_{ij} + 3\sum_{w \in O(j)} X_{iw} \ge y_i$.

### 2.1 Theorem 1.1.A — Exact 1-Parameter $L_i(\theta_i)$ Continuum & Motif-B-Free $G_6^*$ Obstruction to Pure $B_1$

> **Theorem 1.1.A (1-Parameter Exact-Diagonal Continuum $L_i(\theta_i)$ & Motif-B-Free $B_1$-Obstruction — `Suite 1.1`):**
> 1. For every $i \in V(H)$ with $I(i) \ne \emptyset$ and every $\theta_i \in [-\frac{1}{3}, \frac{1}{3}]$, define:
>    $$L_i(\theta_i) \;:=\; \left(\frac{1}{2} - \frac{3}{2}\theta_i\right)\text{(E1)}_i \;+\; \left(\frac{1}{3} + \theta_i\right)\text{(E2)}_i \;+\; \left(\frac{1}{6} + \frac{1}{2}\theta_i\right)\text{(E3)}_i \;\ge\; y_i.$$
>    For **every** $\theta_i \in [-\frac{1}{3}, \frac{1}{3}]$, $L_i(\theta_i)$ has exact diagonal coefficient $X_{ii} \mapsto 1$, exact RHS $y_i$, incoming arc coefficient $v \to i \mapsto \frac{1}{6} + \frac{1}{2}\theta_i$, non-Motif-A outgoing arc coefficient $i \to u \mapsto \frac{11}{6} - \frac{7}{2}\theta_i$, Motif-A outgoing arc coefficient $i \to u \mapsto \frac{7}{3} - 2\theta_i$, $N_2^+(i) \mapsto 1 + 3\theta_i$, and $O(v_i^*) \setminus B_1(i) \mapsto \frac{1}{2} + \frac{3}{2}\theta_i$. In particular, at the endpoint $\theta_i = +\frac{1}{3}$ ($L_i(+\frac{1}{3}) = \frac{2}{3}\text{(E2)}_i + \frac{1}{3}\text{(E3)}_i$), **100% of Motif A is annihilated**: every Motif-A arc $i \to u$ receives $\frac{5}{3} + (\frac{1}{6} + \frac{1}{2}\theta_u) \le \frac{5}{3} + \frac{1}{3} = 2$.
> 2. **(Sharp Motif-B-Free $B_1$-Obstruction on $G_6^*$):** On $G_6^*$ (`[(0,4),(1,2),(2,0),(2,3),(2,4),(3,5),(4,3),(4,5),(5,1)]`), **Motif B is identically empty** ($O(v) \cap Q_4(i) = \emptyset$ for ALL $i \in [6]$ and ALL $v \in I(i)$!). Nevertheless, the exact `Fraction` dual $X = \frac{1}{1836} X_{\mathrm{int}}$ certifies $c_{B_1}^*(G_6^*) = \mathbf{\frac{917}{918} < 1}$. Thus **even with ZERO Motif B, no pure $B_1$-local combination of `(E1)–(E3)` can close all Motif-A `QFree(3)` digraphs** — `(E4)` on $Q_4(i)$ is strictly required to absorb the $N_2^+(i)$ spillover created when Motif-A vertices boost `(E2)`!
> 3. **(Exact Denominator-`219` `B_1 + Q_4` Certificate on $G_6^*$):** Supported strictly on $B_1(i) \cup Q_4(i)$ (using `(E4)_{1, 3} = \frac{42}{219}` and `(E4)_{3, 1} = \frac{69}{219}`), the explicit integer matrix
>    $$Q_{B_1 + Q_4}(G_6^*) \;=\; \frac{1}{219}\begin{pmatrix} 89 & 0 & 0 & 0 & 146 & 0 \\ 0 & 105 & 50 & 42 & 0 & 38 \\ 146 & 73 & 0 & 16 & 0 & 0 \\ 0 & 69 & 0 & 51 & 56 & 59 \\ 25 & 0 & 0 & 114 & 0 & 96 \\ 0 & 130 & 0 & 57 & 0 & 48 \end{pmatrix}$$
>    certifies $c_{B_1 + Q_4}^*(G_6^*; \Omega_4^{\mathrm{bare}}) = c_{B_1 + Q_4}^*(G_6^*; \Omega_4^{\mathrm{twin}}) = \mathbf{\frac{235}{219} > 1}$ with zero floats! $\blacksquare$

### 2.2 Theorem 1.1.B — 6-Line Unconditional Weighted `CH(3)` on ALL Bipartite Digraphs & Universal Closure of ALL Oriented Complete Bipartite $K_{a, b}$ (Zero Induction!)

> **Theorem 1.1.B (Unconditional Bipartite Weighted `CH(3)` & Complete-Bipartite `MASTER-Q-4on3` Closure — `Suite 2.1`):**
> 1. **(6-Line Unconditional Weighted `CH(3)` for ALL Bipartite Digraphs):** Let $H = (U \sqcup W, E)$ be **any** finite oriented bipartite graph (`QFree(2)`, hence `QFree(3)`). Then for every $w \in \Delta_{U \sqcup W}$, $\min_{x \in U \sqcup W} \bigl(w_x + 3(Aw)_x\bigr) \le 1$ (zero induction!).
> 2. **(2-Line $\Omega_s = J_m$ Rank-1 Collapse — ALL $q \ge 2$):** If $H \in \mathrm{QFree}(q)$ satisfies Weighted `CH(q)` and $\operatorname{Sym}(\Omega_{q+1}^{\mathrm{mode}}(H)) = J_m$, then picking $p \in \Delta_m$ with $p^\top(I_m + q A(H)) \le \mathbf{1}_m^\top$ via von Neumann minimax duality and setting $Q := \mathbf{1}_m p^\top$ satisfies $Q \ge 0$, $Q\mathbf{1}_m = \mathbf{1}_m$, and $Q(I_m + q A(H)) \le J_m$, proving $c_{\mathrm{MQ}, q+1|q}^*(H; \Omega_{q+1}^{\mathrm{mode}}) \ge 1$.
> 3. **(Unconditional Closure of ALL Orientations of Complete Bipartite $K_{a, b}$, $\delta^+ \ge 1$):** Every orientation $H$ of $K_{a, b}$ ($\delta^+(H) \ge 1$, including $K_{k, k}^{\mathrm{cyc}}$ and all arbitrary asymmetric 2-sided Motif-B orientations!) satisfies $\Omega_4^{\mathrm{twin}}(H) = J_{a+b}$ and hence **$c_{\mathrm{MQ}, 4|3}^*(H) \ge 1$ unconditionally**!

*Proof (8 lines total, 100% Lean-ready):*
1. Suppose for contradiction $w_x + 3(Aw)_x > 1$ for every $x \in U \sqcup W$, and set $s_U := \sum_{u \in U} w_u$, $s_W := \sum_{v \in W} w_v$ ($s_U + s_W = 1$), $M_U := \max_{u \in U} w_u = w_{u^*}$, $M_W := \max_{v \in W} w_v = w_{v^*}$. Since $w_{u^*} \le 1 < w_{u^*} + 3(Aw)_{u^*}$, $O(u^*) \ne \emptyset$. Picking any $v \in O(u^*) \subseteq W$, `QFree(2)` implies $v \not\to u^*$, so $(Aw)_v \le s_U - M_U$ and hence:
   $$1 \;<\; w_v + 3(Aw)_v \;\le\; M_W + 3(s_U - M_U) \;\Longrightarrow\; 3 M_U - M_W \;<\; 3 s_U - 1 \;=\; 2 s_U - s_W.$$
   Symmetrically, $3 M_W - M_U < 2 s_W - s_U$. Taking $3 \times \text{(first)} + \text{(second)}$ yields $8 M_U < 5 s_U - s_W$, and symmetrically $8 M_W < 5 s_W - s_U$. Now weight $w_x + 3(Aw)_x > 1$ by $w_x$ and sum over $x \in U \sqcup W$. Since $A_{uv} + A_{vu} \le 1$ on $U \times W$, $\sum_{u \in U} w_u (Aw)_u + \sum_{v \in W} w_v (Aw)_v \le s_U s_W$, giving:
   $$1 \;<\; \sum_{u \in U} w_u^2 + \sum_{v \in W} w_v^2 + 3 s_U s_W \;\le\; M_U s_U + M_W s_W + 3 s_U s_W \;<\; \frac{5(s_U^2 + s_W^2) - 2 s_U s_W}{8} + 3 s_U s_W \;=\; \frac{5 + 12 s_U s_W}{8} \;\le\; 1,$$
   using $s_U^2 + s_W^2 = 1 - 2 s_U s_W$ and AM–GM $s_U s_W \le \frac{1}{4}$, contradiction!
2. Immediate from $Q(I_m + qA) = \mathbf{1}_m (p^\top (I_m + qA)) \le \mathbf{1}_m \mathbf{1}_m^\top = J_m$.
3. In any orientation of $K_{a, b}$ ($\delta^+ \ge 1$), every $(u, w) \in U \times W$ is an arc; for any $u \ne u' \in U$ and any $w \in W$, the pair of arcs between $\{u, u'\}$ and $w$ places $(u, u')$ in $A A^\top \cup A^\top A \cup N_2^+ \cup N_2^- \subseteq \Omega_4^{\mathrm{twin}}$, and symmetrically on $W^2$. Thus $\Omega_4^{\mathrm{twin}}(H) = J_{a+b}$, and Parts (1)–(2) close $H$. $\blacksquare$

### 2.3 Theorem 1.1.C — Spanning-Eulerian TT-Maximal Subgraph Closure (`TT-MAX-EULER-SUBGRAPH`)

> **Theorem 1.1.C (`TT-MAX-EULER-SUBGRAPH` — Generalizing `Thms 3.1.4 & 3.1.6` to Varying-Degree TT-Rich Supergraphs — `Suite 2.2`):**  
> Let $H = ([m], E) \in \mathrm{QFree}(3)$ ($\delta^+(H) \ge 1$) contain **any** spanning Eulerian subdigraph $H_0 = ([m], E_0) \subseteq H$ (arbitrary varying degrees $d_0^+(i) = d_0^-(i) = d_i \ge 1$!) such that:
> 1. $(A_0 A_H) \odot A_H = 0$ (every arc of $H_0$ is forward-TT-free in $H$: $(i, k) \in E_0 \implies O_H(k) \cap O_H(i) = \emptyset$),
> 2. $(A_0^\top A_H) \odot Q_4(H) = 0$ (no Motif B from $H_0$ in-arcs), and
> 3. either $H_0$ is regular ($d_i \equiv d$) OR $(A_0^\top A_H) \odot A_0^\top = 0$ (no TT in $H$ ending on two $H_0$-arcs).
>
> Then $Q_{ik} := \frac{1}{2}\delta_{ik} + \frac{1}{3 d_i}(A_0)_{ik} + \frac{1}{6 d_i}(A_0)_{ki}$ satisfies $\operatorname{Sym}(Q(I_m + 3 A_H)) \le \Omega_4^{\mathrm{in-twin}}(H)$, proving $c_{\mathrm{MQ}, 4|3}^*(H; \Omega_4^{\mathrm{in-twin}}) \ge 1$ (even with $\Theta(n^3)$ transitive triangles & $\Theta(n^2)$ 4-cycles in $H$!).

*Proof (7 lines):* Clearly $Q \ge 0$, $Q\mathbf{1} = \mathbf{1}$, and $\operatorname{supp}(\operatorname{Sym}(QM)) \subseteq \Omega_4^{\mathrm{in-twin}}(H)$ ($M := I + 3 A_H$).
1. **Diagonal ($i = j$):** $(QM)_{ii} = \frac{1}{2} + 3 \sum_{k \in I_{H_0}(i)} \frac{1}{6 d_i} = 1$.
2. **Arc $(A_H)_{ij} = 1$:** In $(QM)_{ij}$, $k = i$ contributes $\frac{3}{2}$; $k \in O_{H_0}(i)$ cannot have $k \to_H j$ by Condition (1); $k \in I_{H_0}(i)$ cannot have $k \to_H j$ by Condition (1) applied to $(k, i) \in E_0$ ($j \in O_H(i) \implies j \notin O_H(k)$). Hence $(QM)_{ij} = \frac{3}{2} + \frac{1}{3 d_i}(A_0)_{ij}$. In $(QM)_{ji}$, $k = j$ is impossible (`QFree(2)`) and $k \in O_{H_0}(j)$ cannot have $k \to_H i$ (`QFree(3)`), so $(QM)_{ji} = \frac{1}{6 d_j}(A_0)_{ij} + \frac{1}{2 d_j}|I_{H_0}(j) \cap I_H(i)|$.
   - If $(A_0)_{ij} = 0$: $(QM)_{ij} = \frac{3}{2}$ and $|I_{H_0}(j) \cap I_H(i)| \le d_j \implies (QM)_{ji} \le \frac{1}{2} \implies \operatorname{Sym}(QM)_{ij} \le 1$.
   - If $(A_0)_{ij} = 1$: if $H_0$ is regular ($d_i = d_j = d$), $|I_{H_0}(j) \cap I_H(i)| \le d - 1$ (since $i \notin I_H(i)$) gives $\operatorname{Sym}(QM)_{ij} \le \frac{1}{2}(\frac{3}{2} + \frac{1}{3d} + \frac{1}{6d} + \frac{d-1}{2d}) = 1$; if $(A_0^\top A_H) \odot A_0^\top = 0$, then $|I_{H_0}(j) \cap I_H(i)| = 0$, giving $\operatorname{Sym}(QM)_{ij} = \frac{3}{4} + \frac{1}{6 d_i} + \frac{1}{12 d_j} \le 1$.
3. **Non-adjacent $(i, j)$:** $(QM)_{ij} = \frac{(A_0 A_H)_{ij}}{d_i} + \frac{(A_0^\top A_H)_{ij}}{2 d_i}$. If $(i, j) \in Q_4(H)$, Condition (2) kills $(A_0^\top A_H)_{ij} = (A_0^\top A_H)_{ji} = 0$, giving $\operatorname{Sym}(QM)_{ij} = \frac{1}{2}(\frac{(A_0 A_H)_{ij}}{d_i} + \frac{(A_0 A_H)_{ji}}{d_j}) \le 1$. If $(i, j) \notin Q_4(H)$, WLOG $(A_0 A_H)_{ji} = 0$, so $\operatorname{Sym}(QM)_{ij} = \frac{1}{2}(\frac{(A_0 A_H)_{ij}}{d_i} + \frac{(A_0^\top A_H)_{ij}}{2 d_i} + \frac{(A_0^\top A_H)_{ji}}{2 d_j}) \le \frac{1}{2}(1 + \frac{1}{2} + \frac{1}{2}) = 1$. $\blacksquare$

### 2.4 Theorem 1.1.D — All-$n$ `Q_4`-Separated Motif-A Closure via `(E1)+(E2)` Decoupling

> **Theorem 1.1.D (`Q_4`-Separated Motif-A Closure — `Suite 2.3`):**  
> Let $H \in \mathrm{QFree}(3)$ ($\delta^+(H) \ge 1$), partition $V(H) = V_{\mathrm{noQ4}} \sqcup V_{\mathrm{Q4}}$ where $V_{\mathrm{noQ4}} := \{i : Q_4(i) = \emptyset\}$, and assume every $i \in V_{\mathrm{Q4}}$ satisfies $O(v_i^*) \cap (O(i) \cup Q_4(i)) = \emptyset$ (while $V_{\mathrm{noQ4}}$ may have **arbitrary** transitive triangles / Motif A!). Then $c_{B_1}^*(H; \Omega_4^{\mathrm{in-twin}}) \ge 1$ whenever EITHER:
> 1. **(Out-Closed $V_{\mathrm{noQ4}}$):** $e(V_{\mathrm{noQ4}} \to V_{\mathrm{Q4}}) = 0$ (assigning $\frac{1}{2}\text{(E1)}_i + \frac{1}{2}\text{(E2)}_i$ on $V_{\mathrm{noQ4}}$ and $L_i(0)$ on $V_{\mathrm{Q4}}$); OR
> 2. **(Motif-A Funnel Feeding $V_{\mathrm{Q4}}$):** no $i \in V_{\mathrm{noQ4}}$ has $w \in N_2^+(i) \cap V_{\mathrm{Q4}}$ with $i \in O(v_w^*)$ (assigning $\frac{1}{3}\text{(E1)}_i + \frac{2}{3}\text{(E2)}_i$ on $V_{\mathrm{noQ4}}$ and $L_i(0)$ on $V_{\mathrm{Q4}}$ — the exact row-`0` mechanism of $G_6^*$!).

*Proof (5 lines):* On $V_{\mathrm{noQ4}}$, dropping `(E3)_i` completely eliminates all Motif A and all incoming-arc charges on $V_{\mathrm{noQ4}}$ while paying $\le \frac{1}{2} X_{ii} \le X_{ii}$ on diagonals. In Part (1), arcs inside $V_{\mathrm{noQ4}}$ get $2 + 0 = 2$; arcs $V_{\mathrm{Q4}} \to V_{\mathrm{noQ4}}$ get $\frac{11}{6} + 0 \le 2$; non-adjacent $(i, w)$ with $i \in V_{\mathrm{noQ4}}$ cannot lie in $Q_4(H)$, so $w \in N_2^+(i)$ receives $\frac{3}{2}$ from `(E2)_i` plus $\le \frac{1}{2}$ from `(E3)_w` ($\le 2$), and $i \in N_2^+(w)$ receives $1$ from `(E2)_w` plus $\le \frac{1}{2}$ from `(E3)_w` plus $0$ from $i$ ($\le \frac{3}{2}$). In Part (2), outgoing arcs from $i \in V_{\mathrm{noQ4}}$ receive $\frac{5}{3} + \frac{1}{6} = \frac{11}{6} \le 2$, incoming arcs receive $\frac{11}{6} + 0 \le 2$, and $w \in N_2^+(i)$ receives $2 + 0 = 2$ by hypothesis. $\blacksquare$

### 2.5 Theorem 1.1.E — All-$n$ General Split-$W$ Drop-Cost Self-Healing Theorem (on BARE $\Omega_4^{\mathrm{bare}}$!) & Exact All-$k$ `COMPL(k)` Closed Form

> **Theorem 1.1.E (General Asymmetric Split-$W$ Drop-Cost Self-Healing & Exact All-$k$ `COMPL(k)` Equality — `Suite 2.4`):**
> 1. **(All-$n$ General Asymmetric Split-$W$ Closure inside $B_1$ on BARE $\Omega_4^{\mathrm{bare}}$!):** Let $H = (U \sqcup W, E)$ be **any** bipartite `QFree(3)` digraph ($\delta^+(H) \ge 1$, **zero symmetry, arbitrary varying degrees, arbitrary non-Eulerian**) such that:
>    - every $w \in W$ has $d^-(w) = 1$ and $d^+(w) \ge 3$, AND
>    - every $u \ne u' \in U$ has $u \notin K(u')$ (equivalently $|O(u) \cap I(u')| \le d^+(u) - 1$, i.e., **100% of $Q_4(U)$ is dropped from $K(U)$** — the exact worst-case realization of `14/15`!).
>    Then the explicit $B_1$-supported row-stochastic matrix
>    $$Q_{w, u} \;:=\; \frac{1}{d^+(w)} A_{w, u} \quad (w \in W), \qquad Q_{u, u} \;:=\; \frac{2 d^+(u) - 1}{3 d^+(u) - 1},\quad Q_{u, w} \;:=\; \frac{1}{3 d^+(u) - 1} A_{u, w} \quad (u \in U)$$
>    satisfies **$\operatorname{Sym}\bigl(Q(I_m + 3 A(H))\bigr) \le \Omega_4^{\mathrm{bare}}(H) \le \Omega_4^+(H) \le \Omega_4^{\mathrm{twin}}(H)$**, proving $c_{B_1}^*(H; \Omega_4^{\mathrm{bare}}) \ge 1$ unconditionally!
> 2. **(Exact Closed-Form All-$k$ Solution on Symmetric `COMPL(k)`, $\forall k \ge 3$):** On the $k^2$-vertex Split-$W$ family $\mathrm{COMPL}(k)$, we have $c_{B_1}^*(\mathrm{COMPL}(3)) = \frac{28}{27}$, $c_{B_1}^*(\mathrm{COMPL}(4)) = c_{\mathrm{MQ}, 4|3}^* = \frac{13}{11}$, $c_{B_1}^*(\mathrm{COMPL}(5)) = c_{\mathrm{MQ}, 4|3}^* = \frac{37}{33}$, and for **ALL $k \ge 6$**, setting $a_U = \frac{6k^2 - 18k + 10}{9k^2 - 26k + 15}$, $b_U = 2 - 3 a_U$, $g_U = \frac{1 - a_U}{3(k-1)(k-2)}$, $a_W = g_W = 0$, $b_W = \frac{c}{k - 2}$ yields the exact all-$k$ closed-form value:
>    $$c_{B_1}^*\bigl(\mathrm{COMPL}(k)\bigr) \;=\; \frac{27 k^2 - 68 k + 35}{3\bigl(9 k^2 - 26 k + 15\bigr)} \;=\; 1 + \frac{10(k - 1)}{3(9 k^2 - 26 k + 15)} \;>\; 1 \qquad (\forall\, k \ge 6)!$$

*Proof of Part (1) (6 lines):* Clearly $Q \ge 0$, $Q\mathbf{1} = \mathbf{1}$, and $Q_{i, :}$ is supported strictly on $\{i\} \cup O(i)$ (so $\operatorname{supp}(\operatorname{Sym}(QM)) \subseteq I + A + A^\top + N_2^+ + N_2^- = \Omega_4^{\mathrm{bare}}(H)$ — zero twins used!).
- **Diagonals:** $(QM)_{u, u} = \frac{2d_u - 1}{3d_u - 1} \le \frac{2}{3} < 1$, $(QM)_{w, w} = 0$.
- **Arc $u \to w$ ($u \in U, w \in W$):** $(QM)_{u, w} = 3 Q_{u, u} + Q_{u, w} = \frac{6 d_u - 3 + 1}{3 d_u - 1} = 2$, $(QM)_{w, u} = 0$ (since $Q_{w, :}$ is supported on $O(w)$, disjoint from $I(u) \subseteq W$!), so $\operatorname{Sym}(QM)_{u, w} = 1$.
- **Arc $w \to u$ ($w \in W, u \in U$):** $(QM)_{w, u} = \frac{1}{d^+(w)} \le \frac{1}{3}$, $(QM)_{u, w} = 0$, so $\operatorname{Sym}(QM)_{w, u} \le \frac{1}{6} < 1$.
- **Pair $(u, u') \in U^2$ ($u \ne u'$):** By drop hypothesis, $|O(u) \cap I(u')| \le d^+(u) - 1$, so $(QM)_{u, u'} = \frac{3|O(u) \cap I(u')|}{3 d^+(u) - 1} \le \frac{3(d^+(u) - 1)}{3 d^+(u) - 1} < 1$ (and $= 0$ if $(u, u') \notin N_2^+$); symmetrizing gives $\le 1$.
- **Pair $(w, w') \in W^2$ ($w \ne w'$):** Since $d^-(w') = 1$, $|O(w) \cap I(w')| \le 1$, so $(QM)_{w, w'} = \frac{3|O(w) \cap I(w')|}{d^+(w)} \le \frac{3}{d^+(w)} \le 1$ (and $= 0$ if $(w, w') \notin N_2^+$); symmetrizing gives $\le 1$.
- **Non-adjacent $(u, w) \in U \times W$:** Both $(QM)_{u, w} = 0$ and $(QM)_{w, u} = 0$. $\blacksquare$

### 2.6 Brutally Honest Remaining Open Frontier for Unrestricted `Conj MASTER-Q-4on3`

While `B_1 + Q_4` survived **`86,008` LPs (`0` viols)** and `Thms 1.1.B–1.1.E` + Wave 16 `Thms 3.1.4–3.1.7` close all `QFree(4)`, all oriented $K_{a,b}$, all Eulerian TT-free, all `TT-MAX-EULER-SUBGRAPH`, all `Q_4`-separated Motif-A, all `Thm 3.1.5` non-Eulerian, all asymmetric Split-$W$ dropped-$Q_4$ realizations, and all iterated lexicographic substitutions thereof, **one exact structural regime remains open for a universal all-$n$ proof**: general non-Eulerian `QFree(3)` digraphs with $\Omega_4^{\mathrm{twin}} \ne J_m$ that simultaneously couple **chained Motif A into $Q_4$** (as in $G_6^*$, where `Thm 1.1.A(2)` proves `(E4)` is strictly required even at zero Motif B) with **partial $K(i) \cap Q_4(i)$ drops** (requiring simultaneous adaptive assignment of `(E1)–(E4)` weights across interacting $Q_4$-cycles).

---

## 3. Target 1.2 — All-$q$ Pure-Linear `Conj MASTER-Q-(q+1)-on-q` Structural Closure Suite (ZERO PSD!)

For every integer $q \ge 2$ and every finite $H = ([m], E) \in \mathrm{QFree}(q)$ ($\delta^+(H) \ge 1$), set $p := q + 1$, $r_{\mathrm{hi}} := \lceil \frac{q+1}{2} \rceil = \lfloor \frac{q+2}{2} \rfloor$, $r_{\mathrm{lo}} := \lfloor \frac{q+1}{2} \rfloor$ ($r_{\mathrm{hi}} + r_{\mathrm{lo}} = q + 1$), and
$$\Omega_{q+1}^{\mathrm{bare}}(H) := \mathbf{1}[I + H_{r_{\mathrm{hi}}} + H_{r_{\mathrm{lo}}}^\top > 0], \quad \Omega_{q+1}^+(H) := \mathbf{1}[\Omega_{q+1}^{\mathrm{bare}} + AA^\top > 0], \quad \Omega_{q+1}^-(H) := \mathbf{1}[\Omega_{q+1}^{\mathrm{bare}} + A^\top A > 0],$$
with $\Omega_{q+1}^{\mathrm{twin}} := \Omega_{q+1}^+ \vee \Omega_{q+1}^-$ and $c_{\mathrm{MQ}, q+1|q}^*(H; \Omega) := \max \{c : Q \ge 0,\; Q\mathbf{1}_m = c\mathbf{1}_m,\; \operatorname{Sym}(Q(I_m + q A(H))) \le \operatorname{Sym}(\Omega)\}$.

### 3.1 Theorem 1.2.1 — 3-Line All-$q$ Bridge (`MASTER-Q-(q+1)-on-q => Weighted CH(q) ∧ LiteralAllQCH q`)

> **Theorem 1.2.1 (3-Line Zero-PSD All-$q$ Bridge — $\forall q \ge 2$):**  
> If $H \in \mathrm{QFree}(q)$ ($\delta^+(H) \ge 1$) satisfies $c_{\mathrm{MQ}, q+1|q}^*(H; \Omega) \ge c \ge 1$ (for any $\Omega \in \{0, 1\}^{m \times m}$), then:
> 1. **(Weighted `CH(q)`):** For every $w \in \Delta_m$, $\min_{i \in [m]} \bigl(w_i + q (A(H) w)_i\bigr) \le \frac{1}{c} \le 1$.
> 2. **(`LiteralAllQCH q` on $H$ and ALL blowups):** $m \ge c(q \delta^+(H) + 1) \ge q \delta^+(H) + 1$ (and for $\delta^+(H) = 0$, $m \ge 1$ holds trivially).

*Proof (3 lines):* Since $\Omega \in \{0, 1\}^{m \times m}$, $\operatorname{Sym}(\Omega) \le J_m$ entrywise. For any $w \in \Delta_m$:
$$1 \;=\; w^\top J_m w \;\ge\; w^\top \operatorname{Sym}(\Omega) w \;\ge\; w^\top \operatorname{Sym}\bigl(Q(I_m + qA)\bigr) w \;=\; (Q^\top w)^\top (I_m + qA) w \;\ge\; \bigl(\mathbf{1}^\top Q^\top w\bigr) \min_i \bigl(w_i + q(Aw)_i\bigr) \;=\; c \min_i \bigl(w_i + q(Aw)_i\bigr),$$
using $Q \ge 0$, $w \ge 0$, and $\mathbf{1}^\top Q^\top w = (Q\mathbf{1})^\top w = c (\mathbf{1}^\top w) = c$. Uniform $w_i = 1/m$ gives $\frac{1 + q\delta^+(H)}{m} \le \frac{1}{c} \le 1$. $\blacksquare$

### 3.2 Theorem 1.2.2 — All-$q$ Source-Tolerant `EXACT-SUBST-LIFT` on One-Sided $\Omega_{q+1}^+$

> **Theorem 1.2.2 (All-$q$ Source-Tolerant Lexicographic Substitution Lift on $\Omega_{q+1}^+$ — `Suite 4.1`):**  
> Fix any $q \ge 2$. Let $G = ([k], E_G) \in \mathrm{QFree}(q)$ ($\delta^+(G) \ge 1$, **allowing sources $d_G^-(r) = 0$!**) satisfy $c_{\mathrm{MQ}, q+1|q}^*(G; \Omega_{q+1}^+) \ge c$ with witness $Q^{(G)}$, and let $H_1, \dots, H_k \in \mathrm{QFree}(q)$ be **arbitrary** finite digraphs satisfying Weighted `CH(q)` (even with $\delta^+(H_r) = 0$, e.g. $I_{n_r}$ or $TT_{n_r}$). Let $p^{(r)} \in \Delta_{|H_r|}$ satisfy $(p^{(r)})^\top (I + q A_{H_r}) \le \mathbf{1}_{|H_r|}^\top$ via von Neumann minimax duality. Then on $D := G[H_1, \dots, H_k] \in \mathrm{QFree}(q)$, the tensor-lifted matrix $Q^{(D)}_{x, y} := Q^{(G)}_{r, s} p^{(s)}_y$ ($x \in V(H_r), y \in V(H_s)$) satisfies $\operatorname{Sym}(Q^{(D)}(I + q A_D)) \le \operatorname{Sym}(\Omega_{q+1}^+(D))$, proving:
> $$c_{\mathrm{MQ}, q+1|q}^*\bigl(G[H_1, \dots, H_k];\; \Omega_{q+1}^+\bigr) \;\ge\; c_{\mathrm{MQ}, q+1|q}^*\bigl(G;\; \Omega_{q+1}^+\bigr)!$$

*Proof (5 lines):* Nonnegativity and row sums $\sum_s Q^{(G)}_{r, s} \sum_y p^{(s)}_y = c$ are immediate. For $x \in V(H_r), z \in V(H_t)$:
$$\bigl(Q^{(D)}(I + q A_D)\bigr)_{x, z} = Q^{(G)}_{r, t}\underbrace{\sum_{y \in V(H_t)} p^{(t)}_y (I + q A_{H_t})_{y, z}}_{\le\, 1} + \sum_{s \ne t} Q^{(G)}_{r, s}\cdot q (A_G)_{s, t} \underbrace{\sum_{y \in V(H_s)} p^{(s)}_y}_{=\, 1} \le \bigl(Q^{(G)}(I_k + q A_G)\bigr)_{r, t}.$$
Finally, $\Omega_{q+1}^+(D)_{x, z} \ge \Omega_{q+1}^+(G)_{r, t}$ holds for ALL $r, t$: if $r \ne t$, every directed $\ell$-path ($\ell \le r_{\mathrm{hi}}$ forward or $\le r_{\mathrm{lo}}$ backward) and every shared out-neighbor in $G$ lifts verbatim to $D$; if $r = t$, $\delta^+(G) \ge 1$ furnishes $s \in O_G(r)$ and $u \in V(H_s) \subseteq O_D(x) \cap O_D(z)$, forcing $(x, z) \in A_D A_D^\top \subseteq \Omega_{q+1}^+(D)$ **even when $r$ is a source $d_G^-(r) = 0$** (where $\Omega_{q+1}^-(D)_{x, z} = 0$ for $H_r = I_2$!). Symmetrizing completes the proof. $\blacksquare$

### 3.3 Theorem 1.2.3 — Exact All-$q$ Closed-Form Bare-$\Omega_{q+1}^{\mathrm{bare}}$ Refutation on $C_{q+1}[I_2]$ ($\forall q \ge 3$)

> **Theorem 1.2.3 (Twins Are Strictly Load-Bearing for ALL $q \ge 3$ — `Suite 3.1`):**  
> For **every** integer $q \ge 4$, on the $2(q+1)$-vertex blowup $C_{q+1}[I_2] \in \mathrm{QFree}(q)$:
> $$c_{\mathrm{MQ}, q+1|q}^*\bigl(C_{q+1}[I_2];\; \Omega_{q+1}^{\mathrm{bare}}\bigr) \;=\; \frac{2 q^2 + 2}{q(2 q + 1)} \;=\; 1 - \frac{q - 2}{q(2q + 1)} \;<\; 1 \qquad \text{vs.} \qquad c_{\mathrm{MQ}, q+1|q}^*\bigl(C_{q+1}[I_2];\; \Omega_{q+1}^+\bigr) \;=\; \frac{2q + 2}{2q + 1} \;>\; 1!$$
> *(At $q = 3$, Wave 16 `Thm 3.1.2` gives exact $\frac{17}{18} < 1$ bare vs $\frac{8}{7} > 1$ twin/out-twin.)*

*Proof (3 lines):* Since $\Omega_{q+1}^{\mathrm{bare}}(C_{q+1}[I_2])$ equals $1$ on every pair EXCEPT same-layer twins ($0$), define symmetric $X \ge 0$ by $X_{\mathrm{diag}} = 0$, $X_{\mathrm{twin}} = 4q + 2$ (cost $0$ in $\Omega_{q+1}^{\mathrm{bare}}$!), $X_{\pm 1} = 2q + 1$ (adjacent layers), and $X_s = 2q$ ($2 \le s \le q - 1$). Every constraint $j$ gives $\ge 2q(2q+1)$: self $0 + 2q(2q+1) = 2q(2q+1)$; twin $(4q+2) + 2q(2q+1)$; layer $+1$: $(2q+1) + 4q^2$; layers $2..q-2$: $2q + 4q^2 = 2q(2q+1)$; layer $q-1$: $2q + 2q(2q+1)$; layer $-1$: $(2q+1) + q(4q+2) = (q+1)(4q+2) \ge 2q(2q+1)$. Thus $y_i = 2q(2q+1)$ while each bare row sum is $4(2q+1) + 2(q-2)(2q) = 4q^2 + 4$, giving ratio $\frac{4q^2+4}{2q(2q+1)} = \frac{2q^2+2}{q(2q+1)} < 1$. On $\Omega_{q+1}^+$, $\Omega_{q+1}^+(C_{q+1}[I_2]) = J_{2(q+1)}$, so $Q = \frac{1}{2q+1} J_{2(q+1)}$ certifies $\frac{2q+2}{2q+1} > 1$. $\blacksquare$

### 3.4 Theorem 1.2.4 — All-$q$ Extremal Circulants $C_{qd+1}^{1..d}$ & Sparse All-$q$ Cycle-Cover Theorem

> **Theorem 1.2.4 (All-$q$ Extremal Circulants $C_{qd+1}^{1..d}$ & Sparse All-$q$ Cycle-Cover Theorem — `Suite 4.2`):**
> 1. **(2-Line Exact Equality on ALL Extremal Circulants $C_{qd+1}^{1..d}$, $\forall q \ge 2, \forall d \ge 1$):** On $H = C_{qd+1}^{1..d}$ ($m = qd + 1$), forward reach in $r_{\mathrm{hi}}$ steps is $\{1, \dots, r_{\mathrm{hi}} d\}$ and backward reach in $r_{\mathrm{lo}}$ steps is $\{m - r_{\mathrm{lo}} d, \dots, m - 1\}$. Because $(r_{\mathrm{hi}} + r_{\mathrm{lo}}) d = (q+1)d = m + d - 1 \ge m$, we have **$\Omega_{q+1}^{\mathrm{bare}}(C_{qd+1}^{1..d}) = J_{qd+1}$ identically**! Setting $Q := \frac{1}{qd+1} J_{qd+1}$ gives $Q(I + qA) = \frac{1 + qd}{qd+1} J_{qd+1} = J_{qd+1} = \Omega_{q+1}^{\mathrm{bare}}$, proving $c_{\mathrm{MQ}, q+1|q}^*(C_{qd+1}^{1..d}; \Omega_{q+1}^{\mathrm{bare}}) = 1$ (sharp!).
> 2. **(Sparse All-$q$ Cycle-Cover Theorem):** On any $H = ([m], E) \in \mathrm{QFree}(q)$ with a spanning directed cycle cover $P \le A$ such that $P^{-r_{\mathrm{lo}}}, \dots, P^{r_{\mathrm{hi}}}$ are pairwise disjoint and $A = P$ (e.g., any directed cycle $C_m$, $m \ge q+1$, or union of cycles), the uniform shift matrix $Q := \frac{1}{q+1}\sum_{t=-r_{\mathrm{lo}}}^{r_{\mathrm{hi}}-1} P^t$ satisfies $\operatorname{Sym}(Q(I + qP)) \le \operatorname{Sym}(\Omega_{q+1}^{\mathrm{bare}}(H))$ with $Q\mathbf{1} = \mathbf{1}$ (every shift $s \in \{0, \dots, r_{\mathrm{lo}}-1\}$ hits exact $1$, shift $r_{\mathrm{lo}}$ hits $\le \frac{q+2}{2(q+1)} \le 1$, and for even $q$, shift $r_{\mathrm{hi}}$ hits $\frac{q}{2(q+1)} < \frac{1}{2}$!). $\blacksquare$

### 3.5 Theorem 1.2.5 — Exact All-$q$ Closed-Form Varying-Degree Eulerian $(q+1)$-Partite / $r_{\mathrm{hi}}$-Shortcut-Free Theorem & Sharp `373/384` Walk-Polynomial Boundary

> **Theorem 1.2.5 (Exact Closed-Form All-$q$ Varying-Degree Eulerian Closure & Sharp `EulVar1(q=4)` Boundary — `Suite 5`):**
> 1. **(Closed-Form All-$q$ Weights, $\forall q \ge 2$):** Define $(c_0, c_1, \dots, c_{r_{\mathrm{hi}}-1}, c_{-1}) \in \mathbb{Q}_{> 0}^{r_{\mathrm{hi}} + 1}$ by:
>    - For $q = 2$: $(c_0, c_1, c_{-1}) := \bigl(\frac{1}{3}, \frac{1}{3}, \frac{1}{3}\bigr)$.
>    - For odd $q \ge 3$ ($r_{\mathrm{hi}} = \frac{q+1}{2}$): $c_{r_{\mathrm{hi}}-1} := \frac{1}{q}$, $c_s := \frac{2 - c_{s+1}}{q}$ ($s = r_{\mathrm{hi}}-2, \dots, 1$), $c_0 := \frac{q(2 - c_1) - 1}{q^2 - 1}$, $c_{-1} := \frac{q - 2 + c_1}{q^2 - 1}$.
>    - For even $q \ge 4$ ($r_{\mathrm{hi}} = \frac{q+2}{2}$): $c_{r_{\mathrm{hi}}-1} := \frac{1}{q}$, $c_{r_{\mathrm{hi}}-2} := \frac{q-1}{q^2}$, $c_s := \frac{2 - c_{s+1}}{q}$ ($s = r_{\mathrm{hi}}-3, \dots, 1$), $c_0 := \frac{q(2 - c_1) - 1}{q^2 - 1}$, $c_{-1} := \frac{q - 2 + c_1}{q^2 - 1}$.
>    *(Special cases: $q=3 \to (\frac{1}{2}, \frac{1}{3}; \frac{1}{6})$ recovering `Thm 3.1.4`; $q=4 \to (\frac{5}{12}, \frac{3}{16}, \frac{1}{4}; \frac{7}{48})$; $q=5 \to (\frac{3}{10}, \frac{9}{25}, \frac{1}{5}; \frac{7}{50})$.)* Then **$c_t > 0$ and $\sum_{t=0}^{r_{\mathrm{hi}}-1} c_t + c_{-1} = 1$ identically for ALL $q \ge 2$**!
> 2. **(All-$n$, All-$q$ Varying-Degree Eulerian $(q+1)$-Partite & $r_{\mathrm{hi}}$-Shortcut-Free Closure — In-Twin Only!):** Let $H = ([m], E) \in \mathrm{QFree}(q)$ be **any** varying-degree Eulerian digraph ($d^+(i) = d^-(i) = d_i \ge 1$) that is **$r_{\mathrm{hi}}$-shortcut-free** — meaning for every $i \ne j$, at most one of $A_{ij}, (A^2)_{ij}, \dots, (A^{r_{\mathrm{hi}}})_{ij}, (A^\top A)_{ij}$ is nonzero (in particular, true for **EVERY varying-degree Eulerian $(q+1)$-partite digraph** with arbitrary $\Theta(n^2)$ $(q+1)$-cycles, AND every varying-degree Eulerian digraph of undirected girth $\ge r_{\mathrm{hi}} + 3$!). Setting $P := D^{-1} A$, $R := D^{-1} A^\top$, and
>    $$Q \;:=\; c_0 I \;+\; \sum_{t=1}^{r_{\mathrm{hi}}-1} c_t P^t \;+\; c_{-1} R$$
>    satisfies $\operatorname{Sym}(Q(I_m + qA)) \le \operatorname{Sym}(\Omega_{q+1}^{\mathrm{in-twin}}(H))$, proving $c_{\mathrm{MQ}, q+1|q}^*(H; \Omega_{q+1}^-) \ge 1$!
> 3. **(Brutally Honest Sharp Boundary — `TT`-Free Alone Fails Uniform Walk Polynomials at $q \ge 4$!):** At $q = 3$ ($r_{\mathrm{hi}} = 2$), `TT`-free equals $2$-shortcut-free; for $q \ge 4$ ($r_{\mathrm{hi}} \ge 3$), `TT`-free allows a 3-path parallel to a 1-arc (`0->1->2->3` & `0->3`). On the explicit 10-vertex varying-degree Eulerian `TT`-free `QFree(4)` digraph `EulVar1(q=4)` (`[(0,1),(1,2),(2,3),(0,3),(3,4),(4,5),(5,6),(6,0),(3,7),(7,8),(8,9),(9,0)]`), the exact 4-pair zero-float `Fraction` Farkas dual $\bigl((0,3):\frac{1}{2},\; (1,3):\frac{7}{24},\; (1,4):\frac{13}{192},\; (4,6):\frac{7}{48}\bigr)$ certifies that **every** uniform walk polynomial $Q = w_0 I + w_1 P + w_2 P^2 + w_{-1} R$ is capped at **$\mathbf{\frac{373}{384} = 0.971354 < 1}$**, whereas full (non-uniform) `MASTER-Q-5on4` succeeds at **`1.293275 > 1`** (and bare at `1.257317 > 1`)!

*Proof of Parts (1)–(2) (8 lines):*
1. Summing the defining equalities: for odd $q \ge 3$, $(c_0 + q c_{-1}) + (q c_0 + c_1 + c_{-1}) + \sum_{s=2}^{r_{\mathrm{hi}}-1}(q c_{s-1} + c_s) + q c_{r_{\mathrm{hi}}-1} = 1 + 2(r_{\mathrm{hi}}-1) + 1 = 2 r_{\mathrm{hi}} = q + 1$; for even $q \ge 4$, $(c_0 + q c_{-1}) + (q c_0 + c_1 + c_{-1}) + \sum_{s=2}^{r_{\mathrm{hi}}-2}(q c_{s-1} + c_s) + (q c_{r_{\mathrm{hi}}-2} + (q+1) c_{r_{\mathrm{hi}}-1}) = 1 + 2(r_{\mathrm{hi}}-2) + 2 = 2 r_{\mathrm{hi}} - 1 = q + 1$. On the LHS, every $c_{-1}, c_0, \dots, c_{r_{\mathrm{hi}}-1}$ has exact coefficient $q + 1$, so $\sum_t c_t + c_{-1} = 1$. Positivity follows immediately by backward induction ($0 < c_s < \frac{2}{q} \le 1 \implies 1 < 2 - c_s < 2 \implies c_{s-1} > 0$, $c_0, c_{-1} > 0$).
2. Because $P^t$ and $R$ are row-stochastic and $A_{kj} \in \{0, 1\}$, **for arbitrary varying degrees $d_i$**, every entry satisfies $(P^t)_{ij} \le 1$, $(P^t A)_{ij} \le 1$, $R_{ij} \le 1$, and $(RA)_{ij} = \frac{(A^\top A)_{ij}}{d_i} \le 1$! By $r_{\mathrm{hi}}$-shortcut-freeness, for every $i \ne j$ at most one forward length $s \in \{1, \dots, r_{\mathrm{hi}}\}$ or in-twin $(A^\top A)_{ij}$ contributes to $(QM)_{ij}$, and by `QFree(q)` any pair with $(i, j) \in H_s$ and $(j, i) \in H_{s'}$ satisfies $s + s' \ge q + 1 = r_{\mathrm{hi}} + r_{\mathrm{lo}}$:
   - Diagonal: $c_0 + q c_{-1} = 1$. Same-layer in-twin: $\frac{1}{2}(q c_{-1} + q c_{-1}) = 1 - c_0 < 1$.
   - $q = 2$: arc $i \to j$ (possibly coupled with 2-path $j \leadsto i$) gets $\frac{1}{2}((2 c_0 + c_1) + (c_{-1} + 2 c_1)) = 1$; pure 2-path ($\operatorname{Sym}(\Omega_3) = \frac{1}{2}$) gets $\frac{1}{2}(2 c_1) = \frac{1}{3} \le \frac{1}{2}$.
   - $q \ge 3$, $s = 1$: $(QM)_{ij} \le q c_0 + c_1$, $(QM)_{ji} \le c_{-1} \implies \operatorname{Sym}(QM)_{ij} \le \frac{q c_0 + c_1 + c_{-1}}{2} = 1$.
   - $q \ge 3$, $2 \le s \le r_{\mathrm{hi}} - 1$: if $(j, i) \notin H_{r_{\mathrm{hi}}}$, $(QM)_{ji} = 0$ and $\operatorname{Sym}(QM)_{ij} \le \frac{q c_{s-1} + c_s}{2} \le 1$; if $q$ even, $s = r_{\mathrm{lo}} = r_{\mathrm{hi}} - 1$, and $(j, i) \in H_{r_{\mathrm{hi}}}$, then $\operatorname{Sym}(\Omega_{q+1})_{ij} = 1$ and $\operatorname{Sym}(QM)_{ij} \le \frac{(q c_{r_{\mathrm{hi}}-2} + c_{r_{\mathrm{hi}}-1}) + q c_{r_{\mathrm{hi}}-1}}{2} = \frac{2}{2} = 1$.
   - $q \ge 3$, $s = r_{\mathrm{hi}}$: if $q$ odd, $\operatorname{Sym}(\Omega_{q+1})_{ij} = 1$ and $\operatorname{Sym}(QM)_{ij} \le \frac{q c_{r_{\mathrm{hi}}-1} + q c_{r_{\mathrm{hi}}-1}}{2} = 1$; if $q$ even and $(j, i) \notin H_{r_{\mathrm{lo}}}$, $\operatorname{Sym}(\Omega_{q+1})_{ij} = \frac{1}{2}$ and $\operatorname{Sym}(QM)_{ij} \le \frac{q c_{r_{\mathrm{hi}}-1}}{2} = \frac{1}{2}$. $\blacksquare$

### 3.6 Theorems 1.2.6 & 1.2.7 — All-$q$ `QFree(q+1)` Bare-$\Omega_{q+1}^{\mathrm{bare}}$ Closures (`5/4`, `10/9`, Brand-New `65/64` at $q=4$, & All-$q$ Sink-SCC Exact $c_q^{\mathrm{alt}}$!)

Let $H = ([m], E) \in \mathrm{QFree}(q+1)$ ($\delta^+(H) \ge 1$), assuming inductive Weighted `CH(q)` on proper induced subdigraphs. For each $i \in [m]$ and $t \in \{0, \dots, r_{\mathrm{hi}}\}$, let $S_t(i) := \{u \in V : \mathrm{dist}_H(i, u) = t\}$, $B_t^*(i) := \bigsqcup_{s=1}^t S_s(i)$, and for symmetric $X = X^\top \ge 0$ let $\sigma_t(i) := \sum_{u \in S_t(i)} X_{i, u}$. Set $C_r := 2$ if $q$ is odd and $C_r := 1$ if $q$ is even.

> **Lemma 1.2.6 (Exact All-$q$ Bare-$\Omega_{q+1}$ BFS Shell Identity — `Suite 6.1`):**  
> For **every** $q \ge 2$, **every** $H \in \mathrm{QFree}(q+1)$, and **every** symmetric matrix $X = X^\top$:
> $$\bigl\langle X,\; \operatorname{Sym}\bigl(\Omega_{q+1}^{\mathrm{bare}}(H)\bigr) \bigr\rangle \;=\; \sum_{i=1}^m \left(\sigma_0(i) \;+\; 2 \sum_{t=1}^{r_{\mathrm{lo}}} \sigma_t(i) \;+\; \mathbf{1}_{q\text{ even}}\, \sigma_{r_{\mathrm{hi}}}(i)\right) \;=:\; \sum_{i=1}^m F_i(X).$$

*Proof (4 lines):* Diagonal pairs contribute $\sum_i \sigma_0(i)$. For $i \ne j$ with $1 \le \mathrm{dist}(i, j) \le r_{\mathrm{lo}}$, `QFree(q+1)` forces $\mathrm{dist}(j, i) \ge q + 2 - r_{\mathrm{lo}} = r_{\mathrm{hi}} + 1 > r_{\mathrm{hi}}$, so $\{i, j\}$ has $\operatorname{Sym}(\Omega_{q+1}^{\mathrm{bare}})_{ij} = 1$ (total weight $2 X_{ij}$) and appears **once** across all $\sigma_t(\cdot)$ ($t \le r_{\mathrm{hi}}$), matching $2\sigma_t(i)$. For even $q$ and $\mathrm{dist}(i, j) = r_{\mathrm{hi}}$: if $\mathrm{dist}(j, i) > r_{\mathrm{hi}}$, then $\operatorname{Sym}(\Omega)_{ij} = \frac{1}{2}$ (unordered weight $2\cdot\frac{1}{2} X_{ij} = X_{ij}$) and it appears once (in $\sigma_{r_{\mathrm{hi}}}(i)$); if $\mathrm{dist}(j, i) = r_{\mathrm{hi}}$, then $\operatorname{Sym}(\Omega)_{ij} = 1$ (unordered weight $2 X_{ij}$) and it appears twice (in $\sigma_{r_{\mathrm{hi}}}(i)$ and $\sigma_{r_{\mathrm{hi}}}(j)$). Every case matches identically! $\blacksquare$

> **Theorem 1.2.6 (Uniform-Ball Theorem — Unconditional All-$n$ `QFree(q+1)` Closures for $q \in \{2, 3, 4\}$, Including BRAND NEW $\frac{65}{64}$ `QFree(5)` Closure for `CH(4)`! — `Suite 6.2`):**  
> For every $q \ge 2$ and **every** $H \in \mathrm{QFree}(q+1)$ ($\delta^+(H) \ge 1$, assuming inductive Weighted `CH(q)` on proper induced subdigraphs; **zero induction needed at $q = 2$!**):
> $$c_{\mathrm{MQ}, q+1|q}^*\bigl(H;\; \Omega_{q+1}^{\mathrm{bare}}\bigr) \;\ge\; 2 \;-\; \left(2 - \frac{C_r}{q}\right)\left(1 - \frac{1}{q}\right)^{r_{\mathrm{hi}} - 1}.$$
> In particular, **unconditionally with ZERO twins and ZERO PSD**:
> - **$q = 2$ (ALL `QFree(3)`):** $c_{\mathrm{MQ}, 3|2}^*(H; \Omega_3^{\mathrm{bare}}) \ge \mathbf{\frac{5}{4} = 1.25 > 1}$ (zero induction!).
> - **$q = 3$ (ALL `QFree(4)`):** $c_{\mathrm{MQ}, 4|3}^*(H; \Omega_4^{\mathrm{bare}}) \ge \mathbf{\frac{10}{9} = 1.111111 > 1}$ (sharp on `W64_H8`).
> - **$q = 4$ (ALL `QFree(5)` — BRAND NEW!):** $c_{\mathrm{MQ}, 5|4}^*(H; \Omega_5^{\mathrm{bare}}) \ge \mathbf{\frac{65}{64} = 1.015625 > 1}$ (unconditionally closing `Weighted CH(4)` and `LiteralAllQCH 4` on ALL `QFree(5)` digraphs in 6 lines!).

*Proof (6 lines):* Fix $i \in [m]$ and $X = X^\top \ge 0$. First, $j = i$ gives $(\text{E}_0): \sigma_0(i) + q \sigma_1(i) \ge y_i$. For each $1 \le t \le r_{\mathrm{hi}} - 1$, $B_t^*(i)$ is a proper subset of $V(H)$ (missing $i$), and by `QFree(q+1)` no vertex of $B_t^*(i)$ has an arc to $i$ ($t + 1 \le r_{\mathrm{hi}} \le q + 1$), so every arc leaving $B_t^*(i)$ lands in $S_{t+1}(i)$. Applying inductive Weighted `CH(q)` to $H[B_t^*(i)]$ with weights $x_u = X_{i, u}$ yields $u^* \in B_t^*(i)$ satisfying $(\text{E}_t): \sum_{s=1}^t \sigma_s(i) + q \sigma_{t+1}(i) \ge y_i$. Define $S_s := 2 - (2 - \frac{C_r}{q})(1 - \frac{1}{q})^{r_{\mathrm{hi}} - 1 - s}$ for $0 \le s \le r_{\mathrm{hi}} - 1$ ($S_{r_{\mathrm{hi}}} := 0$) and $\lambda_s := S_s - S_{s+1} = \frac{1}{q}(2 - S_{s+1}) > 0$ ($\lambda_{r_{\mathrm{hi}}-1} = \frac{C_r}{q}$). Then $q \lambda_{s-1} + \sum_{t=s}^{r_{\mathrm{hi}}-1} \lambda_t = q(S_{s-1} - S_s) + S_s = 2$ for $1 \le s \le r_{\mathrm{hi}} - 1$, $q \lambda_{r_{\mathrm{hi}}-1} = C_r$, and $\lambda_0 < \frac{2}{q} \le 1$, so $\sum_{t=0}^{r_{\mathrm{hi}}-1} \lambda_t (\text{E}_t)$ gives $F_i(X) \ge S_0 y_i$. Summing over $i \in [m]$ via Lemma 1.2.6 completes the proof. $\blacksquare$

> **Theorem 1.2.7 (All-$q$ Sink-SCC Theorem Achieving Exact Alternating-Path Floor $c_q^{\mathrm{alt}} > 1$ & Case-3 $\theta^*$-Threshold Rescue — `Suite 6.3`):**  
> For every $q \ge 2$, define the exact alternating-path floor ($c_q^{\mathrm{alt}} > 1$ for ALL $q \ge 2$: $\frac{5}{4}, \frac{10}{9}, \frac{69}{64}, \frac{132}{125}, \frac{1349}{1296}, \dots$):
> $$c_q^{\mathrm{alt}} \;:=\; \begin{cases} 1 + \frac{2}{(q+1)^2}\!\left(1 - \left(-\frac{1}{q}\right)^{(q+1)/2}\right) & (q \text{ odd}), \\[6pt] 1 + \frac{2}{(q+1)^2} + \frac{q-1}{(q+1)^2}\!\left(-\frac{1}{q}\right)^{(q+2)/2} & (q \text{ even}). \end{cases}$$
> Let $H \in \mathrm{QFree}(q+1)$ ($\delta^+(H) \ge 1$, assuming inductive Weighted `CH(q)` on proper induced subdigraphs). For each vertex $i \in V(H)$, consider the single-row dual functional $F_i(X) \ge y_i \cdot \mathrm{val}_i$:
> 1. **(Sink-SCC Dichotomy — Exact $c_q^{\mathrm{alt}}$ for ALL $q \ge 2$!):** For every $t \in \{1, \dots, r_{\mathrm{hi}} - 1\}$, let $C_t \subseteq B_t^*(i)$ be a sink SCC of $H[B_t^*(i)]$.
>    - *(Case 1: $C_t \cap S_t(i) = \emptyset$)* Then $O_H(u) \subseteq C_t$ for all $u \in C_t$, so Weighted `CH(q)` on $H[C_t]$ gives $\sigma_1(i) + \dots + \sigma_{t-1}(i) \ge y_i \implies F_i(X) \ge 2 y_i > c_q^{\mathrm{alt}} y_i$!
>    - *(Case 2: $C_t \subseteq S_t(i)$)* Then $C_t$ has **zero** backward arcs to $B_{t-1}^*(i)$, so Weighted `CH(q)` on $H[C_t]$ yields the **zero-backward-arc shell inequality $\sigma_t(i) + q \sigma_{t+1}(i) \ge y_i$**!
>    Consequently, if for every $i \in V(H)$ and every $2 \le t \le r_{\mathrm{hi}} - 1$, some sink SCC of $H[B_t^*(i)]$ satisfies Case 1 or Case 2 — in particular, for **EVERY `QFree(q+1)` digraph with acyclic $(r_{\mathrm{hi}} - 1)$-balls** (including **ALL** digraphs of undirected girth $\ge 2 r_{\mathrm{hi}}$ AND **ALL** Ferrers-DAG backward-arc balls with arbitrary backward arcs $S_t \to S_s$!) — then:
>    $$c_{\mathrm{MQ}, q+1|q}^*\bigl(H;\; \Omega_{q+1}^{\mathrm{bare}}\bigr) \;\ge\; c_q^{\mathrm{alt}} \;>\; 1 \qquad (\forall\, q \ge 2)!$$
> 2. **(Case-3 $\theta^*$-Threshold Rescue — Closing High-Symmetry Cyclic Cross-Shell Balls for ALL $q \ge 2$):** Define $\theta_i^* := \min\{\sum_{u \in S_{r_{\mathrm{hi}}-1}(i)} p_u : p \in \Delta_{B_{r_{\mathrm{hi}}-1}^*(i)},\; (I + q A^\top) p \le \mathbf{1}\}$. Whenever $\theta_i^* \le \frac{C_r}{q}$, setting $\lambda := \min\bigl(2, \frac{C_r}{q \theta_i^*}\bigr) \in [1, 2]$, $\mu|_{B_{r_{\mathrm{hi}}-1}^*} := \lambda p^*$, and $\mu_i := \frac{2 - \lambda}{q}$ is primal-feasible for $F_i(X)$ with mass $\mu_i + \lambda = \frac{2}{q} + (1 - \frac{1}{q})\lambda \ge \mathbf{1 + \frac{1}{q} > 1}$ (reaching $2$ whenever $\theta_i^* \le \frac{C_r}{2q}$, e.g. alternating $S_1 \leftrightarrow S_2$ cycles!).

*Proof (5 lines):* In Part (1), if Case 1 occurs for any $t$, $F_i(X) \ge 2 y_i > c_q^{\mathrm{alt}} y_i$. Otherwise Case 2 gives $\sigma_t(i) + q \sigma_{t+1}(i) \ge y_i$ for all $0 \le t \le r_{\mathrm{hi}} - 1$; weighting by $c_{r_{\mathrm{hi}}-1} = \frac{C_r}{q}$ and $c_{t-1} = \frac{2 - c_t}{q}$ gives $c_0 \sigma_0 + 2\sum_{t=1}^{r_{\mathrm{hi}}-1} \sigma_t + C_r \sigma_{r_{\mathrm{hi}}} \ge (\sum_{t=0}^{r_{\mathrm{hi}}-1} c_t) y_i = c_q^{\mathrm{alt}} y_i$, and $c_0 < 1$ yields $F_i(X) \ge c_q^{\mathrm{alt}} y_i$. For Part (2), $\mu_i \le \frac{1}{q} \le 1$, $((I+qA^\top)\mu)_u \le \lambda + (2 - \lambda) = 2$ on $S_1$ and $\le \lambda \le 2$ on $S_2..S_{r_{\mathrm{hi}}-1}$, and $q\sum_{I(v)\cap S_{r_{\mathrm{hi}}-1}} \mu_u \le q \lambda \theta_i^* \le C_r$ on $S_{r_{\mathrm{hi}}}$, so LP weak duality yields $F_i(X) \ge (\frac{2}{q} + (1 - \frac{1}{q})\lambda) y_i \ge (1 + \frac{1}{q}) y_i$. $\blacksquare$

**Brutally Honest Open Lemma for Unrestricted `QFree(q+1)` at $q \ge 5$:** While `Thm 1.2.6` closes 100% of `QFree(q+1)` unconditionally for $q \in \{2, 3, 4\}$ (`5/4`, `10/9`, `65/64`), and `Thm 1.2.7` closes every acyclic-ball / Ferrers-DAG / $\theta^* \le C_r/q$ `QFree(q+1)` digraph for ALL $q \ge 2$ (and `36,000+` adversarial single-row SA steps across $q = 4..9$ + extremal circulants never dropped below exact $c_q^{\mathrm{alt}}$!), closing **100% unrestricted `QFree(q+1)` for $q \ge 5$** reduces to a single clean open lemma: proving $F_i(X) > y_i$ in **Case 3** when every sink SCC $C_t \subseteq B_t^*(i)$ is a strongly connected `QFree(q+1)` component spanning both $S_t(i)$ and $B_{t-1}^*(i)$ AND $\theta_i^* > \frac{C_r}{q}$.

---

## 4. Verification Log & Strict Hygiene Audit

```text
python -u -B -W error research/dag_ch/wave17_s1_pure_linear_masterq_4on3_and_allq/verify_s1_pure_linear_masterq.py
  Suite 1 (Test 1A): G_6^* Motif-B-free (B_1=917/918, exact denom-219 B_1+Q_4=235/219) + 0/275 m<=6 + 398 ZF SA LPs (3.41s)
  Suite 2 (Target 1.1): Exact Fraction Thms 1.1.B (41 K_{a,b}), 1.1.C (13v TT-rich), 1.1.D (Parts 1&2), 1.1.E (Split-W bare + COMPL(3..50)) (0.12s)
  Suite 3 (Test 1B): Exact Fraction All-q Bare Kill on C_{q+1}[I_2] (q=4..20) + Structured All-q Zoo (q=4..7, 0 viols) (0.81s)
  Suite 4 (Target 1.2a,b,c2): Exact Fraction Source-Tolerant EXACT-SUBST-LIFT on Om_{q+1}^+ (q=3..6) + 33 C_{qd+1}^{1..d} & Sparse Cycle-Cover (0.12s)
  Suite 5 (Target 1.2c1): Exact Fraction All-q Eulerian (q+1)-Partite (q=2..30 symbolic, q=2..8 matrix) + 373/384 EulVar1(q=4) Dual (0.08s)
  Suite 6 (Target 1.2c3): Exact Fraction Bare-Om_{q+1} Shell Identity (q=2..7) + 65/64 QFree(5) (44 graphs) + All-q c_q^{alt} & Sink-SCC/Case-3 (0.24s)
ALL 6 WAVE 17 SLOT 1 VERIFICATION SUITES PASSED (EXIT=0, 0 WARNINGS) in 4.77s.
```

- **Strict Hygiene Confirmed:** Strictly 2 files written inside `research/dag_ch/wave17_s1_pure_linear_masterq_4on3_and_allq/` (`report.md`, `verify_s1_pure_linear_masterq.py`), zero `__pycache__/`, zero files edited outside output directory, zero `lean`/`lake`/`git` invocations, Colab VM `-s wave17-s1-mq` cleanly stopped (`Session terminated.`).
