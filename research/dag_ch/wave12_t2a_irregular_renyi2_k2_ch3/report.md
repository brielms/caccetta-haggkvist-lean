# Wave 12 Slot 2A — Irregular Rényi-2 / Shannon Walk-Hypergraph Covariance `(2.1)` at $k = 2$ (Unrestricted `CH(3)`) & $k \in \{3..6\}$

**Target:** Target 2 (`Goal 10` Walk-Hypergraph `PB(k)`) — Angle A  
**Grounding:** `V55`, `D54`, `D55` ([wave11_slot6_walk_hypergraph_pbk/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot6_walk_hypergraph_pbk/report.md)), `P43` ([AllQPowerBall.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AllQPowerBall.lean)), `LEADS_LEDGER.md` (`D42`, `D54`, `W40`, `W42`, `W43`)  
**Verifier:** [verify_t2a_irregular_renyi2_k2.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t2a_irregular_renyi2_k2_ch3/verify_t2a_irregular_renyi2_k2.py) (`python -u -B -W error`, `EXIT=0`, `0` warnings, `5.0s`)

---

## Executive Summary & Headline Verdicts

Wave 11 Slot 6 (`V55`, `D54`) established the walk-hypergraph covariance hierarchy
$$|B_k^-(v)|_w \;=\; e^{H_0^{(w)}} \;\ge\; \max_\gamma e^{H_1^{(w)}(\nu_{\gamma,v})} \;\ge\; \max_\gamma e^{H_2^{(w)}(\nu_{\gamma,v})} \;\ge\; k\,\tau^*(\mathcal{H}_k^-(v)),$$
disproved irregular $k\tau^*$ for all $k \ge 2$, and disproved irregular uniform-time Rényi-2 and Shannon `(2.1)` for $k \ge 7$ while observing `0` violations for $k \in \{2..6\}$. Because proving irregular Rényi-2 or Shannon `(2.1)` at $k = 2$ immediately closes **Unrestricted `LiteralCH3`** (via `P43` / `PB(2)`), Wave 12 Slot 2A executed Stage 1 (ruthless adversarial kill-testing + exact $k=2$ KKT dual analysis) followed by Stage 2 (exact rational refutations and unconditional irregular closures).

### Headline Verdict Table

| Claim / Route | Status | Exact Witness / Proof Summary | Impact on `Goal 10` / Unrestricted `CH(3)` |
| :--- | :--- | :--- | :--- |
| **Irregular Uniform-Time Rényi-2 `(2.1)` at $k = 2$** | **`[DISPROVED]`** | **Minimal 27-vertex** unweighted SC `QFree(2)` **`TT-free`, `A_dom`-free** blowup $G_2[3,10,5,2,7]$: exact rational $L_2$-transversal certs give $\max_v \frac{e^{H_2^*}}{2d^+} = \frac{44}{45} < 1$ (real infimum `0.947049`; $N=27$ exhaustively minimal for $G_2$). Also **79v 3-partite cyclic** $G_2^{(3)}[8,29,12,5,17,8]$ ($\frac{696}{697} < 1$), and all Rényi orders $\alpha > \alpha_*(G_2) \approx 1.6683$. | **Kills** the uniform-time Rényi-2 route to Unrestricted `CH(3)` even on `TT-free`, `A_dom`-free, and 3-partite cyclic digraphs! |
| **Irregular Uniform-Time Rényi-2 `(2.1)` for ALL $k \ge 2$** | **`[DISPROVED]`** | $k=2$: 27v $G_2[3,10,5,2,7]$; $k=3$: **2,569v** SC `QFree(3)` `stair(5;2,3;2,7)` (`max = 0.999584 < 1`); **all $k \ge 4$**: 5-line closed-form polynomial proof on `D21(1, k+1)` $w=(20k-1, 21, 20)$: $400(k-4)^3 + 3080(k-4)^2 + 5884(k-4) + 656 > 0$ (plus compact 450v $k=4$ witness `D21(1,5)` $w=(59,16,15)$). | **Upgrades `D54` for Rényi-2 from $k \ge 7$ to ALL $k \ge 2$!** Closes Slot 6 `Open 2` negatively for Rényi-2. |
| **Irregular Uniform-Time Shannon `(2.1)` & Unweighted `GM-PB(k)` at $k \ge 6$** | **`[DISPROVED]`** | **11,248v** SC `QFree(6)` `stair(7;3,4;3,19)` $w=(314,58,26,125,28,31,10)$: classes `0..3` fail `PB(6)`, classes `4..6` fail exact integer $l_v s_v^5 < 5^5 (d^+(v))^6$, max ceiling `0.9988751 < 1`. | **Sharpens `D54` (Shannon) from $k \ge 7 \to k \ge 6$ and `D42` (unweighted `GM-PB(k)`) from $k \ge 8 \to k \ge 6$!** |
| **Irregular Uniform-Time Shannon `(2.1)` for $k \in \{2, 3, 4, 5\}$** | **`[OPEN]`** | **`0` violations** across all benchmarks, `G_2`, `stair`, standard SA, and extreme $10^6$-to-1 cross-layer pinch SA (`min = 1.009132` at $k=2$; `GM-PB(5)` bottomed at `1.00142`). | **Primary surviving uniform-time route to Unrestricted `CH(3)`** (at $k = 2$). |
| **Unified Rényi-$\alpha$ Transversal Duality & Exact $k = 2$ KKT Water-Filling** | **`[PROVED]`** | For all $\alpha \in [0,\infty]$, $k \ge 1$, $w > 0$: $\max_\gamma e^{H_\alpha^{(w)}} = \min_z \{\sum w_u z_u : M_{1-1/\alpha}(z|_W) \ge 1\}$. At $k=2$, exact canonical block formula $e^{H_2^*} = w(C_0) + \sum_r 2\,\mathrm{HM}(w(U_r), w(L_r))$ and `HM-PB(k)` ceiling. | Lean-ready 1-line duality + exact $O(k|A|)$ rational Bellman–Ford certificate engine. |
| **Global Uniform Sum $\sum_v (e^{H_2^*}(v) - 2d^+(v)) \ge 0$** | **`[OBSTRUCTED]`** | Even on $5$-regular tournament `W40` $T_{11}^{\mathrm{obs}}$ reversed: $e^{H_2^*}(0) = \frac{49}{5} = 9.8$, $e^{H_2^*}(1..10) = 10$, **exact global sum $= -\frac{1}{5} < 0$** (and $H_1(0) \approx 9.899 < 10$). | Kills naive uniform-vertex global KKT averaging even on regular tournaments! |
| **All-$k$ $k$-Shortcut-Free & `TT-Free` `QFree(2)` Irregular Shannon `(2.1)`** | **`[PROVED]`** | **10-line Forward-Markov reversal proof** on arbitrary irregular weights $w > 0$: $\sum_v \pi_v \log\frac{e^{H_1^{(w)}}}{k d_w^+(v)} = \frac{1}{k}\sum_{t=2}^k I_\Pi(X_{t-1}; X_t \mid X_0) \ge 0$. Strictly separates Shannon from Rényi-2 on $G_2[3,10,5,2,7]$ and $G_2^{(3)}[8,29,12,5,17,8]$. | Closes **all weighted `TT-free` `QFree(2)`** and **all weighted $(k+1)$-partite cyclic digraphs** for all $k \ge 2$! |
| **All-$k$, All-$d$ Weighted-Eulerian $k$-Shortcut-Free $\tau^*$ / `HallPred`** | **`[PROVED]`** | **4-line min-in-degree backward-walk proof**: at $v^* \in \arg\min_v d_w^-(v)$, $Q^t(v^*, u)/w_u \le 1/d_w^-(v^*)$ for all $t \ge 1$, giving $\tau^*(\mathcal{H}_k^-(v^*)) = d_w^-(v^*)$. | Closes **entire `(2.1)` hierarchy (including `HallPred`)** for every weighted-Eulerian `TT-free` `QFree(2)` / $k$-shortcut-free digraph of arbitrary degree $d$! |
| **Adaptive Time-Weighted $\theta \in \Delta_k$ Rényi-2 `(2.1-θ)` Repair** | **`[PROVED]` (AM-upgrade, Repair, Tournaments) / `[OPEN]` (Full `QFree(k)`)** | Upgrades harmonic mean to exact arithmetic sum on disjoint layers; **repairs 100% of all uniform-time killers $k=2..16$ and $T_{11}^{\mathrm{obs}}$** (`0` SA violations, `min = 1.010272` at $k=2$); **unconditionally closes ALL irregular unweighted tournaments** (5-line proof via $\theta=(0,1)$) and proves **Exact Weighted Half-Hall** ($\ge \frac{4}{3} / \sqrt{2} / \frac{3}{2}$ floors on ALL weighted tournaments). | **Best all-$k$ & irregular candidate** escaping `D54`, `D42`, and `W40`! Locally strictly stronger than `PB(2)` (cross-layer pinch $m_3 \ge 2\sqrt{m_1 m_2}$). |

---

## Section 1: Stage 1 Ruthless Adversarial Kill-Test Census & Benchmarks

Before attempting any proof, we ran a multi-stage adversarial test harness over:
1. **Known obstruction benchmarks** (`W40` $T_{11}^{\mathrm{obs}}$ reversed, `W34` $W_3^{(3)}$, Slot 6's `15v`/`23v`/`24v` $\tau^*$-killers, `D21(2,5)`, `D21` 60v, `D31` 28v unweighted and $t=2500$, `D30` 144v, `W43 §5` forward/backward portals).
2. **Parametric blowup minimax optimization** (`SLSQP` / `L-BFGS-B` on continuous real weights for `G_k`, `G_2^(3)`, `stair(s; c, d; m, h)`, and `D21(m, km+1)` for $k = 2..16$), followed by integer rounding and **exact zero-float rational Bellman–Ford certification**.
3. **Adversarial multi-restart Simulated Annealing (SA)** over irregular unweighted and weighted `QFree(2)` ($n = 6..30$) and `QFree(3)` ($n = 9..30$), including:
   - unconstrained irregular digraphs;
   - **extreme cross-layer pinch SA** (weights spanning $10^6$-to-$1$ specifically targeting the Theorem 5D cross-layer pinch mechanism);
   - constrained families: **weighted out-regular** ($Aw = \mathbf{1}$), **weighted in-regular** ($A^\top w = \mathbf{1}$), **weighted Eulerian** ($Aw = A^\top w$), and **weighted tournaments**.

### Benchmark & Structured-Family Census

| Family / Benchmark | $k$ | Order | Unif. Rényi-2 $\max_v \frac{e^{H_2^*}}{k d_w^+}$ | Unif. Shannon $\max_v \frac{e^{H_1^*}}{k d_w^+}$ | Adaptive-$\theta$ Rényi-2 | Notes |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `W40` $T_{11}^{\mathrm{obs}}$ rev. ($5$-reg tourn.) | 2 | 11 | `1.000000` (at $v=1..10$; **`0.980000` at $v=0$**) | `1.000000` (`0.989898` at $v=0$) | `1.000000` (**`1.000000` at $v=0$**) | Exact global sum $= -1/5 < 0$! |
| `W34` $W_3^{(3)}$ ($3$-reg `QFree(2)`) | 2 | 15 | `1.133333` (`34/30`, 9v; `5/6`, 6v) | $\ge 1.133333$ | $\ge 1.133333$ | Exact global sum $= +6/5 > 0$. |
| Slot 6 $\tau^*$-killer $G_2[2,5,3,1,4]$ | 2 | 15 | `1.070000` (PASS) | `1.247219` (PASS) | $\ge 1.070000$ | Below $G_2$ Rényi-2 threshold $N=27$! |
| Slot 6 $\tau^*$-killer $G_3[2,5,5,3,1,4,4]$ | 3 | 24 | `1.218182` (PASS) | `1.373762` (PASS) | $\ge 1.218182$ | $\tau^*$ failed; $H_2, H_1$ passed. |
| Slot 6 $\tau^*$-killer $A_7[6,3,5,1,2,4,2]$ | 3 | 23 | `1.280000` (PASS) | `1.580494` (PASS) | $\ge 1.280000$ | $\tau^*$ failed; $H_2, H_1$ passed. |
| `D21(2,5)` unwtd | 2 | 15 | `1.200000` (PASS) | $\ge 1.200000$ | $\ge 1.200000$ | — |
| `D21` 60v unwtd | 2 | 60 | `1.233026` (PASS) | $\ge 1.233026$ | $\ge 1.233026$ | — |
| `D31` $L_4(7;3,3)$ unwtd / $t=2500$ | 2 | 28 | `1.166667` / `1.166459` (PASS) | $\ge 1.166459$ | $\ge 1.166459$ | — |
| `D30` 144v prime no-dom | 2 | 144 | `1.275065` (PASS) | $\ge 1.275065$ | $\ge 1.275065$ | — |
| `W43 §5` portal `fwd=False` / `True` | 2 | 6 (wtd) | `2.000000` / `1.000429` (PASS) | $\ge 1.000429$ | $\ge 1.000429$ | — |
| **NEW `G_2[3,10,5,2,7]` (`TT-free`, `A_dom`-free)** | **2** | **27** | **`44/45 = 0.977778` (FAIL!)** | **`1.159962` (PASS, Thm 4A)** | **`1.476923` (REPAIRED)** | **Exhaustively minimal $G_2$ killer!** |
| **NEW `G_2^(3)[8,29,12,5,17,8]` (3-part. cyclic)** | **2** | **79** | **`696/697 = 0.998565` (FAIL!)** | **`1.171657` (PASS, Thm 4A)** | **`1.205570` (REPAIRED)** | Kills 3-partite cyclic Rényi-2! |
| **NEW `stair(5;2,3;2,7)` $w=[165,35,100,30,37]$** | **3** | **2,569** | **`0.999584` (FAIL!)** | `> 1.000` (PASS) | **`1.137890` (REPAIRED)** | Refutes $k=3$ `HM-PB(3)` & Rényi-2! |
| **NEW `D21(1,5)` $w=[59,16,15]$** | **4** | **450** | **`36472/36495 = 0.999370` (FAIL!)** | `> 1.000` (PASS) | **`1.153300` (REPAIRED)** | Compact $k=4$ witness (Thm 2C). |
| **NEW `stair(7;3,4;3,19)` $w=[314,58,26,125,28,31,10]$** | **6** | **11,248** | **`< 0.99888` (FAIL!)** | **`0.9988751` (FAIL!)** | **`1.014170` (REPAIRED)** | **Refutes $k=6$ Shannon & `GM-PB(6)`!** |
| Extreme $10^6$-pinch SA (`QFree(2)`, $n=6..14$) | 2 | wtd | `0.947049` (FAIL on $G_2$) | `1.009132` (`0` violations) | `1.010272` (`0` violations) | Shannon & adaptive-$\theta$ survived 100%! |
| Weighted out-reg / in-reg / Eulerian / tournaments | 2 | wtd | `1.000000` / `1.026048` (`0` viol.) | `1.000000` (`0` violations) | `1.000000` (`0` violations) | All 4 regular/tournament classes survived! |

**Why Slot 6 observed `0` violations at $k \in \{2..6\}$:**
1. At $k = 2$, Slot 6's $\tau^*$-killer $G_2[2,5,3,1,4]$ has $N = 15$, whereas exhaustive search over integer blowups of $G_2$ (Section 2 of verifier) proves **`N = 27` is the strict minimum** for uniform-time Rényi-2 to fail on $G_2$ (because the harmonic-mean bottleneck requires tighter class balance than the $\min$-bottleneck of $\tau^*$).
2. At $k \ge 3$, `D21(1, k+1)` only crosses `HM-PB(k)` at $k \ge 4$ (Theorem 2C), while $k = 3$ requires `stair(5;2,3;2,7)` ($35$ base vertices, $N = 2,569$) and Shannon $k = 6$ requires `stair(7;3,4;3,19)` ($133$ base vertices, $N = 11,248$).

---

## Section 2: Theorem 1 — Unified Rényi-$\alpha$ Transversal Duality, Exact $k=2$ KKT Water-Filling, & Global Sum Obstruction

Let $(D = (V, A), w)$ be a finite digraph with positive vertex weights $w \in \mathbb{R}_{>0}^V$, $k \ge 1$, and $v \in V$ such that the backward $k$-walk family $\mathcal{H}_k^-(v) := \{(w_0 \to w_1 \to \dots \to w_{k-1} \to v)\}$ is nonempty. For $\gamma \in \Delta(\mathcal{H}_k^-(v))$, define the uniform-time vertex marginal
$$\nu_{\gamma,v}(u) \;:=\; \frac{1}{k}\sum_{W = (w_0,\dots,w_{k-1}) \in \mathcal{H}_k^-(v)} \gamma(W)\, \bigl|\{t \in \{0,\dots,k-1\} : w_t = u\}\bigr| \qquad (u \in B_k^-(v)),$$
and its weighted Rényi-$\alpha$ exponential entropy ($\alpha \in (0,1)\cup(1,\infty)$):
$$e^{H_\alpha^{(w)}(\nu)} \;:=\; \left(\sum_{u \in B_k^-(v)} w_u^{1-\alpha}\, \nu(u)^\alpha\right)^{\frac{1}{1-\alpha}},$$
with standard limits $e^{H_0^{(w)}(\nu)} = w(\operatorname{supp}(\nu))$, $e^{H_1^{(w)}(\nu)} = \exp\bigl(-\sum_u \nu(u)\log\frac{\nu(u)}{w_u}\bigr)$, and $e^{H_\infty^{(w)}(\nu)} = \bigl(\max_u \frac{\nu(u)}{w_u}\bigr)^{-1}$. For $z \in \mathbb{R}_{>0}^{B_k^-(v)}$ and $W = (w_0, \dots, w_{k-1})$, write $M_r(z|_W) := \bigl(\frac{1}{k}\sum_{t=0}^{k-1} z_{w_t}^r\bigr)^{1/r}$ for the $r$-th power mean ($M_0 = (\prod z_{w_t})^{1/k}$, $M_{-\infty} = \min_t z_{w_t}$).

### Theorem 1 `[PROVED — LEAN-READY]` (Unified Rényi-$\alpha$ Duality, Exact $k=2$ KKT Water-Filling, & `HM-PB(k)` Ceiling)

1. **(Unified Rényi-$\alpha$ Power-Mean Transversal Duality):** For every $k \ge 1$, every $\alpha \in [0, \infty]$, every $w \in \mathbb{R}_{>0}^V$, and every $v \in V$ with $\mathcal{H}_k^-(v) \ne \emptyset$:
   $$\max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_\alpha^{(w)}(\nu_{\gamma,v})} \;=\; \inf_{z \in \mathbb{R}_{>0}^{B_k^-(v)}} \left\{ \sum_{u \in B_k^-(v)} w_u z_u \;:\; M_{1 - 1/\alpha}(z|_W) \ge 1 \;\;\forall\, W \in \mathcal{H}_k^-(v) \right\}.$$
   In particular:
   - $\alpha = \infty$ ($r = 1$): $k\,\tau^*(\mathcal{H}_k^-(v)) = \min_{z \ge 0}\{\sum w_u z_u : \sum_{t=0}^{k-1} z_{w_t} \ge k\}$.
   - **$\alpha = 2$ ($r = 1/2$):** Setting $\lambda_u := \frac{1}{k}\sqrt{z_u} \ge 0$,
     $$\max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_2^{(w)}(\nu_{\gamma,v})} \;=\; \min_{\lambda \in \mathbb{R}_{\ge 0}^{B_k^-(v)}} \left\{ k^2 \sum_{u \in B_k^-(v)} w_u \lambda_u^2 \;:\; \sum_{t=0}^{k-1} \lambda_{w_t} \ge 1 \;\;\forall\, W \in \mathcal{H}_k^-(v) \right\}.$$
   - $\alpha = 1$ ($r = 0$): $\max_\gamma e^{H_1^{(w)}(\nu_{\gamma,v})} = \min_{z > 0}\{\sum w_u z_u : \prod_{t=0}^{k-1} z_{w_t} \ge 1\}$.
   - $\alpha = 0$ ($r = -\infty$): $\max_\gamma e^{H_0^{(w)}(\nu_{\gamma,v})} = w(B_k^-(v))$ (`PB(k)`).

2. **(Exact $k = 2$ KKT Bipartite Water-Filling Decomposition):** Let $k = 2$ and let $\lambda^* \in \mathbb{R}_{\ge 0}^{B_2^-(v)}$ be the unique optimal $L_2$-transversal potential minimizing $4\sum_{u \in B_2^-(v)} w_u \lambda_u^2$ subject to $\lambda_x + \lambda_y \ge 1$ for every 2-walk $x \to y \to v$. Then:
   - Every vertex $u \in B_2^-(v)$ has strictly positive primal mass $p^*(u) > 0$ and $\lambda_u^* = \frac{p^*(u)}{2\mu_v w_u} \in (0, 1)$, where $\mu_v = (e^{H_2^*})^{-1}$.
   - Partitioning $B_2^-(v)$ by level sets of $\lambda^*$ yields a balanced core $C_0 := \{u : \lambda_u^* = \frac{1}{2}\}$ and ordered conjugate pairs $(U_r, L_r)$ with $U_r := \{u : \lambda_u^* = a_r\}$, $L_r := \{u : \lambda_u^* = 1 - a_r\}$ ($1 > a_1 > \dots > a_m > \frac{1}{2}$), such that each $L_r$ is an independent set of the 2-walk graph $G_v$ whose neighbors lie entirely in $\bigcup_{s \le r} U_s$, $w(L_r) > w(U_r)$, $a_r = \frac{w(L_r)}{w(U_r) + w(L_r)}$, and:
     $$\max_{\gamma \in \Delta(\mathcal{H}_2^-(v))} e^{H_2^{(w)}(\nu_{\gamma,v})} \;=\; w(C_0) \;+\; \sum_{r=1}^m 2\,\mathrm{HM}\bigl(w(U_r), w(L_r)\bigr), \qquad \mathrm{HM}(a, b) := \frac{2ab}{a+b}.$$

3. **(Exact `HM-PB(k)` Cauchy–Schwarz Ceiling for All $k \ge 2$):** Set $l_v := w(I_D(v))$, $b_v := w(B_k^-(v))$, $s_v := b_v - l_v$. Whenever $k l_v \le b_v$ (equivalently $s_v \ge (k-1) l_v$), the 2-level potential $\lambda|_{I_D(v)} \equiv a^* := \frac{s_v}{s_v + (k-1)^2 l_v} \ge \frac{1}{k}$ and $\lambda|_{B_k^-(v)\setminus I_D(v)} \equiv \frac{1 - a^*}{k-1}$ is a valid $L_2$-transversal, certifying:
   $$\max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_2^{(w)}(\nu_{\gamma,v})} \;\le\; \frac{k^2}{\frac{1}{l_v} + \frac{(k-1)^2}{s_v}} \;=\; \frac{k^2 l_v s_v}{s_v + (k-1)^2 l_v}.$$
   At $k = 2$ (when $l_v \le s_v$), the `(2.1)` hierarchy is bounded by the exact Pythagorean means:
   $$e^{H_0^{(w)}} = 2\,\mathrm{AM}(l_v, s_v), \qquad \max_\gamma e^{H_1^{(w)}} \le 2\,\mathrm{GM}(l_v, s_v), \qquad \max_\gamma e^{H_2^{(w)}} \le 2\,\mathrm{HM}(l_v, s_v).$$

*Proof of Theorem 1:*
- **Part (1), Weak Duality (1 line per regime):**
  - *$\alpha \in (1, \infty)$:* Let $\beta := \frac{\alpha}{\alpha - 1} > 1$ (so $\frac{1}{\alpha} + \frac{1}{\beta} = 1$) and $\lambda_u := z_u^{1/\beta} = z_u^{1 - 1/\alpha}$. For any feasible $z$, $\frac{1}{k}\sum_t \lambda_{w_t} \ge 1$ on every $W$, so averaging against $\gamma$ and applying Hölder's inequality gives
    $$1 \;\le\; \sum_{u} \nu(u)\lambda_u \;\le\; \left(\sum_u w_u^{1-\alpha} \nu(u)^\alpha\right)^{1/\alpha} \left(\sum_u w_u \lambda_u^\beta\right)^{1/\beta} \;=\; \bigl(e^{H_\alpha^{(w)}(\nu)}\bigr)^{-1/\beta} \left(\sum_u w_u z_u\right)^{1/\beta}.$$
    Raising to $\beta > 0$ yields $e^{H_\alpha^{(w)}(\nu)} \le \sum_u w_u z_u$.
  - *$\alpha = 1$:* Feasibility gives $\frac{1}{k}\sum_t \log z_{w_t} \ge 0$ on every $W$, so $\sum_u \nu(u)\log z_u \ge 0$. By concavity of $\log$,
    $$H_1^{(w)}(\nu) = \sum_u \nu(u)\log\frac{w_u}{\nu(u)} \le \sum_u \nu(u)\log\frac{w_u z_u}{\nu(u)} \le \log\sum_u w_u z_u.$$
  - *$\alpha \in (0, 1)$:* Since $1 - 1/\alpha < 0$, $M_{1 - 1/\alpha}(z|_W) \ge 1 \iff \frac{1}{k}\sum_t z_{w_t}^{1 - 1/\alpha} \le 1$, so $\sum_u \nu(u) z_u^{1 - 1/\alpha} \le 1$. Applying ordinary Hölder's inequality with exponents $p_H = \frac{1}{\alpha} > 1$, $q_H = \frac{1}{1-\alpha} > 1$ to $u_u = (\nu(u) z_u^{1-1/\alpha})^\alpha$ and $v_u = (w_u z_u)^{1-\alpha}$ gives $u_u v_u = w_u^{1-\alpha} \nu(u)^\alpha$, hence
    $$\sum_u w_u^{1-\alpha} \nu(u)^\alpha \;\le\; \left(\sum_u \nu(u) z_u^{1-1/\alpha}\right)^\alpha \left(\sum_u w_u z_u\right)^{1-\alpha} \;\le\; \left(\sum_u w_u z_u\right)^{1-\alpha},$$
    and raising to $\frac{1}{1-\alpha} > 0$ yields $e^{H_\alpha^{(w)}(\nu)} \le \sum_u w_u z_u$.
  - *Strong Duality:* The marginal polytope $\mathcal{P}_v := \{\nu_{\gamma,v} : \gamma \in \Delta(\mathcal{H}_k^-(v))\}$ is compact and convex. For $\alpha \in (0,1)\cup(1,\infty)$ (resp. $\alpha = 1$), the strictly convex/concave objective achieves a unique optimal marginal $\nu^*$. First-order KKT optimality on the simplex $\gamma \in \Delta(\mathcal{H}_k^-(v))$ sets $z_u^* := (\nu^*(u)/w_u)^\alpha \cdot \bigl(\sum_x w_x^{1-\alpha} \nu^*(x)^\alpha\bigr)^{\frac{\alpha}{1-\alpha}}$ (for $\alpha = 1$: $z_u^* := (\nu^*(u)/w_u) e^{H_1^{(w)}(\nu^*)}$), achieving $\sum_u w_u z_u^* = e^{H_\alpha^{(w)}(\nu^*)}$ and $M_{1-1/\alpha}(z^*|_W) \ge 1$ on every $W$ (equality on $\operatorname{supp}(\gamma^*)$). The boundary cases $\alpha \in \{0, \infty\}$ follow by continuity / LP duality.
- **Part (2):** At $k = 2$, strict convexity gives unique $\lambda_u^* = \frac{p^*(u)}{2\mu_v w_u} \ge 0$, where $p^* = \nu^*$, $\mu_v = \sum w_u^{-1} p^*(u)^2 = (e^{H_2^*})^{-1}$, and $\lambda_x^* + \lambda_y^* = 1$ on every active walk $(x, y) \in \operatorname{supp}(\gamma^*)$. Suppose $p^*(x) = 0$ for some $x \in B_2^-(v)$. Since $x \in B_2^-(v)$, some 2-walk pairs $x$ with a vertex $y$, so feasibility forces $\lambda_y^* \ge 1 - \lambda_x^* = 1$, hence $p^*(y) > 0$. Thus $y$ lies in some active walk $(y, z) \in \operatorname{supp}(\gamma^*)$, forcing $\lambda_z^* = 1 - \lambda_y^* \le 0 \implies p^*(z) = 0$, contradicting $\gamma^*(y,z) > 0 \implies p^*(z) \ge \frac{1}{2}\gamma^*(y,z) > 0$. Therefore $p^*(u) > 0$ and $\lambda_u^* \in (0, 1)$ on ALL of $B_2^-(v)$. For each $a \in (\frac{1}{2}, 1)$ achieved by $\lambda^*$, feasibility forbids edges between $L_a$ and $L_b$, $C_0$, or $U_b$ ($b < a$); complementary slackness forbids active edges between $U_a$ and any vertex outside $L_a$ (and vice versa). Hence $p^*(U_a) = p^*(L_a)$, giving $a\, w(U_a) = (1-a)\, w(L_a) \implies a = \frac{w(L_a)}{w(U_a) + w(L_a)} > \frac{1}{2}$, and $4\sum_{u \in U_a \cup L_a} w_u (\lambda_u^*)^2 = \frac{4 w(U_a) w(L_a)}{w(U_a) + w(L_a)} = 2\,\mathrm{HM}(w(U_a), w(L_a))$.
- **Part (3):** Every $k$-walk $W = (w_0, \dots, w_{k-1})$ ending at $v$ has $w_{k-1} \in I_D(v)$. For any $a \ge \frac{1}{k}$ (so $a \ge \frac{1-a}{k-1}$), every step $t < k - 1$ contributes at least $\frac{1-a}{k-1}$ whether $w_t \in I_D(v)$ or $w_t \notin I_D(v)$, so $\sum_{t=0}^{k-1} \lambda_{w_t} \ge a + (k-1)\cdot\frac{1-a}{k-1} = 1$. Minimizing $k^2 \bigl(l_v a^2 + s_v \frac{(1-a)^2}{(k-1)^2}\bigr)$ over $a \ge \frac{1}{k}$ gives $a^* = \frac{s_v}{s_v + (k-1)^2 l_v} \ge \frac{1}{k}$ precisely when $s_v \ge (k-1) l_v$ (i.e. $k l_v \le b_v$), with exact minimum $\frac{k^2 l_v s_v}{s_v + (k-1)^2 l_v}$. $\square$

### Global KKT Sum Obstruction `[OBSTRUCTED]` (Even on $5$-Regular Tournaments!)

A natural proof strategy for `(2.1)` at $k = 2$ is to sum the KKT water-filling formula over all $v \in V$ and hope $\sum_{v \in V} (e^{H_2^*}(v) - 2 d^+(v)) \ge 0$. **This fails even on regular tournaments:**
- **Counterexample (`W40` $T_{11}^{\mathrm{obs}}$ reversed, $11$v, $5$-regular tournament):**
  - At $v = 0$, $I_0 = \{1,2,3,4,5\}$, $S_0 = \{6,7,8,9,10\}$. The exact KKT decomposition has $C_0 = \{1,2,3,9,10\}$ ($\lambda = \frac{1}{2}$), $U_{3/5} = \{4,5\}$ ($\lambda = \frac{3}{5}$), and $L_{2/5} = \{6,7,8\}$ ($\lambda = \frac{2}{5}$, whose only walk-neighbors in $I_0$ are $\{4,5\}$). By Theorem 1(2) (and independently certified by exact rational Bellman–Ford DP),
    $$e^{H_2^*}(0) \;=\; 5 + 2\,\mathrm{HM}(2, 3) \;=\; 5 + \frac{24}{5} \;=\; \frac{49}{5} \;=\; 9.8 \;<\; 10 \;=\; 2 d^+(0)$$
    (and $e^{H_1^*}(0) \approx 9.898979 < 10$).
  - At every $v \in \{1, \dots, 10\}$, exact QP gives $e^{H_2^*}(v) = 10 = 2 d^+(v)$ (zero surplus!).
  - Hence the **exact uniform global sum** is $\sum_{v=0}^{10} (e^{H_2^*}(v) - 2 d^+(v)) = -\frac{1}{5} < 0$ (and $\sum_{v=0}^{10} (e^{H_1^*}(v) - 2 d^+(v)) \approx -0.101021 < 0$).
- **Contrast (`W34` $W_3^{(3)}$, $15$v, $3$-regular `QFree(2)`):** 9 vertices achieve $\frac{34}{5} = 6.8$ (`+0.8` surplus each), 6 vertices achieve $5.0$ (`-1.0` each), exact global sum $= +\frac{6}{5} > 0$.

---

## Section 3: Theorem 2 — Complete Refutation of Irregular Uniform-Time Rényi-2 `(2.1)` for ALL $k \ge 2$

This theorem **closes Slot 6 `Open 2` negatively for Rényi-2**, upgrades **`D54` (Rényi-2) from $k \ge 7$ down to ALL $k \ge 2$**, and demonstrates that uniform-time Rényi-2 fails even on unweighted, strongly connected, `TT-free`, `A_dom`-free, and 3-partite cyclic `QFree(2)` digraphs.

### Theorem 2 `[DISPROVED — ALL k ≥ 2]` (All-$k$ Refutation of Irregular Uniform-Time Rényi-2 `(2.1)`)

For every integer $k \ge 2$, there exists a finite, unweighted, strongly connected `QFree(k)` digraph $D_k$ such that EVERY vertex $v \in V(D_k)$ satisfies $\max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_2(\nu_{\gamma,v})} < k\, d^+(v)$:

1. **Part 2A ($k = 2$, Minimal 27-Vertex `TT-Free` & `A_dom`-Free Witness):**
   Let $G_2$ be the 5-vertex `QFree(2)` base digraph with arcs $0 \to 1 \to 2 \to 0$ and $2 \to 3 \to 4 \to 0$, and let $D_2 := G_2[3, 10, 5, 2, 7]$ be its unweighted blowup of order $N = 27$. Then $D_2$ is strongly connected, `QFree(2)`, **`TT-free`**, and **`A_dom`-free**, and exact zero-float rational $L_2$-transversal potentials certify on ALL 27 vertices:

   | Class $c$ | Size $w_c$ | $2 d^+(c)$ | Exact Rational KKT Dual $\lambda_c^*$ | Exact $e^{H_2^*}(c)$ | Exact Ratio $\frac{e^{H_2^*}(c)}{2 d^+(c)}$ |
   | :---: | :---: | :---: | :--- | :---: | :---: |
   | `0` | $3$ | $20$ | $\lambda(C_1) = \frac{1}{3},\ \lambda(C_2) = \frac{2}{3},\ \lambda(C_3) = \frac{7}{9},\ \lambda(C_4) = \frac{2}{9}$ | $\frac{176}{9} \approx 19.5556$ | **`44/45` ($\approx 0.977778$)** |
   | `1` | $10$ | $10$ | $\lambda(C_0) = \frac{4}{5},\ \lambda(C_2) = \lambda(C_4) = \frac{1}{5}$ | $\frac{48}{5} = 9.6$ | `24/25` ($0.960000$) |
   | `2` | $5$ | $10$ | $\lambda(C_1) = \frac{3}{13},\ \lambda(C_0) = \frac{10}{13}$ | $\frac{120}{13} \approx 9.2308$ | `12/13` ($\approx 0.923077$) |
   | `3` | $2$ | $14$ | $\lambda(C_2) = \frac{2}{3},\ \lambda(C_1) = \frac{1}{3}$ | $\frac{40}{3} \approx 13.3333$ | `20/21` ($\approx 0.952381$) |
   | `4` | $7$ | $6$ | $\lambda(C_3) = \frac{5}{7},\ \lambda(C_2) = \frac{2}{7}$ | $\frac{40}{7} \approx 5.7143$ | `20/21` ($\approx 0.952381$) |

   - **Exhaustive minimality:** Checking all $\binom{N-1}{4}$ integer blowups of $G_2$ for $5 \le N \le 26$ confirms $N = 27$ is the **smallest** unweighted $G_2$ blowup refuting Rényi-2. (Real-weight infimum on $G_2$: `0.947049`; minimum degree-ratio $\max_v \frac{d^+(v)}{d^-(v)}$ among $G_2$ Rényi-2 killers: $\approx 1.5725$.)
   - **Pure flow-bottleneck separation from `HM-PB(2)`:** At class `0`, $l_0 = w_2 + w_4 = 12$ and $s_0 = w_1 + w_3 = 12$, so **`HM-PB(2)` PASSES** with $2\,\mathrm{HM}(12, 12) = 24 > 20 = 2 d^+(0)$; yet the 2-walk incidence graph $E_0 = (C_1 \to C_2) \sqcup (C_3 \to C_4)$ splits into two mismatched blocks, dropping $e^{H_2^*}(0) = 2(\mathrm{HM}(10,5) + \mathrm{HM}(2,7)) = \frac{176}{9} < 20$!
   - **3-Partite Cyclic Refutation (`79v`):** On the 6-vertex 3-partite cyclic base $G_2^{(3)}$ ($V_0 = \{0,3\} \to V_1 = \{1,4\} \to V_2 = \{2,5\} \to V_0$; arcs $0\to 1\to 2\to 0$ and $2\to 3\to 4\to 5\to 0$), the unweighted blowup $G_2^{(3)}[8, 29, 12, 5, 17, 8]$ ($N = 79$) has exact rational $L_2$-cert $\max_v \frac{e^{H_2^*}}{2d^+} = \frac{696}{697} \approx 0.998565 < 1$ (real infimum `0.965076`).
   - **Exact Critical Rényi Order $\alpha_*(G_2)$:** Since each block of $G_2$ is complete bipartite $(A, B)$, Theorem 1(1) yields the closed-form value $e^{H_\alpha^*}(A, B) = 2\, M_{1-\alpha}(|A|, |B|)$. This refutes irregular uniform-time Rényi-$\alpha$ `(2.1)` at $k = 2$ for **every $\alpha > \alpha_*(G_2) \approx 1.6683$** (e.g., $\alpha = 1.75$ already achieves `0.990723 < 1` at $w = (1.534, 5.509, 2.654, 1.0, 3.937)$).

2. **Part 2B ($k = 3$, Exact 2,569-Vertex `HM-PB(3)` Refutation):**
   Let $A_3 := \mathrm{stair}(5; 2, 3; 2, 7)$ be the 35-vertex strongly connected `QFree(3)` staircase digraph ($z \in \mathbb{Z}_7$, $i \in \{0,\dots,4\}$; arcs $(z,i) \to (z,j)$ for $0 < j - i \le 2$ and $(z,i) \to (z+r, j)$ for $r \in \{1,2\}$, $j - i < 3$), with periodic class blowup weights $w = (165, 35, 100, 30, 37)$ repeated across $h = 7$ layers ($N = 7 \times 367 = 2,569$). Classes `0, 1, 2` fail `PB(3)` ($\lambda \equiv \frac{1}{3}$), while classes `3, 4` satisfy $3 l_v \le b_v$ and fail `HM-PB(3)` via exact rational 2-level $L_2$-potentials (Theorem 1(3)):
   $$\frac{e^{H_2^*}(c)}{3 d^+(c)} \;\le\; \bigl(0.998639,\; 0.998734,\; 0.999584,\; 0.999503,\; 0.999458\bigr) \qquad\implies\qquad \max_v \frac{e^{H_2^*}}{3 d^+} \;\le\; 0.9995839 \;<\; 1.$$

3. **Part 2C (ALL $k \ge 4$, 5-Line Zero-Case-Split Closed-Form Polynomial Proof):**
   For every integer $k \ge 4$, let $D_k$ be the unweighted blowup of `D21(1, k+1)` $= \mathrm{stair}(3; 1, 2; 1, k+1)$ ($3(k+1)$ base vertices, strongly connected and `QFree(k)`) with periodic integer weights $(a, f, b) := (20k - 1,\; 21,\; 20)$ repeated on all $k+1$ layers (total order $N = 20(k+1)(k+2)$, $W := a + f + b = 20(k + 2)$).

   *Proof (5 lines, zero case splits!):*
   By cyclic symmetry there are 3 vertex types (`E` $=0$, `F` $=1$, `L` $=2$) with exact parameters:
   - **Type `E`:** $d_E^+ = a + 2f = 20k + 41$, $b_E = k W = 20k^2 + 40k$, so $k d_E^+ - b_E = k > 0$ (`PB(k)` fails; $\lambda \equiv \frac{1}{k}$ certifies $e^{H_2^*} \le b_E < k d_E^+$).
   - **Type `F`:** $d_F^+ = b + W = 20k + 60$, $b_F = a + k W = 20k^2 + 60k - 1$, so $k d_F^+ - b_F = 1 > 0$ (`PB(k)` fails; $\lambda \equiv \frac{1}{k}$ certifies $e^{H_2^*} \le b_F < k d_F^+$).
   - **Type `L`:** $d_L^+ = W = 20k + 40$, $l_L = 2f + b = 62$, $b_L = a + f + k W = 20k^2 + 60k + 20$, and $s_L = b_L - l_L = 20k^2 + 60k - 42$. Check $b_L - k l_L = 20k^2 - 2k + 20 > 0$ for all $k \ge 4$, so Theorem 1(3) applies. Setting $t := k - 4 \ge 0$, exact polynomial expansion yields:
     $$d_L^+\bigl(s_L + (k-1)^2 l_L\bigr) - k l_L s_L \;=\; 400 t^3 + 3080 t^2 + 5884 t + 656 \;>\; 0 \qquad (\forall\, k \ge 4).$$
   Hence by Theorem 1(3), $e^{H_2^*}(L) \le \frac{k^2 l_L s_L}{s_L + (k-1)^2 l_L} < k d_L^+$. $\square$

   *(Compact $k = 4$ witness: `D21(1, 5)` with $w = (59, 16, 15)$ has order $N = 450$ and exact rational $L_2$-cert ratios $(\frac{90}{91}, \frac{419}{420}, \frac{36472}{36495})$, $\max = 0.999370 < 1$.)*

---

## Section 4: Theorem 3 — Sharpening `D54` & `D42`: Irregular Shannon `(2.1)` & Unweighted `GM-PB(k)` Refuted at $k = 6$

Recall that for any $k \ge 2$ and any vertex $v$ with $k l_v \le b_v$ ($l_v = w(I_D(v))$, $s_v = w(B_k^-(v)) - l_v$), setting $z_u := \bigl(\frac{s_v}{(k-1)l_v}\bigr)^{(k-1)/k}$ on $I_D(v)$ and $z_u := \bigl(\frac{(k-1)l_v}{s_v}\bigr)^{1/k}$ on $B_k^-(v) \setminus I_D(v)$ satisfies $\prod_{t=0}^{k-1} z_{w_t} \ge 1$ on every $k$-walk (since $w_{k-1} \in I_D(v)$ and $z|_{I} \ge z|_{B\setminus I}$), so Theorem 1(1) ($\alpha = 1$) gives the exact `GM-PB(k)` ceiling:
$$\max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_1^{(w)}(\nu_{\gamma,v})} \;\le\; k\, l_v^{1/k} \left(\frac{s_v}{k-1}\right)^{(k-1)/k}.$$

### Theorem 3 `[DISPROVED — ALL k ≥ 6]` (Exact Integer Refutation of Irregular Shannon `(2.1)` & Unweighted `GM-PB(6)`)

1. **Exact $k = 6$ Witness (`11,248` vertices):** Let $A_6 := \mathrm{stair}(7; 3, 4; 3, 19)$ ($133$ base vertices, strongly connected, `QFree(6)`), with periodic integer class blowup weights $w = (314, 58, 26, 125, 28, 31, 10)$ repeated across $h = 19$ layers ($N = 19 \times 592 = 11,248$). Then:
   - **Classes `0, 1, 2, 3`** strictly fail `PB(6)` ($b_v < 6 d^+(v)$), with ratios `0.9988751`, `0.9979985`, `0.9523316`, `0.9985547`;
   - **Classes `4, 5, 6`** satisfy $6 l_v \le b_v$ and strictly fail the exact integer `GM-PB(6)` inequality $l_v s_v^5 < 5^5 (d^+(v))^6$, with ceiling ratios `0.9987105`, `0.9985037`, `0.9972672`.
   - Hence EVERY vertex of this 11,248-vertex unweighted SC `QFree(6)` digraph satisfies $\max_\gamma e^{H_1(\nu_{\gamma,v})} \le 0.9988751 \cdot 6 d^+(v) < 6 d^+(v)$.
2. **Ledger Upgrade:** Combined with `D54` ($k \ge 7$), this **disproves Irregular Uniform-Time Shannon `(2.1)` for ALL $k \ge 6$** (sharpening `D54` from $k \ge 7 \to k \ge 6$) and **disproves Unweighted `GM-PB(k)` for ALL $k \ge 6$** (sharpening `D42` from $k \ge 8 \to k \ge 6$).
3. **Exact Surviving Open Frontier `[OPEN]`:** Irregular Uniform-Time Shannon `(2.1)` remains **OPEN for $k \in \{2, 3, 4, 5\}$** (`0` violations across all benchmarks and adversarial SA; `GM-PB(5)` on `stair` bottomed at `1.00142`, and `HM-PB(2)`/`GM-PB(2)` had `0` violations with minimum `1.000000`). Proving $k = 2$ Shannon `(2.1)` immediately closes **Unrestricted `LiteralCH3`**!

---

## Section 5: Theorem 4 — Unconditional All-$k$ $k$-Shortcut-Free & `TT-Free` `QFree(2)` Irregular Shannon `(2.1)` & Eulerian $\tau^*$ Closures

A digraph $D = (V, A)$ is **$k$-shortcut-free** if for every $v \in V$, the exact-distance backward reach sets $R_1^-(v), R_2^-(v), \dots, R_k^-(v)$ are pairwise disjoint (where $R_t^-(v) := \{u \in V : \exists \text{ directed } t\text{-walk } u \to \dots \to v\}$). Note:
- Every $k$-shortcut-free digraph is automatically `QFree(k)` (if $v \in R_t^-(v)$ for some $t \le k$, take $t$ minimal; Wait — more precisely, $k$-shortcut-free + `QFree(k)` is equivalent to $R_1^-(v), \dots, R_k^-(v)$ pairwise disjoint AND $v \notin \bigcup_{t=1}^k R_t^-(v)$; in fact, at $k = 2$, $R_1^-(v) \cap R_2^-(v) = \emptyset$ is **literally `TT-free`** — no transitive triples $x \to y \to v$ with $x \to v$!).
- For ALL $k \ge 2$, every **$(k+1)$-partite cyclic digraph** ($V = V_0 \sqcup \dots \sqcup V_k$, arcs only $V_r \to V_{r+1 \bmod (k+1)}$) is $k$-shortcut-free and `QFree(k)`.

### Theorem 4 `[PROVED — 100% SELF-CONTAINED, LEAN-READY]` (All-$k$ $k$-Shortcut-Free & `TT-Free` Closures)

1. **Part 4A (All-$k$ Weighted $k$-Shortcut-Free Irregular Shannon `(2.1)`):** Let $(D, w)$ be ANY finite $k$-shortcut-free digraph ($k \ge 1$) with arbitrary positive weights $w \in \mathbb{R}_{>0}^V$. Then there exists $v \in V$ such that:
   $$\max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_1^{(w)}(\nu_{\gamma,v})} \;\ge\; k\, d_w^+(v).$$
   In particular, **every finite weighted `TT-free` `QFree(2)` digraph** and **every finite weighted $(k+1)$-partite cyclic digraph** (for every $k \ge 2$) satisfies irregular weighted Shannon `(2.1)` (and hence weighted `PB(k)` and Sullivan-$k$).

2. **Part 4B (Exact Master Balance Identity on General Finite Strongly Connected Weighted Digraphs):** For ANY finite strongly connected weighted digraph $(D, w)$ and ANY $k \ge 1$, let $P(u, v) := \frac{w_v}{d_w^+(u)}\mathbf{1}_{u\to v}$ be the forward weighted-uniform Markov kernel, $\pi$ its unique stationary distribution ($\pi P = \pi$), $P^*(v, u) := \frac{\pi_u P(u,v)}{\pi_v}$ the time-reversed kernel, $\gamma_v \in \Delta(\mathcal{H}_k^-(v))$ the $k$-step backward Markov walk from $v$ under $P^*$, and $(X_{-k}, \dots, X_0, \dots, X_k, T)$ the stationary chain with independent $T \sim \mathrm{Unif}\{1, \dots, k\}$. Then:
   $$\sum_{v \in V} \pi_v \log\frac{\exp\!\bigl(H_1^{(w)}(\nu_{\gamma_v, v})\bigr)}{k\, d_w^+(v)} \;=\; \frac{1}{k}\sum_{t=2}^k I_\Pi(X_{t-1}; X_t \mid X_0) \;-\; H_\Pi(T \mid X_{-T}, X_0).$$

3. **Part 4C (Strict Separation of Shannon vs. Rényi-2):** Theorem 4A unconditionally closes $G_2[3,10,5,2,7]$ (`TT-free`, explicit Markov surplus $= +0.088554$, $\max e^{H_1}/(2d^+) = 1.159962 \ge 1$) and $G_2^{(3)}[8,29,12,5,17,8]$ (`3-partite cyclic`, explicit Markov surplus $= +0.080200$, $\max e^{H_1}/(2d^+) = 1.171657 \ge 1$), both of which refute uniform-time Rényi-2 by Theorem 2A!

4. **Part 4D (4-Line Min-In-Degree $\tau^*$ & All-$k$, All-$d$ Weighted-Eulerian `HallPred` Closure):** Let $(D, w)$ be ANY finite $k$-shortcut-free weighted digraph with $d_w^-(u) > 0$ for all $u \in V$, and pick $v^* \in \arg\min_{u \in V} d_w^-(u)$. Then:
   $$\tau^*(\mathcal{H}_k^-(v^*)) \;=\; d_w^-(v^*).$$
   Consequently, **every weighted-Eulerian ($d_w^+ = d_w^-$) $k$-shortcut-free digraph** — including **all irregular Eulerian `TT-free` `QFree(2)` digraphs** and **all weighted-Eulerian $(k+1)$-partite cyclic digraphs of arbitrary degree $d \ge 1$** — satisfies the ENTIRE `(2.1)` hierarchy (including `HallPred(v*)` / $\tau^*$) at $v^*$:
   $$|B_k^-(v^*)|_w \;\ge\; \max_\gamma e^{H_1^{(w)}} \;\ge\; \max_\gamma e^{H_2^{(w)}} \;\ge\; k\,\tau^*(\mathcal{H}_k^-(v^*)) \;=\; k\, d_w^+(v^*).$$

*Proof of Theorem 4:*
- **Part 4B (Exact Master Balance Identity, 8 lines):**
  By the chain rule for joint weighted entropy (base measure $w$ on $X_{-T}$, counting measure on $T$):
  $$H_1^{(w)}(X_{-T} \mid X_0) + H_\Pi(T \mid X_{-T}, X_0) \;=\; H_1^{(w)}(X_{-T}, T \mid X_0) \;=\; \log k + \frac{1}{k}\sum_{t=1}^k H_1^{(w)}(X_{-t} \mid X_0).$$
  For every $t \ge 1$, letting $p_t(u, v) := \pi_u P^t(u, v) = \pi_v (P^*)^t(v, u)$, stationarity gives:
  $$H_1^{(w)}(X_{-t} \mid X_0) = -\sum_{u,v} p_t(u,v)\log\frac{\pi_u P^t(u,v)}{\pi_v w_u} = -\sum_{u,v} p_t(u,v)\log\frac{P^t(u,v)}{w_v} - \sum_u \pi_u\log\frac{\pi_u}{w_u} + \sum_v \pi_v\log\frac{\pi_v}{w_v} = H_1^{(w)}(X_t \mid X_0).$$
  Since $P(u, v) / w_v = 1 / d_w^+(u)$ for $u \to v$, we have $H_1^{(w)}(X_1 \mid X_0) = \sum_u \pi_u \log d_w^+(u)$, and by the Markov property $X_0 \to X_{t-1} \to X_t$, $H_1^{(w)}(X_t \mid X_{t-1}, X_0) = H_1^{(w)}(X_t \mid X_{t-1}) = \sum_u \pi_u \log d_w^+(u)$. Subtracting $\log k + \sum_v \pi_v \log d_w^+(v)$ from both sides yields:
  $$\sum_{v \in V} \pi_v \log\frac{\exp\!\bigl(H_1^{(w)}(\nu_{\gamma_v, v})\bigr)}{k\, d_w^+(v)} \;=\; \frac{1}{k}\sum_{t=2}^k \Bigl(H_1^{(w)}(X_t \mid X_0) - H_1^{(w)}(X_t \mid X_{t-1}, X_0)\Bigr) - H_\Pi(T \mid X_{-T}, X_0) \;=\; \frac{1}{k}\sum_{t=2}^k I_\Pi(X_{t-1}; X_t \mid X_0) - H_\Pi(T \mid X_{-T}, X_0). \quad\square$$
- **Part 4A (2 lines from 4B):** Pass to any terminal SCC $C \subseteq V$ (which has no outgoing arcs to $V \setminus C$, so $d_{D[C],w}^+(v) = d_{D,w}^+(v)$ and $\mathcal{H}_{k,D[C]}^-(v) \subseteq \mathcal{H}_{k,D}^-(v)$ for every $v \in C$). If $|C| = 1$ then $d_w^+(v) = 0$ (trivial). Otherwise $D[C]$ is strongly connected and $k$-shortcut-free, so $R_1^-(v), \dots, R_k^-(v)$ are pairwise disjoint; hence $(X_{-T}, X_0)$ uniquely determines $T$, giving $H_\Pi(T \mid X_{-T}, X_0) = 0$. Since $I_\Pi(X_{t-1}; X_t \mid X_0) \ge 0$ (by concavity of $H_1^{(w)}$), Part 4B gives $\sum_{v \in C} \pi_v \log\frac{e^{H_1^{(w)}(\nu_{\gamma_v,v})}}{k d_w^+(v)} \ge 0$, so at least one $v \in C$ achieves $e^{H_1^{(w)}(\nu_{\gamma_v,v})} \ge k d_w^+(v)$. $\square$
- **Part 4D (4 lines):** Let $d_* := d_w^-(v^*) = \min_{u \in V} d_w^-(u) > 0$, and let $Q(u, z) := \frac{w_z}{d_w^-(u)} \mathbf{1}_{z \to u}$ be the backward weighted-uniform Markov kernel. For every $t \ge 1$ and every $u \in V$,
  $$Q^t(v^*, u) \;=\; \sum_{y : u \to y} Q^{t-1}(v^*, y)\,\frac{w_u}{d_w^-(y)} \;\le\; \frac{w_u}{d_*} \sum_{y \in V} Q^{t-1}(v^*, y) \;=\; \frac{w_u}{d_*}$$
  (with $Q^0(v^*, y) = \mathbf{1}_{y = v^*}$). Let $\gamma \in \Delta(\mathcal{H}_k^-(v^*))$ be the $k$-step backward walk under $Q$. Since $R_1^-(v^*), \dots, R_k^-(v^*)$ are pairwise disjoint, every $u \in B_k^-(v^*)$ has $Q^t(v^*, u) > 0$ for AT MOST ONE $t \in \{1, \dots, k\}$. Hence $\nu_{\gamma, v^*}(u) = \frac{1}{k}\sum_{t=1}^k Q^t(v^*, u) \le \frac{w_u}{k d_*}$, giving $k\,\tau^*(\mathcal{H}_k^-(v^*)) = \max_\gamma e^{H_\infty^{(w)}(\nu_{\gamma,v^*})} \ge k d_*$, while $I_D(v^*)$ is a $1$-transversal of weight $d_*$, so $\tau^*(\mathcal{H}_k^-(v^*)) = d_w^-(v^*)$. $\square$

**Diagnostic on Transitive Triples (Theorem 4B):** On the 5-vertex regular tournament $C_5^{1,2}$, Theorem 4B evaluates to `-0.06540602 = +0.17328680 - 0.23869281` (exact to `1e-12`). Thus **transitive-triple time-confusion** $H_\Pi(T \mid X_{-T}, X_0)$ is the SOLE obstruction preventing the memoryless 1-step forward Markov chain from closing general `QFree(2)`! (Of course on $C_5^{1,2}$, optimal $\gamma^*$ avoids transitive-triple self-overlap and achieves $e^{H_1^*} = 4 = 2 d^+$.)

---

## Section 6: Theorem 5 — Adaptive Time-Weighted $\theta \in \Delta_k$ Rényi-2 `(2.1-θ)`: Complete Repair, Tournament Closures, & Cross-Layer Pinch

For a walk distribution $\gamma \in \Delta(\mathcal{H}_k^-(v))$ and a **vertex-adaptive time-weight vector** $\theta \in \Delta_k$ ($\theta_t \ge 0$, $\sum_{t=1}^k \theta_t = 1$), define the $\theta$-weighted marginal
$$\nu_{\gamma,v}^{(\theta)}(u) \;:=\; \sum_{W = (w_0,\dots,w_{k-1}) \in \mathcal{H}_k^-(v)} \gamma(W) \sum_{t=1}^k \theta_t\, \mathbf{1}_{w_{k-t} = u}.$$
Because $\operatorname{supp}(\nu_{\gamma,v}^{(\theta)}) \subseteq B_k^-(v)$, we STILL have $|B_k^-(v)|_w \ge \max_{\theta,\gamma} e^{H_1^{(w)}(\nu_{\gamma,v}^{(\theta)})} \ge \max_{\theta,\gamma} e^{H_2^{(w)}(\nu_{\gamma,v}^{(\theta)})}$ — so proving $\exists v,\; \max_{\theta,\gamma} e^{H_2^{(w)}(\nu_{\gamma,v}^{(\theta)})} \ge k d_w^+(v)$ (`(2.1-θ)`) **still immediately implies weighted `PB(k)` and Unrestricted `LiteralCH3` at $k = 2$!**

### Theorem 5 `[PROVED — LEAN-READY]` (Adaptive-$\theta$ AM-Upgrade, Repair, Tournaments, & Cross-Layer Pinch)

1. **Part 5A (Exact AM-Upgrade Identity & Duality):** For every $k \ge 1$, $v \in V$, $w > 0$:
   $$\max_{\theta \in \Delta_k,\, \gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_2^{(w)}(\nu_{\gamma,v}^{(\theta)})} \;=\; \max_{\theta \in \Delta_k} \min_{\lambda \in \mathbb{R}_{\ge 0}^{B_k^-(v)}} \left\{ \sum_{u \in B_k^-(v)} w_u \lambda_u^2 \;:\; \sum_{t=1}^k \theta_t \lambda_{w_{k-t}} \ge 1 \;\;\forall\, W \in \mathcal{H}_k^-(v) \right\}.$$
   Whenever $R_1^-(v), \dots, R_k^-(v)$ are pairwise disjoint (every $k$-shortcut-free vertex), let $p_t$ be the layer-$t$ marginal of $\gamma$. Optimizing over $\theta \in \Delta_k$ upgrades the harmonic mean to the **EXACT ARITHMETIC SUM**:
   $$\max_{\theta \in \Delta_k} e^{H_2^{(w)}(\nu_{\gamma,v}^{(\theta)})} \;=\; \max_{\theta \in \Delta_k} \left(\sum_{t=1}^k \theta_t^2\, e^{-H_2^{(w)}(p_t)}\right)^{-1} \;=\; \sum_{t=1}^k e^{H_2^{(w)}(p_t)},$$
   achieved uniquely at $\theta_t^* = e^{H_2^{(w)}(p_t)} / \sum_{j=1}^k e^{H_2^{(w)}(p_j)}$. At $k = 2$ (disjoint $I_v, S_v$), $\max_{\theta,\gamma} e^{H_2^{(w)}(\nu_{\gamma,v}^{(\theta)})} = |B_2^-(v)|_w$ if and only if normalized proportional Hall holds ($\forall X \subseteq I_v,\; \frac{w(I_D(X)\cap S_v)}{w(S_v)} \ge \frac{w(X)}{w(I_v)}$).

2. **Part 5B (100% Repair of ALL Uniform-Time Killers $k = 2..16$ & `W40` $T_{11}^{\mathrm{obs}}$):**
   Adaptive-$\theta$ Rényi-2 repairs every single counterexample of Theorems 2–3, `D54`, and `W40`, with `0` violations across standard and extreme-pinch SA (`min = 1.010272` at $k = 2$):

   | Killer Instance | $k$ | Uniform-Time Rényi-2 | Explicit $\theta \in \Delta_k$ | Adaptive-$\theta$ Rényi-2 | Status |
   | :--- | :---: | :---: | :--- | :---: | :---: |
   | $G_2[3,10,5,2,7]$ (`27v`, Thm 2A) | 2 | `0.97778` (FAIL) | `(0.25, 0.75)` | **`1.47692`** | **REPAIRED** |
   | $G_2^{(3)}[8,29,12,5,17,8]$ (`79v`, Thm 2A) | 2 | `0.99857` (FAIL) | `(0.30, 0.70)` | **`1.20557`** | **REPAIRED** |
   | `W40` $T_{11}^{\mathrm{obs}}$ rev. $v=0$ ONLY | 2 | `0.98000` (FAIL) | `(0.00, 1.00)` | **`1.00000`** | **REPAIRED** |
   | `stair(5;2,3;2,7)` (`2,569v`, Thm 2B) | 3 | `0.99864` (FAIL) | `(0.18, 0.41, 0.41)` | **`1.13789`** | **REPAIRED** |
   | `D21(1,5)` $w=(59,16,15)$ (`450v`, Thm 2C) | 4 | `0.98901` (FAIL) | `(0.10, 0.30, 0.30, 0.30)` | **`1.15330`** | **REPAIRED** |
   | `D21(1,6)` $w=(99,21,20)$ (Thm 2C) | 5 | `0.99291` (FAIL) | `(0.08, 0.23, 0.23, 0.23, 0.23)` | **`1.09571`** | **REPAIRED** |
   | `stair(7;3,4;3,19)` (`11,248v`, Thm 3) | 6 | `0.99888` (FAIL) | `(0.10, 0.18, ..., 0.18)` | **`1.01417`** | **REPAIRED** |
   | `D21(5,36)` $w=(139,101,20)$ (`D54`) | 7 | `0.94313` (FAIL) | `(0.075, 0.925/6, ...)` | **`1.01073`** | **REPAIRED** |

3. **Part 5C (Unconditional Tournament Closures & Exact Weighted Half-Hall Lemma):**
   - **(1) ALL Irregular (Non-Regular) Finite Unweighted Tournaments:** Every finite non-regular unweighted tournament $T$ of order $n$ satisfies adaptive-$\theta$ Rényi-2 `(2.1-θ)` at EVERY maximum-in-degree vertex $v^* \in \arg\max_v d^-(v)$ via $\theta = (0, 1)$!
     - *Proof (5 lines):* Since $T$ is non-regular, $d^-(v^*) > \frac{n-1}{2}$; by integrality, $d^-(v^*) \ge \frac{n+1}{2}$ (if $n$ odd) or $\frac{n}{2}$ (if $n$ even), so in both parities $2 d^+(v^*) = 2(n - 1 - d^-(v^*)) \le n - 2$. If $d^+(v^*) = 0$, trivial. Otherwise $v^*$ is a reverse king ($O_T(v^*) \subseteq R_2^-(v^*)$, since if $I_T(v^*) \to x$ then $d^-(x) \ge d^-(v^*) + 1$, contradiction), and the subtournament $T[I_T(v^*)]$ has at most one sink, so every other vertex of $I_T(v^*)$ also lies in $R_2^-(v^*)$. Thus $|R_2^-(v^*)| \ge (n - 1) - 1 = n - 2 \ge 2 d^+(v^*)$. Taking $\theta = (0, 1)$ and choosing one 2-walk $x \to y_x \to v^*$ uniformly over $x \in R_2^-(v^*)$ yields $e^{H_2(\nu^{(0,1)})} = |R_2^-(v^*)| \ge 2 d^+(v^*)$. $\square$
     - *Regular-Tournament Module Dichotomy:* On a $d$-regular tournament ($n = 2d + 1$), if ANY vertex $v$ has sink-free $T[I_T(v)]$, then $|R_2^-(v)| = 2d = 2 d^+(v)$ immediately via $\theta = (0, 1)$. Otherwise every $v$ has a unique sink $f(v)$ of $T[I_T(v)]$; then $f$ is a **bijection** (if $f(u) = f(v) = z$ and $u \to v$, then $u \in I_T(v) \implies u \to z$, contradicting $z \to u$), and every cycle $C$ of $f$ is a **homogeneous regular module** of $T$ (for any $x \notin C$, $x \to v \in C \implies x \in I_T(v) \implies x \to f(v)$, propagating around $C$)! *(Note: individual vertices in such tournaments can still fail `HallPred`, e.g., $T_{11}^{\mathrm{obs}}[C_3]$ at $n = 33, d = 16$.)*
   - **(2) Exact Weighted Half-Hall Lemma & Unconditional Floors on ALL Weighted Tournaments $(T, w)$:**
     Let $v^* \in \arg\max_{u \in V} \bigl(d_w^-(u) + \frac{1}{2} w_u\bigr)$, $I := I_T(v^*)$, $O := O_T(v^*)$. Then $d_w^-(v^*) \ge d_w^+(v^*)$ unconditionally, and for EVERY nonempty subset $X \subseteq O$:
     $$w\bigl(O_T(X) \cap I\bigr) \;\ge\; \frac{1}{2} w(X) + \frac{1}{2} w_{v^*} \;>\; \frac{1}{2} w(X).$$
     *Proof (6 lines):* $\sum_{x \in X} w_x (d_{T[X],w}^-(x) + \frac{1}{2} w_x) = \frac{1}{2} w(X)^2$, so some $x_0 \in X$ has $d_{T[X],w}^-(x_0) + \frac{1}{2} w_{x_0} \ge \frac{1}{2} w(X)$. Since $v^* \to x_0$ and every $y \in I \setminus N_I(X)$ beats $x_0$, maximality of $v^*$ gives $w(I) + \frac{1}{2} w_{v^*} \ge d_w^-(x_0) + \frac{1}{2} w_{x_0} \ge w_{v^*} + w(I) - w(N_I(X)) + \frac{1}{2} w(X)$, hence $w(N_I(X)) \ge \frac{1}{2} w(X) + \frac{1}{2} w_{v^*}$. $\square$
     - *Immediate Unconditional Floors at $v^*$:* Weighted Hall gives a flow $\gamma_O$ from $O$ to $I$ with $p_O(x) = \frac{w_x}{w(O)}$ and $p_I(y) \le \frac{2 w_y}{w(O)}$, yielding unconditionally on **EVERY finite weighted tournament**:
       - Uniform-time Rényi-2 ($\theta_1 = \frac{1}{2}$): $e^{H_2^{(w)}} \ge \frac{4}{3}\, d_w^+(v^*)$;
       - Uniform-time Shannon ($\theta_1 = \frac{1}{2}$): $e^{H_1^{(w)}} \ge \sqrt{2}\, d_w^+(v^*)$;
       - Adaptive-$\theta$ Rényi-2 ($\theta_1 = \frac{1}{3}$): $e^{H_2^{(w)}} \ge \frac{3}{2}\, d_w^+(v^*)$;
       - **Full $2 d_w^+(v^*)$ closure** whenever $T[I]$ has no sink ($\theta = (0,1)$), $d_w^-(v^*) - w(y_0) \ge d_w^+(v^*)$ ($\theta = (0,1)$), or $d_w^-(v^*) \ge 2 d_w^+(v^*)$ ($\theta = (1,0)$).

4. **Part 5D (Cross-Layer Pinch Obstruction Formula — Strictly Stronger Than `PB(2)` Locally):**
   Adaptive-$\theta$ Rényi-2 `(2.1-θ)` is **strictly stronger than `PB(2)` vertex-by-vertex**. Suppose $v$ has only two 2-walks $x_2 \to z \to v$ and $z \to x_1 \to v$ pinched through a shared cross-layer vertex $z \in I_v \cap R_2^-(v)$ of weight $w_z = \epsilon \ll w_{x_1}, w_{x_2}$. For ANY $(\theta, \gamma)$ with $\theta = (\theta_1, \theta_2)$ and walk weights $(1-p, p)$:
   $$m_{x_1} = \theta_1 p, \qquad m_{x_2} = \theta_2 (1 - p), \qquad m_z = \theta_1(1-p) + \theta_2 p \;\ge\; 2\sqrt{\theta_1\theta_2 p(1-p)} \;=\; 2\sqrt{m_{x_1} m_{x_2}}!$$
   As $\epsilon \to 0^+$, $m_z$ must vanish to keep $m_z^2 / \epsilon$ bounded, forcing $\min(m_{x_1}, m_{x_2}) \to 0$ and capping $\max_{\theta,\gamma} e^{H_2^{(w)}} \le \max_{\theta,\gamma} e^{H_1^{(w)}} \to \max(w_{x_1}, w_{x_2}) \ll w_{x_1} + w_{x_2} = |B_2^-(v)|_w$.
   - *Verified witness:* 4-vertex weighted tournament ($0 \to 2$, $1 \to \{0,2\}$, $2 \to 3$, $3 \to \{0,1\}$) with $w = (10000, 10000, 9000, 1)$: at $v = 0$, $|B_2^-(0)|_w = 19001 > 18000 = 2 d_w^+(0)$, yet $\max_{\theta,\gamma} e^{H_2^{(w)}}(0) = 10001.0 \ll 18000$ (while king $v = 2$ easily passes at $20000.0 \gg 2$)!

---

## Section 7: Wall & Disproof Ledger Audit (`W01`–`W51`, `D01`–`D57`)

| Ledger ID | Relation to Wave 12 Slot 2A Findings |
| :--- | :--- |
| **`D54`** (Slot 6: irregular $\tau^*$ fails $k \ge 2$; irregular Rényi-2 & Shannon fail $k \ge 7$) | **SHARPENED TWICE:** Irregular Rényi-2 `(2.1)` is now **`[DISPROVED]` for ALL $k \ge 2$** (Theorem 2); Irregular Shannon `(2.1)` is now **`[DISPROVED]` for ALL $k \ge 6$** (Theorem 3). Only $k \in \{2,3,4,5\}$ Shannon `(2.1)` and all-$k$ adaptive-$\theta$ `(2.1-θ)` survive! |
| **`D42`** (unweighted `GM-PB(k)` fails $k \ge 8$) | **SHARPENED:** Unweighted `GM-PB(k)` is now **`[DISPROVED]` for ALL $k \ge 6$** via 11,248v `stair(7;3,4;3,19)` (Theorem 3), and unweighted `HM-PB(k)` is **`[DISPROVED]` for ALL $k \ge 3$** via 2,569v `stair(5;2,3;2,7)` & `D21(1,k+1)` (Theorem 2B–2C). |
| **`W40`** ($T_{11}^{\mathrm{obs}}$ $5$-regular tournament fails `HallPred` at $v=0$) | **NEW WALL DISCOVERED:** On $T_{11}^{\mathrm{obs}}$ reversed, $e^{H_2^*}(0) = \frac{49}{5} < 10$ and $e^{H_2^*}(1..10) = 10$, obstructing the uniform global KKT sum ($\sum_v (e^{H_2^*}(v) - 2d^+(v)) = -\frac{1}{5} < 0$) even on $5$-regular tournaments. **Escaped** by adaptive-$\theta$ ($\theta = (0,1)$ gives `10.0` at $v=0$). |
| **`W34`** ($W_3^{(3)}$ 15v $3$-reg `QFree(2)`) | **Confirmed pass** with positive uniform global KKT sum $+\frac{6}{5} > 0$ (`34/5` on 9 vertices, `5` on 6 vertices). |
| **`W42` / `W43`** (skew-`OAI` & portal obstructions) | All `D21`, `D30` 144v, `D31` 28v, and `W43 §5` portals passed even uniform-time Rényi-2 (`min = 1.000429`). |
| **`V55`** (Slot 6 `(2.1)` hierarchy) | **Upgraded:** Unified Rényi-$\alpha$ duality (Theorem 1), `TT-free` / $k$-shortcut-free unconditional Shannon & Eulerian $\tau^*$ closures (Theorem 4), and adaptive-$\theta$ AM-upgrade + tournament closures (Theorem 5). |
| **New Walls / Dead Ends Logged** | (1) **Flow-bottleneck separation** at $k=2$: `HM-PB(2)` holds on $G_2[3,10,5,2,7]$ ($12 > 10$) while Rényi-2 fails ($\frac{44}{45} < 1$); (2) **Transitive-triple time-confusion** $H_\Pi(T \mid X_{-T}, X_0)$ is the exact barrier to 1-step Markov Shannon proofs on general `QFree(2)` (Theorem 4B); (3) **Cross-layer pinch** $m_z \ge 2\sqrt{m_{x_1} m_{x_2}}$ separates adaptive-$\theta$ Rényi-2 from `PB(2)` locally (Theorem 5D); (4) **Regular-tournament module barrier**: all-sink regular tournaments like $T_{11}^{\mathrm{obs}}[C_3]$ ($n=33, d=16$) evade $\theta=(0,1)$ at individual vertices. |

---

## Section 8: Lean-Ready Formalization Blueprint & Deterministic Replay

### Recommended Next Lean Modules (Zero-Sorry, Elementary Finite Sums Only)
1. **`LeanCH/DATG/RenyiWalkDuality.lean`** — Theorem 1(1) ($\alpha = 2$ Cauchy–Schwarz 3-line proof & $\alpha = 1$ Gibbs–Jensen 4-line proof), Theorem 1(3) (`HM-PB(k)` ceiling), and Theorem 2C (5-line polynomial proof refuting irregular Rényi-2 for all $k \ge 4$, plus `decide`/rational certificate for 27v $G_2[3,10,5,2,7]$ at $k = 2$).
2. **`LeanCH/DATG/ShortcutFreeShannonPB.lean`** — Theorem 4A & 4B (10-line Forward-Markov reversal proof of irregular weighted Shannon `(2.1)` & weighted `PB(k)` for ALL $k$-shortcut-free digraphs, including all `TT-free` `QFree(2)` and all $(k+1)$-partite cyclic digraphs) + Theorem 4D (4-line min-in-degree $\tau^*$ & weighted-Eulerian `HallPred` closure for all $k \ge 2, d \ge 1$).
3. **`LeanCH/DATG/AdaptiveThetaTournament.lean`** — Theorem 5A (AM-upgrade), Theorem 5C(1) (5-line proof closing all irregular unweighted tournaments via $\theta = (0,1)$), and Theorem 5C(2) (6-line Exact Weighted Half-Hall Lemma + $\frac{4}{3} / \sqrt{2} / \frac{3}{2}$ weighted tournament floors).

### Exact Surviving Strategic Targets for Unrestricted `CH(3)` (Goal 10)
With irregular uniform-time Rényi-2 **completely refuted for all $k \ge 2$**, the walk-hypergraph covariance attack on Unrestricted `LiteralCH3` (`PB(2)`) now narrows cleanly to **two sharp surviving conjectures** (both verified with `0` violations across every benchmark and extreme-pinch SA):
1. **Conjecture A (`[OPEN]` — Irregular Uniform-Time Shannon `(2.1)` at $k = 2$):** $\exists v,\; \max_\gamma e^{H_1^{(w)}(\nu_{\gamma,v})} \ge 2 d_w^+(v)$ on every weighted `QFree(2)` digraph. *(Already proved for all `TT-free` `QFree(2)` by Theorem 4A; closing general `QFree(2)` requires replacing the 1-step Markov walk in Theorem 4B by a 2-step / non-backtracking walk that suppresses $H_\Pi(T \mid X_{-T}, X_0)$ on transitive triples!)*
2. **Conjecture B (`[OPEN]` — Adaptive Time-Weighted $\theta \in \Delta_k$ Rényi-2 `(2.1-θ)` for all $k \ge 2$):** $\exists v,\; \max_{\theta,\gamma} e^{H_2^{(w)}(\nu_{\gamma,v}^{(\theta)})} \ge k d_w^+(v)$ on every weighted `QFree(k)` digraph. *(Repairs 100% of all uniform-time killers $k=2..16$ and closes all irregular unweighted tournaments; also **uniform-time Rényi-2 remains completely open** on regular, out-regular, in-regular, Eulerian, and tournament classes!)*

### Deterministic Replay Command
```powershell
python -u -B -W error c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\wave12_t2a_irregular_renyi2_k2_ch3\verify_t2a_irregular_renyi2_k2.py
```
Expected result: `ALL VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS, ~5.0s).`
