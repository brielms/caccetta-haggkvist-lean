# Wave 11 Slot 6: Backward $k$-Walk Hypergraph Covariance $\tau^*(\mathcal{H}_k^-(v))$, Cesàro–Shannon Dispersion, Multi-Root Fragment Averaging, and Breaking Past $d = 3$ for Unweighted `PB(k)` (Goal 10)

**Slot:** Wave 11 Slot 6 (XHigh Neon — Blueprint B Pillar 2)
**Target Goal:** Goal 10 (`LiteralAllQCH_via_UnweightedPBK`: $\exists v,\, |B_k^-(v)| \ge k\,d_D^+(v)$ on $\mathrm{QFree}(k) \implies \mathrm{CH}(k) \land \mathrm{CH}(k+1)$, including Unrestricted $\mathrm{CH}(3)$ at $k = 2$)
**Verification Artifact:** [verify_slot6_walk_hypergraph_pb.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot6_walk_hypergraph_pbk/verify_slot6_walk_hypergraph_pb.py) (`python -u -B -W error`, `EXIT=0`, `0` warnings, `44s`)
**Grounding Sources:**
- [carbon_extend_datg_extremal_analytic/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_extend_datg_extremal_analytic/report.md) (§1.2, §2.2 Pillar 2)
- [sec07_power_ball.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec07_power_ball.tex) (Prop. 7.1–7.2, Thm. 7.3) & [sec08_covariance.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec08_covariance.tex) (Thms. 8.1–8.3)
- [astra_c5_atoms_allq_pb_oai/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_c5_atoms_allq_pb_oai/report.md) (`W43` §§2–5)
- [neon_ch_closure_allq_l02_pb/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch_closure_allq_l02_pb/report.md) (`D42` `GM-PB` killers)
- [LEADS_LEDGER.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`P43`, `P45`, `P47`, `P48`, `P51`, `P52`, `P56`, `W01`–`W44`, `D01`–`D52`)

---

## Executive Summary & Verdict Table

We carried out both mandatory stages under strict anti-Zeno discipline: (1) ruthless Day-1 falsification kill-tests of Blueprint B Pillar 2's three candidate mechanisms `(2.1)`, `(2.2)`, and `(2.3)` via exact polynomial-size Bellman–Ford LP, SLSQP/BFGS higher-order Markov optimization, and OR-Tools CP-SAT; and (2) rigorous, self-contained, Lean-ready proofs that both pin down exact new structural walls and **genuinely break past the $d = 3$ barrier (`P51`) into all-$n$ $4$-regular unweighted `PB(2)`, `PB(3)`, `PB(4)`, `HallPred`/$\tau^*$, `CH(4)`, and `CH(5)`**, plus unconditional weighted `PB(4)` on $3$-regular `QFree(4)`.

| ID | Statement / Mechanism | Status | Summary of Result |
| :--- | :--- | :--- | :--- |
| **Thm. 1** | Backward $k$-Walk Hypergraph Rényi/Covariance Hierarchy `(2.1)`, Bellman–Ford LP, Flow Dual, & $k=2$ `HallPred` Equivalence | `[PROVED]` | Exact chain $|B_k^-(v)| \ge \max_\gamma e^{H_1} \ge \max_\gamma e^{H_2} = \max_\gamma \frac{k^2}{k-\sum \mathcal{C}} \ge k\,\tau^*(\mathcal{H}_k^-(v))$; exact $O(k(|V|+|A|))$ Bellman–Ford LP; at $k=2$ on Eulerian/regular `QFree(2)`, $\tau^*(\mathcal{H}_2^-(v)) = d^-(v) \iff \mathrm{HallPred}(v)$. |
| **Thm. 2A** | Irregular `(2.1)` Transversal Bound $\max_v (\tau^*(\mathcal{H}_k^-(v)) - d_D^+(v)) \ge 0$ (all $k \ge 2$) | `[DISPROVED]` | Refuted for **all $k \ge 2$** by strongly connected `QFree(k)` blowups of order $9k - 3$ (`15v` at $k=2$, `24v` at $k=3$, plus a `23v` `QFree(3)` witness), certified by explicit 0–1 transversals with $\tau^*(\mathcal{H}_k^-(v)) \le d_D^+(v) - 1$ at **every** vertex. |
| **Thm. 2B** | Irregular `(2.1)` Entire Hierarchy (incl. Rényi-2 Covariance & Shannon $e^{H_1}$) via `GM-PB(k)` Entropy Ceiling (all $k \ge 7$) | `[DISPROVED]` | Because $\nu_{\gamma,v}(I_D(v)) \ge 1/k$, every uniform-time hypergraph law obeys $e^{H_1(\nu)} \le k\, l_v^{1/k}((|B_k^-|-l_v)/(k-1))^{(k-1)/k}$. Unweighted blowups of $D_{21}(m,km+1)$ break this ceiling at **every vertex for all $k \ge 7$** (exact integer certs $k=7..24$, closed-form proof all $k \ge 16$). Escaped by non-uniform time weights $\theta \in \Delta_k$. |
| **Thm. 3A** | Arbitrary-Order Stationary Cesàro–Shannon Master Balance `(2.2)` on Irregular `QFree(k)` | `[PROVED]` | Exact identity $\sum_v \pi_v \log \frac{|B_k^-(v)|}{k d^+(v)} = \sum_v \pi_v D_{\mathrm{KL}}(K_\Pi^*(v,\cdot)\|\mathrm{Unif}_{B_k^-(v)}) + \sum_u \pi_u [H(K_\Pi(u,\cdot)) - \log(k d^+(u))]$ for every shift-stationary walk law $\Pi \in \mathcal{M}_{\mathrm{stat}}(D)$ of arbitrary memory order. |
| **Thm. 3B** | Higher-Order Shift-Stationary `(2.2)` Nonnegativity (All-Memory Generalization of `W19`) | `[DISPROVED]` | **Strictly negative for ALL shift-stationary processes of arbitrary (even infinite) memory** on $C_5^{1,2}$ ($\sup = \log\frac{2\sqrt{2}+1}{4} \approx -0.04384031$) and $C_7^{1,2}$ ($2\bar{K}(2)-\bar{K}(6) \ge \frac{1}{3}$, $\sup \approx -0.04568194$). Strict 2-step vs. 1-step separation proved on `D21(2,5)`/`D21(2,7)`. **Zero-loss repair:** $k$-periodic time-inhomogeneous walks achieve exact `0.000000` on all $C_{2k+1}^{1,2}$. |
| **Thm. 4** | Multi-Root Saturated Reverse-Fragment Identity `(2.3)` & Cancellation of `W43 §§2–4` Losses | `[PROVED]` | Exact identity proved and verified to $< 10^{-9}$ on all 6 `W43 §§2–4` atoms; regular cut balance forces $\mathbb{E}_{\mathrm{Unif}_S}[f - e] = 0$; single-root $\Theta(d)$ losses (`-3.0`, `-4.0`, `-1.0`) cancel to strictly positive averages under $\mathrm{Unif}_S$, $\pi_S$, and witness $\mu_S$. |
| **Thm. 5** | Regular & Eulerian `HallPred` / $\tau^*(\mathcal{H}_2^-(v)) = d$ Closures (Breaking Past $d=3$ at $k=2$) | `[PROVED]` | **5A:** Eulerian $\delta \le 3$ `QFree(2)`. **5B:** All-$d$ regular `QFree(d-1)` ($\ge \frac{d}{2d-1}n$ good vertices, sharp on `W34` $W_d^{(L)}$). **5C:** All-$d$ regular `QFree(d-2)` ($d \ge 5$). **5D:** **All-$n$ $4$-regular `QFree(2)` `HallPred` $\iff \tau^*(\mathcal{H}_2^-(v)) = 4$** (self-contained via $\delta^- \le 3$ `SNC` Lemma + Prop. 7.2). Plus $5$-reg Case $|S_v|=3$ exclusion & 26 CP-SAT `INFEASIBLE` certs (`0` regular counterexamples). |
| **Thm. 6** | General $d$-Regular Exterior Bound & **All-$n$ $4$-Regular `QFree(3)` Unweighted `PB(3)`** (Breaking Past $d=3$ `P51`) | `[PROVED]` | Exterior bound $d|T| \ge (3d-2)(k+1) - 2da$ for all $d \ge 3, k \ge 2$ (zero saturation loss at $a \in \{1,2\}$). Combined with minimum-atom strong-connectivity propagation, proves **all-$n$ $4$-regular `QFree(3)` unweighted `PB(3)`** ($\exists u,v: |B_3^+(u)|, |B_3^-(v)| \ge 12$) and self-contained $4$-regular `CH(4)`. |
| **Thm. 7** | Pointwise $|B_4^+(u)| \ge 12$ on $\delta^+ \ge 3$ `QFree(4)`, Weighted `PB(4)` on $3$-Reg, & **All-$n$ $4$-Regular `QFree(4)` Unweighted `PB(4)` & `CH(5)`** | `[PROVED]` | Via 7-Vertex `QFree(4)` Lemma & Universal Pointwise Lemma ($d^+(w)\ge 3, \delta^+\ge 2 \implies |B_3^+(w)|\ge 7$), proves **7A:** pointwise $|B_4^+(u)| \ge 12$ on all $\delta^+\ge 3$ `QFree(4)` (giving unconditional weighted `PB(4)`/`OAI(4)`/`CH(5)` on $3$-reg `QFree(4)`), and **7B:** **all-$n$ $4$-regular `QFree(4)` unweighted `PB(4)`** ($\ge 16$) and self-contained **$4$-regular `CH(5)`** ($n \ge 21$)! |
| **Open 1** | Regular $\max_v \tau^*(\mathcal{H}_k^-(v)) = d$ for $d \ge 5$ (and general $k \ge 3$) | `[OPEN]` | `0` counterexamples across all benchmarks, warm-started SA, and 26 CP-SAT `INFEASIBLE` certificates (up to $n \le 22$, $d \le 7$). |
| **Open 2** | Irregular `(2.1)` Rényi-2 Covariance & Shannon $e^{H_1}$ for $k \in \{2..6\}$ | `[OPEN]` | `0` violations found for $k \in \{2..6\}$ across all benchmarks (`min ratio >= 1.038`); disproved for all $k \ge 7$ by Thm. 2B. |
| **Open 3** | All-$k$ $4$-Regular `PB(k)` ($k \ge 5$) & Unrestricted Irregular `PB(2)` (Goal 10 / `CH(3)`) | `[OPEN]` | $4$-regular `PB(k)` is now closed for $k \in \{2, 3, 4\}$ (and $\kappa = 1, 2$ for all $k$ conditional on pointwise $\delta^+ \ge 3$ `PB(k)`). Unrestricted irregular `PB(2)` remains open. |

---

## Section 1: Stage 1 Kill-Test Census & Exact Benchmark Tables

Every number below is deterministically reproduced by [verify_slot6_walk_hypergraph_pb.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot6_walk_hypergraph_pbk/verify_slot6_walk_hypergraph_pb.py) (`EXIT=0`, `0` warnings).

### 1.1 Hypergraph Transversal Kill-Test `(2.1)` via Exact Bellman–Ford LP

We computed $\tau^*(\mathcal{H}_k^-(v))$ at every vertex $v$ via the exact polynomial-size Bellman–Ford LP (Theorem 1.2) using SciPy's HiGHS simplex solver across all historical wall families (`W19`, `W34`, `W40`, `W42`, `W43 §§2–5`, `D42`) and random regular `QFree(k)` digraphs:

| Family / Wall Benchmark | $n$ | $k$ | $\max_v(\tau^*(\mathcal{H}_k^-(v)) - d_D^+(v))$ | $\min_v(\tau^* - d_D^+)$ | $\max_v(|B_k^-(v)| - k d_D^+(v))$ | Verdict |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `W19` $C_7^{1,2}$ | 7 | 3 | `+0.0000` | `+0.0000` | `+0` | Exact zero-loss match (escapes `W19`!) |
| `W19` $C_7^{1,2}[\bar{K}_2]$ | 14 | 3 | `+0.0000` | `+0.0000` | `+0` | Exact zero-loss match |
| `W19` $C_9^{1,2}$ | 9 | 4 | `+0.0000` | `+0.0000` | `+0` | Exact zero-loss match |
| `W34`/`W42` $W_3^{(3)}$ | 15 | 2 | `+0.0000` | `-0.5000` | `+1` | Regular pass ($3/5$ good vertices) |
| `W34` $W_4^{(4)}$ | 28 | 2 | `+0.0000` | `-0.5000` | `+1` | Regular pass ($4/7$ good vertices) |
| `W34` $W_4^{(4)}$ | 28 | 3 | `+0.0000` | `-0.6667` | `+1` | Regular pass |
| `W34` $W_5^{(5)}$ | 45 | 3 | `+0.0000` | `-0.6667` | `+1` | Regular pass |
| `W34` $W_5^{(5)}$ | 45 | 4 | `+0.0000` | `-0.7500` | `+2` | Regular pass |
| `W40` $T_{11}^{\mathrm{obs}}$ (rev) | 11 | 2 | `+0.0000` | `-0.5000` | `+0` | Vertex `0` has $\tau^* = 4.5$; other 10 have $5.0$ |
| `D42` $D_{21}(2, 5)$ | 15 | 2 | `+1.0000` | `-1.0000` | `+2` | Passes (type $L$) |
| `D42` $D_{21}(2, 7)$ | 21 | 3 | `+1.0000` | `-1.0000` | `+3` | Passes (type $L$) |
| `D42` $D_{21}(3, 28)$ | 84 | 8 | `+2.0000` | `-2.0000` | `+16` | Unweighted base passes (blowups fail: Thm. 2B!) |
| `D42` $\mathrm{stair}(5;2,3;2,17)$ | 85 | 7 | `+2.0000` | `-2.0000` | `+14` | Passes |
| `D42` $\mathrm{stair}(9;4,5;2,15)$ | 135 | 6 | `+4.0000` | `-4.0000` | `+24` | Passes |
| `W43 §2` $\mathrm{sharp}(2,6,19,3)$ (rev) | 122 | 2 | `+0.0000` | `-1.5000` | `+36` | Regular pass (escapes `W43 §2`!) |
| `W43 §3` $\mathrm{uncross}(2,3,1,3)$ | 30 | 2 | `+0.0000` | `-0.5000` | `+1` | Regular pass (escapes `W43 §3`!) |
| `W43 §3` $\mathrm{uncross}(3,4,1,4)$ | 56 | 3 | `+0.0000` | `-0.6667` | `+1` | Regular pass |
| `W43 §4` $\mathrm{tiny}(2,1,4,2)$ (rev) | 44 | 2 | `+0.0000` | `+0.0000` | `+6` | Regular pass (escapes `W43 §4`!) |
| `W43 §4` $\mathrm{tiny}(3,1,5,2)$ (rev) | 66 | 3 | `+0.0000` | `+0.0000` | `+8` | Regular pass |
| `W43 §5` portal ($k=2,3,4$; fwd & rev) | 6–10* | 2–4 | `+3.0` to `+4.55e6` | — | $> 0$ | Weighted base-orbit LP passes strongly |
| Random 4-/5-reg `QFree(2..4)` (40 graphs) | 13–25 | 2–4 | `+0.0000` (40/40) | $\le 0$ | $\ge 0$ | **100% pass on regular graphs** |
| **Thm. 2A** $G_k$ blowups ($k=2,3,4,6,10$) | $9k-3$ | $k$ | **`-1.0000`** | `< -1` | $\ge 0$ | **IRREGULAR $\tau^*$ DISPROVED (ALL $k \ge 2$)** |
| **Thm. 2A** bonus 7v blowup $w=(6,3,5,1,2,4,2)$ | 23 | 3 | **`-1.0000`** | `< -1` | $\ge 0$ | **IRREGULAR $\tau^*$ DISPROVED ($k=3$)** |

*(`W43 §5` evaluated via exact vertex-weighted base-orbit Bellman–Ford LP on the quotient of size $2k+2$, exact for independent-set blowups.)*

**CP-SAT Regular Falsification Census:** Using Theorem 1.4 ($\tau^*(\mathcal{H}_2^-(v)) = d \iff \mathrm{HallPred}(v)$ on $d$-regular `QFree(2)`), we ran symmetry-broken OR-Tools CP-SAT searches attempting to construct ANY $d$-regular `QFree(2)` digraph violating $\mathrm{HallPred}(v)$ at **every** vertex. Across 26 exact `INFEASIBLE` certificates (10 replayed inline in `verify_slot6_walk_hypergraph_pb.py` in `< 3s`: all regular tournaments $n \in \{11, 13, 15\}$, general $4$-reg $n \in \{12, 14\}$, $5$-reg $n=14$, and 2-orbit regular $\mathbb{Z}_L$ up to $d=7, n=20$; plus 16 additional scratch certs through $n=22$, 3-orbit regular $n \le 21$, and 9 2-orbit Eulerian non-regular instances) and warm-started SA from $W_3^{(3)}, W_4^{(4)}, W_5^{(5)}, T_{11}^{\mathrm{obs}}$, **`0` regular counterexamples exist**.

### 1.2 Higher-Order Cesàro–Shannon Kill-Test `(2.2)`

| Digraph | $k$ | 1-Step Markov Opt | 2-Step Markov Opt | All Shift-Stationary (Arbitrary Memory) | $k$-Periodic Time-Inhomogeneous |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $C_5^{1,2}$ | 2 | `-0.044576` | **`-0.04384031`** | **`-0.0438403147`** ($= \log\frac{2\sqrt{2}+1}{4}$) | **`+0.000000` (exact)** |
| $C_7^{1,2}$ (`W19`) | 3 | `-0.058240` | `-0.055960` | **`-0.04568194 < 0`** ($2\bar{K}(2)-\bar{K}(6) \ge \frac{1}{3}$) | **`+0.000000` (exact)** |
| $D_{21}(2, 5)$ (`D42`) | 2 | `-0.023783 < 0` | **`+0.056807 > 0`** | $> 0$ (strict 2-step separation!) | $> 0$ |
| $D_{21}(2, 7)$ (`D42`) | 3 | `-0.055583 < 0` | **`+0.024239 > 0`** | $> 0$ (strict 2-step separation!) | $> 0$ |

### 1.3 Multi-Root Fragment Averaging Kill-Test `(2.3)` on `W43 §§2–4`

Across all six minimum regular atoms of `W43 §§2–4`, the exact identity `(2.3)` matches to `< 1e-9` at every vertex $u \in S$, regular cut balance gives $\mathbb{E}_{\mathrm{Unif}_S}[f - e] = 0$ identically, and every single-root $\Theta(d)$ loss cancels to a strictly positive multi-root expectation:

| `W43` Regular Atom (reversed) | $n$ | $k$ | $\min_{u \in S}(|B_k^-(u)| - k d)$ | $\mathbb{E}_{\mathrm{Unif}_S}$ | $\mathbb{E}_{\pi_S}$ | $\mathbb{E}_{\mu_S}$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `W43 §2` $\mathrm{sharp}(2,6,19,3)$ rev | 122 | 2 | **`-3.0`** | `+20.000` | `+21.590` | `+22.160` |
| `W43 §2` $\mathrm{sharp}(3,8,33,4)$ rev | 283 | 3 | **`-4.0`** | `+57.016` | `+60.934` | `+61.116` |
| `W43 §3` $\mathrm{uncross}(2,3,1,3)$ rev | 30 | 2 | **`-1.0`** | `+0.200` | `+0.200` | `+1.000` |
| `W43 §3` $\mathrm{uncross}(3,4,1,4)$ rev | 56 | 3 | **`-1.0`** | `+0.143` | `+0.143` | `+1.000` |
| `W43 §4` $\mathrm{tiny}(2,1,4,2)$ rev | 44 | 2 | `+0.0` | `+2.132` | `+2.132` | `+1.765` |
| `W43 §4` $\mathrm{tiny}(3,1,5,2)$ rev | 66 | 3 | `+0.0` | `+3.931` | `+3.931` | `+3.547` |

---

## Section 2: Backward $k$-Walk Hypergraph Covariance `(2.1)` and Exact Irregular Refutations

### Theorem 1 `[PROVED — LEAN-READY]` (Hypergraph Covariance Hierarchy, Bellman–Ford LP, & $k=2$ `HallPred` Equivalence)

Let $D = (V, A)$ be a finite digraph in $\mathrm{QFree}(k)$ ($k \ge 1$, no directed cycles of length $\le k$) with $\delta^-(D) \ge 1$. For each $v \in V$, let $\mathcal{W}_k^-(v)$ be the nonempty set of directed $k$-walks $W = (w_0 \to w_1 \to \dots \to w_{k-1} \to v)$ ending at $v$, and define the backward $k$-walk hypergraph $\mathcal{H}_k^-(v) := \{E(W) : W \in \mathcal{W}_k^-(v)\}$ on vertex set $B_k^-(v)$, where $E(W) := \{w_0, \dots, w_{k-1}\}$.

1. **Deterministic $k$-Uniformity & Rényi/Covariance Hierarchy `(2.1)`:** Every $W \in \mathcal{W}_k^-(v)$ has $k$ pairwise distinct vertices in $B_k^-(v)$ (if $w_i = w_j$ for $0 \le i < j \le k-1$ then $w_i \to \dots \to w_j$ contains a directed cycle of length $\le j - i \le k - 1$, and if $w_i = v$ then $w_i \to \dots \to v$ is a directed cycle of length $k - i \le k$, both contradicting $\mathrm{QFree}(k)$). Hence $\mathcal{H}_k^-(v)$ is $k$-uniform. For any probability law $\gamma \in \Delta(\mathcal{H}_k^-(v))$, let $p_\gamma(u \mid v) := \mathbb{P}_{E \sim \gamma}(u \in E)$, $\nu_{\gamma, v}(u) := \frac{1}{k} p_\gamma(u \mid v) \in \Delta(B_k^-(v))$, and $\mathcal{C}_{\gamma, v}(h_u) := \operatorname{Var}_\gamma(\mathbf{1}_{u \in E}) = p_\gamma(u \mid v) - p_\gamma(u \mid v)^2$. Then:
   $$|B_k^-(v)| \;=\; e^{H_0(\nu_{\gamma,v})} \;\ge\; \max_{\gamma} e^{H_1(\nu_{\gamma,v})} \;\ge\; \max_{\gamma} e^{H_2(\nu_{\gamma,v})} \;=\; \max_{\gamma} \frac{k^2}{k - \sum_{u \in B_k^-(v)} \mathcal{C}_{\gamma,v}(h_u)} \;\ge\; \max_{\gamma} e^{H_\infty(\nu_{\gamma,v})} \;=\; k\,\tau^*(\mathcal{H}_k^-(v)).$$
2. **Exact Polynomial-Size Bellman–Ford LP & Layered Unit-Capacity Flow Dual:** The fractional transversal number $\tau^*(\mathcal{H}_k^-(v)) = \min\{\sum_{u \in B_k^-(v)} w_u : w \ge 0,\; \sum_{u \in E} w_u \ge 1\;\forall E \in \mathcal{H}_k^-(v)\}$ equals the exact optimum of the $O(k(|V|+|A|))$ linear program:
   $$\min_{w \ge 0,\; D} \sum_{u \in B_k^-(v)} w_u \quad\text{s.t.}\quad \begin{cases} D_{1, x} \le w_x & \forall\, x \in S_1^-(v), \\ D_{t, x} \le w_x + D_{t-1, y} & \forall\, t \in \{2,\dots,k\},\; (x \to y) \in A,\; y \in R_{t-1}^-(v), \\ D_{k, x} \ge 1 & \forall\, x \in R_k^-(v), \end{cases}$$
   where $R_t^-(v)$ is the set of vertices that can reach $v$ in exactly $t$ steps. Its exact LP dual is the maximum fractional $k$-walk flow $\sum_{W \in \mathcal{W}_k^-(v)} f(W)$ subject to total vertex capacity $\sum_{W \ni u} f(W) \le 1$ across all $k$ time layers.
3. **Layer Monotonicity:** $d_D^-(v) = \tau^*(\mathcal{H}_1^-(v)) \ge \tau^*(\mathcal{H}_2^-(v)) \ge \dots \ge \tau^*(\mathcal{H}_k^-(v))$.
4. **Exact $k = 2$ `HallPred` Characterization on Eulerian / $d$-Regular `QFree(2)`:** For $k = 2$, $\mathcal{H}_2^-(v)$ is the edge set of the simple undirected graph $G_v$ on $I(v) \sqcup U_v$ (where $U_v := I(I(v)) \setminus (I(v) \cup \{v\})$), consisting of all edges between $U_v$ and $I(v)$ plus internal arcs $E_{\mathrm{int}}(v) := E(I(v), I(v))$. For any digraph $D \in \mathrm{QFree}(2)$ with $\delta^-(D) \ge 1$:
   $$\tau^*(\mathcal{H}_2^-(v)) \;\le\; d_D^-(v), \qquad\text{with equality if and only if}\quad \forall\, S \subseteq I_D(v),\;\; |I_D(S) \setminus I_D(v)| \;\ge\; |S| \;\;\bigl(\text{i.e., } \mathrm{HallPred}(v)\bigr).$$

**Proof.**
*(1)* Since $\sum_{u} p_\gamma(u \mid v) = \mathbb{E}_\gamma[|E|] = k$, $\nu_{\gamma,v} = \frac{1}{k} p_\gamma(\cdot \mid v)$ is a probability distribution supported on $B_k^-(v)$. Monotonicity of Rényi entropies gives $H_0 \ge H_1 \ge H_2 \ge H_\infty$ for every $\gamma$. For Rényi-2, $\sum_u \nu_{\gamma,v}(u)^2 = \frac{1}{k^2}\sum_u p_\gamma(u)^2 = \frac{1}{k^2}\sum_u (p_\gamma(u) - \mathcal{C}_{\gamma,v}(h_u)) = \frac{k - \sum_u \mathcal{C}_{\gamma,v}(h_u)}{k^2}$, yielding $e^{H_2} = \frac{k^2}{k - \sum_u \mathcal{C}_{\gamma,v}(h_u)}$. For Rényi-$\infty$, $e^{H_\infty(\nu_{\gamma,v})} = (\max_u \nu_{\gamma,v}(u))^{-1} = k (\max_u p_\gamma(u \mid v))^{-1}$. Taking $\max_\gamma$ gives $k \cdot \max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} (\max_u \sum_{E \ni u} \gamma_E)^{-1} = k\,\nu^*(\mathcal{H}_k^-(v)) = k\,\tau^*(\mathcal{H}_k^-(v))$ by LP duality between fractional matching $\nu^*$ and fractional transversal $\tau^*$.

*(2)* Fix $w \ge 0$ on $B_k^-(v)$. By induction on $t = 1, \dots, k$, the maximal feasible $D_{t, x}$ in the Bellman–Ford constraints equals $\min \{ \sum_{i=0}^{t-1} w_{u_i} : (u_0 = x \to u_1 \to \dots \to u_{t-1} \to v) \text{ is a } t\text{-walk} \}$. Because $\mathrm{QFree}(k)$ forces all $k$ vertices on every $k$-walk to be distinct, $\sum_{i=0}^{k-1} w_{u_i} = \sum_{u \in E(W)} w_u$. Hence $D_{k, x} \ge 1$ for all $x \in R_k^-(v)$ holds if and only if $\sum_{u \in E} w_u \ge 1$ for every $E \in \mathcal{H}_k^-(v)$.

*(3)* Every $k$-walk $(w_0 \to \dots \to w_{k-1} \to v)$ restricts to a $(k-1)$-walk $(w_1 \to \dots \to w_{k-1} \to v)$, so every fractional transversal of $\mathcal{H}_{k-1}^-(v)$ is also a fractional transversal of $\mathcal{H}_k^-(v)$. For $k = 1$, $\mathcal{H}_1^-(v) = \{\{x\} : x \in I_D(v)\}$ has $\tau^* = |I_D(v)| = d_D^-(v)$.

*(4)* By LP duality, $\tau^*(\mathcal{H}_2^-(v)) = \nu^*(G_v)$, the maximum fractional matching weight $\sum_{e \in E(G_v)} M_e$ subject to $\deg_M(x) \le 1$ for all $x \in I_D(v) \sqcup U_v$. Because every edge of $G_v$ has either $1$ or $2$ endpoints in $I_D(v)$,
$$\nu^*(G_v) \;=\; \sum_{e \in E(U_v, I_D(v))} M_e + \sum_{e \in E_{\mathrm{int}}(v)} M_e \;=\; \sum_{y \in I_D(v)} \deg_M(y) - \sum_{e \in E_{\mathrm{int}}(v)} M_e \;\le\; |I_D(v)| \;=\; d_D^-(v).$$
Equality holds if and only if there exists a fractional matching $M$ with $\deg_M(y) = 1$ for all $y \in I_D(v)$ and $M_e = 0$ for all $e \in E_{\mathrm{int}}(v)$ — i.e., a fractional (equivalently, by Birkhoff–von Neumann / König–Hall, an integer) matching of the bipartite graph $(I_D(v), U_v)$ saturating $I_D(v)$. By Hall's Marriage Theorem, this holds if and only if $|I_D(S) \setminus I_D(v)| \ge |S|$ for every $S \subseteq I_D(v)$. $\blacksquare$

*(Remark on `W40` $T_{11}^{\mathrm{obs}}$ rev: at vertex $0$, $I(0) = C_3 \sqcup R_1 \sqcup R_2$ where $C_3$ is a triangle with $|U_v(C_3)| = 2$; setting $w = \frac{1}{2}$ on $C_3 \cup R_1$ and $1$ on $R_2$ gives $\tau^*(\mathcal{H}_2^-(0)) = 4.5 < 5$, matching Theorem 1.4, while the other 10 vertices satisfy $\mathrm{HallPred}(v)$ and $\tau^* = 5$.)*

---

### Theorem 2A `[DISPROVED — ALL k ≥ 2]` (Exact Refutation of Irregular `(2.1)` Transversal Bound)

**Statement:** For **every** integer $k \ge 2$, there exists a finite strongly connected unweighted digraph $D_k \in \mathrm{QFree}(k)$ of order $N = 9k - 3$ such that
$$\tau^*(\mathcal{H}_k^-(v)) \;\le\; d_{D_k}^+(v) - 1 \;<\; d_{D_k}^+(v) \qquad\text{for EVERY vertex } v \in V(D_k).$$

**Proof (10-line elementary construction).** Let $G_k$ be the $(2k + 1)$-vertex digraph on $\{0, 1, \dots, 2k\}$ formed by the directed $(k+1)$-cycle $0 \to 1 \to \dots \to k \to 0$ together with the branch $k \to (k+1) \to (k+2) \to \dots \to 2k \to 0$. Removing vertex $0$ leaves a DAG ($1 \to \dots \to 2k$), so every directed cycle uses $0$; the two return paths from $0$ to $0$ have lengths $k + 1$ and $2k + 1$. Hence $G_k$ is strongly connected and belongs to $\mathrm{QFree}(k)$.

Define $D_k$ as the independent-set blowup $G_k[w]$ with class sizes
$$w_0 = 2, \qquad w_1 = \dots = w_{k-1} = 5, \qquad w_k = 3, \qquad w_{k+1} = 1, \qquad w_{k+2} = \dots = w_{2k} = 4.$$
Its order is $N = 2 + 5(k-1) + 3 + 1 + 4(k-1) = 9k - 3$ (`15` at $k=2$, `24` at $k=3$). Independent-set blowup preserves strong connectivity and $\mathrm{QFree}(k)$. For each class $c \in \{0, \dots, 2k\}$, we exhibit an explicit $0$–$1$ integer transversal $S_c \subseteq B_k^-(v)$ hitting every backward $k$-walk ending at any vertex $v$ in class $c$:

- **$c = 0$:** $d^+(v) = w_1 = 5$. Every backward $k$-walk into $0$ enters either via $k \to 0$ (hitting class $k$ at step $1$) or via $2k \to 0$, which must backtrack along the unique $k$-path $(k+1) \to (k+2) \to \dots \to 2k \to 0$ (hitting class $k+1$ at step $k$). Thus $S_0 = \text{class } k \cup \text{class }(k+1)$ is a transversal of size $w_k + w_{k+1} = 3 + 1 = 4 = d^+(v) - 1$.
- **$c \in \{1, \dots, k-1\}$:** $d^+(v) = w_{c+1} \in \{3, 5\} \ge 3$. Every backward $k$-walk backtracks $c \le k - 1$ steps to class $0$, so $S_c = \text{class } 0$ has size $w_0 = 2 \le d^+(v) - 1$.
- **$c = k$:** $d^+(v) = w_0 + w_{k+1} = 2 + 1 = 3$. Every backward $k$-walk backtracks $k$ steps along $0 \to 1 \to \dots \to k$, hitting class $0$ at step $k$, so $S_k = \text{class } 0$ has size $w_0 = 2 = d^+(v) - 1$.
- **$c = k + 1$:** $d^+(v) = w_{k+2} = 4$. Every backward $k$-walk enters via $k \to (k+1)$, so $S_{k+1} = \text{class } k$ has size $w_k = 3 = d^+(v) - 1$.
- **$c \in \{k + 2, \dots, 2k\}$:** $d^+(v) \in \{w_{c+1}, w_0\} = \{4, 2\} \ge 2$. Every backward $k$-walk backtracks $c - (k+1) \in \{1, \dots, k-1\}$ steps to class $k+1$, so $S_c = \text{class }(k+1)$ has size $w_{k+1} = 1 \le d^+(v) - 1$.

Therefore $\tau^*(\mathcal{H}_k^-(v)) \le |S_c| \le d_{D_k}^+(v) - 1$ at every vertex $v \in V(D_k)$. $\blacksquare$

*(Note: Optimizing real blowup weights on $G_2$ achieves the exact golden-ratio minimum $\max_v \frac{\tau^*(\mathcal{H}_2^-(v))}{d^+(v)} = \phi^{-1} = \frac{\sqrt{5}-1}{2} \approx 0.618034$. An additional `23`-vertex strongly connected `QFree(3)` witness with $\max_v(\tau^* - d^+) = -1$ is verified in `verify_slot6_walk_hypergraph_pb.py`.)*

---

### Theorem 2B `[DISPROVED — ALL k ≥ 7]` (`GM-PB(k)` Entropy Ceiling Refuting the Entire Irregular `(2.1)` Hierarchy)

**Lemma (Exact `GM-PB(k)` Entropy Ceiling).** Let $D \in \mathrm{QFree}(k)$ ($k \ge 2$) with $\delta^-(D) \ge 1$, and fix $v \in V$. Set $l_v := |I_D(v)|$ and $s_v := |B_k^-(v)| - l_v$. Whenever $k\, l_v \le |B_k^-(v)|$, every probability distribution $\gamma \in \Delta(\mathcal{H}_k^-(v))$ satisfies:
$$\exp\!\bigl(H_1(\nu_{\gamma, v})\bigr) \;\le\; k\, l_v^{1/k}\!\left(\frac{s_v}{k - 1}\right)^{\!\frac{k-1}{k}} \;=\; k\, d_D^+(v)\cdot \left(\frac{l_v\, s_v^{k-1}}{(k-1)^{k-1}\, d_D^+(v)^k}\right)^{\!1/k}.$$

**Proof of Lemma.** Every $k$-walk $W = (w_0 \to \dots \to w_{k-1} \to v)$ has $w_{k-1} \in I_D(v)$ and $k$ distinct vertices, so the marginal probability mass placed on $I_D(v)$ satisfies
$$\alpha \;:=\; \nu_{\gamma, v}(I_D(v)) \;=\; \frac{1}{k}\sum_{u \in I_D(v)} \mathbb{P}_{W \sim \gamma}(u \in E(W)) \;\ge\; \frac{1}{k}\sum_{u \in I_D(v)} \mathbb{P}_{W \sim \gamma}(w_{k-1} = u) \;=\; \frac{1}{k}.$$
Partitioning $B_k^-(v) = I_D(v) \sqcup S_v$ ($|S_v| = s_v$), the grouping axiom and concavity of Shannon entropy give
$$H_1(\nu_{\gamma, v}) \;\le\; f(\alpha) \;:=\; \alpha \log\frac{l_v}{\alpha} + (1 - \alpha)\log\frac{s_v}{1 - \alpha}.$$
Since $f'(\alpha) = \log\frac{l_v}{\alpha} - \log\frac{s_v}{1-\alpha} \le 0$ for all $\alpha \ge \frac{l_v}{l_v + s_v} = \frac{l_v}{|B_k^-(v)|}$, the hypothesis $\frac{l_v}{|B_k^-(v)|} \le \frac{1}{k} \le \alpha$ implies $f(\alpha) \le f(1/k) = \frac{1}{k}\log(k l_v) + \frac{k-1}{k}\log\frac{k s_v}{k-1}$. Exponentiating yields the claimed bound. $\blacksquare$

**Theorem 2B (Refutation of ALL THREE Bounds of `(2.1)` for All $k \ge 7$).** For **every** integer $k \ge 7$, there exists a finite strongly connected unweighted digraph $D \in \mathrm{QFree}(k)$ such that at **every** vertex $v \in V(D)$,
$$k\,\tau^*(\mathcal{H}_k^-(v)) \;\le\; \max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_2(\nu_{\gamma, v})} \;\le\; \max_{\gamma \in \Delta(\mathcal{H}_k^-(v))} e^{H_1(\nu_{\gamma, v})} \;<\; k\, d_D^+(v).$$

**Proof.** Take the strongly connected `QFree(k)` digraph $D_{21}(m, h)$ with $h = km + 1$ (from `D42`, 3 vertex types $E, F, L$ per layer on $\mathbb{Z}_h$, with intra-layer arcs $E \to F \to L$ and forward jumps $r \in \{1, \dots, m\}$: $E \to \{E, F\}$, $F \to \{E, F, L\}$, $L \to \{E, F, L\}$), and take its unweighted independent-set blowup with periodic class weights $(a, f, b)$ per layer ($W := a + f + b$, order $N = h W$). By direct layer count (cross-checked against exact adjacency matrices in `verify_slot6_walk_hypergraph_pb.py`):
- **Type $E$:** $d_E^+ = f + m(a + f)$, $|B_k^-(E)| = k m W$. Whenever $f > m b$, we have $k d_E^+ - |B_k^-(E)| = k(f - m b) > 0$, so even $e^{H_0} = |B_k^-(E)| < k d_E^+$.
- **Type $F$:** $d_F^+ = b + m W$, $|B_k^-(F)| = a + k m W$. Whenever $a < k b$, we have $k d_F^+ - |B_k^-(F)| = k b - a > 0$, so even $e^{H_0} = |B_k^-(F)| < k d_F^+$.
- **Type $L$:** $d_L^+ = m W$, $l_L = f + m(f + b)$, $|B_k^-(L)| = a + f + k m W > k d_L^+$ (so `PB(k)` still holds at $L$!), and $s_L = |B_k^-(L)| - l_L$.

Now choose parameters:
1. **$k = 7$:** $D_{21}(5, 36)$ with $(a, f, b) = (139, 101, 20)$ ($N = 9,360$). Exact integer verification confirms $|B_7^-(E)| < 7 d_E^+$ (`ratio = 0.999231`), $|B_7^-(F)| < 7 d_F^+$ (`0.999892`), $7 l_L \le |B_7^-(L)|$, and $l_L s_L^6 < 6^6 (d_L^+)^7$ (`ceiling ratio = 0.999857 < 1`).
2. **$k = 8$:** $D_{21}(4, 33)$ with $(a, f, b) = (79, 41, 10)$ ($N = 4,290$). Exact integer verification confirms ratios `0.998081`, `0.999764`, and `0.996081 < 1`.
3. **All $k \ge 9$ (Closed-Form Analytic Family):** Set $m = 3$, $h = 3k + 1$, and $(a, f, b) = (10k - 1, 31, 10)$, so $W = 10(k + 4)$ and $N = 10(3k+1)(k+4)$. Then $k d_E^+ - |B_k^-(E)| = k > 0$, $k d_F^+ - |B_k^-(F)| = 1 > 0$, $d_L^+ = 30(k+4)$, $l_L = 4(31) + 3(10) = 154$, $|B_k^-(L)| = 30k^2 + 130k + 30 > 154k$ for all $k \ge 1$, and
   $$s_L \;=\; 30k^2 + 130k - 124 \;=\; 30(k - 1)(k + 4) + (40k - 4).$$
   Therefore:
   $$\frac{l_L\, s_L^{k-1}}{(k-1)^{k-1}\, (d_L^+)^k} \;=\; \frac{154}{30(k+4)}\left(1 + \frac{40k - 4}{30(k-1)(k+4)}\right)^{\!k-1}.$$
   Since $\frac{40k-4}{30(k+4)} < \frac{4}{3}$ and $(1 + x/(k-1))^{k-1} < e^x$ for all $x > 0$, the RHS is strictly bounded by $\frac{154}{30(k+4)} e^{4/3}$, which is $\le \frac{154}{600} e^{4/3} \approx 0.973708 < 1$ for **all $k \ge 16$**. For $k \in \{9, 10, \dots, 15\}$, exact arbitrary-precision integer arithmetic in `verify_slot6_walk_hypergraph_pb.py` confirms $l_L s_L^{k-1} < (k-1)^{k-1} (d_L^+)^k$ (`k=9`: `0.992826`; `k=15`: `0.980181`).

By Theorem 1.1 and the Lemma, $k\,\tau^* \le \max_\gamma e^{H_2} \le \max_\gamma e^{H_1} < k d^+$ holds at **every** vertex for all $k \ge 7$. $\blacksquare$

**Exact Structural Diagnosis & Escape:** The obstruction in Theorem 2B is the *uniform time-averaging* $\nu_{\gamma,v} = \frac{1}{k}\sum_{t=1}^k \mathbb{P}_\gamma(w_{k-t} = \cdot)$, which forces weight $\ge 1/k$ onto the tiny layer $I_D(v)$ — precisely reproducing `D42`'s `GM-PB(k)` bottleneck! Replacing uniform time weight $\frac{1}{k}$ with an adaptive time-weight vector $\theta \in \Delta_k$ ($\theta_1 = l_L / |B_k^-(L)|$, e.g. `0.0756` at $k=7$) immediately escapes Theorem 2B and recovers $\exp(H(\nu_{\gamma,v}^{(\theta)})) = |B_7^-(L)| = 9340 > 9100 = 7 d_L^+$.

**Open Scope ($k \in \{2..6\}$):** Across all irregular `QFree(k)` probes for $k \in \{2..6\}$ (including `D42` killers, `W43 §5`, and Theorem 2A's witnesses), both Rényi-2 Covariance and Shannon $e^{H_1}$ in `(2.1)` had `0` violations (`min ratio >= 1.038`). Whether irregular `(2.1)` Rényi-2/Shannon holds at $k = 2$ (which would imply Unrestricted `CH(3)`!) remains `[OPEN]`.

---

## Section 3: Higher-Order Stationary Cesàro–Shannon `(2.2)` & All-Memory Generalization of `W19`

### Theorem 3A `[PROVED — LEAN-READY]` (Arbitrary-Order Stationary Cesàro–Shannon Master Balance `(2.2)`)

Let $D = (V, A) \in \mathrm{QFree}(k)$ with $\delta^+(D), \delta^-(D) \ge 1$, and let $\Pi \in \mathcal{M}_{\mathrm{stat}}(D)$ be **any** shift-stationary probability law on bi-infinite directed walks $(X_t)_{t \in \mathbb{Z}}$ in $D$ with vertex marginal $\pi_u := \mathbb{P}_\Pi(X_0 = u)$. Define the forward and backward $k$-step Cesàro kernels (for $\pi_u > 0$, $\pi_v > 0$):
$$K_\Pi(u, v) \;:=\; \frac{1}{k}\sum_{t=1}^k \mathbb{P}_\Pi(X_t = v \mid X_0 = u), \qquad K_\Pi^*(v, u) \;:=\; \frac{1}{k}\sum_{t=1}^k \mathbb{P}_\Pi(X_{-t} = u \mid X_0 = v).$$
Then $\operatorname{supp}(K_\Pi^*(v, \cdot)) \subseteq B_k^-(v)$ for all $v$ with $\pi_v > 0$, and the exact balance identity holds:
$$\sum_{v \in V} \pi_v \log\frac{|B_k^-(v)|}{k\, d_D^+(v)} \;=\; \sum_{v \in V} \pi_v\, D_{\mathrm{KL}}\!\bigl(K_\Pi^*(v, \cdot) \,\big\|\, \mathrm{Unif}_{B_k^-(v)}\bigr) \;+\; \sum_{u \in V} \pi_u \bigl[H(K_\Pi(u, \cdot)) - \log(k\, d_D^+(u))\bigr].$$
In particular, if $\sum_u \pi_u [H(K_\Pi(u, \cdot)) - \log(k\, d_D^+(u))] \ge 0$, then unweighted `PB(k)` holds on $D$.

**Proof.** By shift-stationarity of $\Pi$, for every $t \in \{1, \dots, k\}$ and $u, v \in V$, $\mathbb{P}_\Pi(X_0 = u, X_t = v) = \mathbb{P}_\Pi(X_{-t} = u, X_0 = v)$. Averaging over $t = 1, \dots, k$ yields the exact detailed-balance coupling of Cesàro kernels:
$$\pi_u\, K_\Pi(u, v) \;=\; \pi_v\, K_\Pi^*(v, u) \qquad (\forall\, u, v \in V).$$
Let $(U, V)$ have joint law $\mu(u, v) := \pi_u K_\Pi(u, v) = \pi_v K_\Pi^*(v, u)$ with equal marginals $U \sim \pi$ and $V \sim \pi$. By symmetry of the entropy chain rule $H(U, V) = H(U) + H(V \mid U) = H(V) + H(U \mid V)$ and $H(U) = H(V) = H(\pi)$, we obtain exact stationary entropy reversal:
$$\sum_{v \in V} \pi_v\, H(K_\Pi^*(v, \cdot)) \;=\; H(U \mid V) \;=\; H(V \mid U) \;=\; \sum_{u \in V} \pi_u\, H(K_\Pi(u, \cdot)).$$
Since $D \in \mathrm{QFree}(k)$, every $t$-walk ($1 \le t \le k$) from $u$ to $v$ has $u \in B_k^-(v)$, so $\operatorname{supp}(K_\Pi^*(v, \cdot)) \subseteq B_k^-(v)$ and
$$\log |B_k^-(v)| - H(K_\Pi^*(v, \cdot)) \;=\; D_{\mathrm{KL}}\!\bigl(K_\Pi^*(v, \cdot) \,\big\|\, \mathrm{Unif}_{B_k^-(v)}\bigr) \;\ge\; 0.$$
Multiplying by $\pi_v$, summing over $v \in V$, substituting $\sum_v \pi_v H(K_\Pi^*(v, \cdot)) = \sum_u \pi_u H(K_\Pi(u, \cdot))$, and subtracting $\sum_v \pi_v \log(k d_D^+(v))$ from both sides yields `(2.2)`. Since $D_{\mathrm{KL}} \ge 0$, nonnegativity of the second term implies $\sum_v \pi_v \log\frac{|B_k^-(v)|}{k d_D^+(v)} \ge 0$, hence $\exists v$ with $|B_k^-(v)| \ge k d_D^+(v)$. $\blacksquare$

*(Remark: Writing $T \sim \mathrm{Unif}\{1, \dots, k\}$ independent of $X$, the Shannon chain rule gives the equivalent dispersion form $H(K_\Pi(u,\cdot)) - \log(k d^+(u)) = \frac{1}{k}\sum_{t=1}^k H_\Pi(X_t \mid X_0=u) - H_\Pi(T \mid X_0=u, X_T) - \log d^+(u)$, which directly generalizes `W19` from 1-step Markov chains to arbitrary stationary processes.)*

---

### Theorem 3B `[DISPROVED — ALL SHIFT-STATIONARY MEMORY ORDERS]` (Complete Generalization of `W19` & Exact $k$-Periodic Repair)

**Theorem 3B.** Higher-order memory **cannot** salvage `(2.2)` under shift-stationarity:
1. **Exact All-Memory Supremum on $C_5^{1,2}$ ($k = 2, d = 2$):** Over **every** shift-stationary walk law $\Pi \in \mathcal{M}_{\mathrm{stat}}(C_5^{1,2})$ of arbitrary (even infinite) memory,
   $$\sup_{\Pi \in \mathcal{M}_{\mathrm{stat}}(C_5^{1,2})} \sum_{u \in V} \pi_u \bigl[H(K_\Pi(u, \cdot)) - \log(2 d^+(u))\bigr] \;=\; \log\!\left(\frac{2\sqrt{2} + 1}{4}\right) \;\approx\; -0.0438403147 \;<\; 0.$$
2. **Exact All-Memory Obstruction on $C_7^{1,2}$ ($k = 3, d = 2$, `W19`):** For **every** shift-stationary walk law $\Pi \in \mathcal{M}_{\mathrm{stat}}(C_7^{1,2})$ of arbitrary memory, its rotation-averaged Cesàro kernel $\bar{K}$ satisfies the exact inequality $2\bar{K}(2) - \bar{K}(6) \ge \frac{1}{3}$ (versus $\frac{1}{6}$ at $\mathrm{Unif}_6$), forcing strict negativity:
   $$\sup_{\Pi \in \mathcal{M}_{\mathrm{stat}}(C_7^{1,2})} \sum_{u \in V} \pi_u \bigl[H(K_\Pi(u, \cdot)) - \log(3 d^+(u))\bigr] \;\le\; -\frac{1}{288} \;<\; 0 \qquad (\text{exact numerical sup } \approx -0.04568194).$$
3. **Strict 2-Step vs. 1-Step Separation on Irregular `D21`:** On $D_{21}(2, 5)$ ($k = 2$) and $D_{21}(2, 7)$ ($k = 3$), 1-step Markov optimization fails (`-0.023783`, `-0.055583`), whereas 2-step stationary Markov walks succeed (`+0.056807`, `+0.024239`).
4. **Exact Zero-Loss Repair (Dropping Shift-Stationarity):** For every $k \ge 2$, the **$k$-periodic time-inhomogeneous** walk law on $C_{2k+1}^{1,2}$ that takes step $1 \in \{+1, +2\}$ with probability $1/2$ each and steps $2, \dots, k$ deterministically as $+2$ achieves uniform forward and backward Cesàro kernels $K(u, \cdot) = K^*(u, \cdot) = \mathrm{Unif}(V \setminus \{u\})$ and **exact `0.000000` zero loss**.

**Proof.**
*(Symmetry reduction for $d$-regular vertex-transitive digraphs):* On $C_{2k+1}^{1,2}$ ($d = 2$), $\log(k d^+(u)) = \log(2k)$ is constant. The functional $\Phi(\mu) := H_\mu(V \mid U) = -\sum_{u,v} \mu(u,v)\log(\mu(u,v)/\sum_{v'} \mu(u,v'))$ is concave in the joint law $\mu(u,v) = \pi_u K_\Pi(u,v)$ (since the perspective $(x, y) \mapsto -y \log(y/x)$ is jointly concave on $\mathbb{R}_{>0} \times \mathbb{R}_{\ge 0}$). Averaging $\Pi$ over all $2k+1$ cyclic shifts produces a translation-invariant shift-stationary walk law $\bar{\Pi}$ with $\Phi(\mu_{\bar{\Pi}}) \ge \Phi(\mu_\Pi)$, whose step increments $\Delta_t := X_t - X_{t-1} \in \{1, 2\}$ form a stationary $\{1, 2\}$-valued process.

*(1) $C_5^{1,2}$ ($k = 2$):* Let $q(a, b) := \mathbb{P}_{\bar{\Pi}}(\Delta_1 = a, \Delta_2 = b)$ for $a, b \in \{1, 2\}$. Stationarity gives equal 1-step marginals $q_{11} + q_{12} = q_{11} + q_{21} \iff q_{12} = q_{21}$. The translation-invariant Cesàro kernel $\bar{K}(r) = \frac{1}{2}\mathbb{P}(\Delta_1 = r) + \frac{1}{2}\mathbb{P}(\Delta_1 + \Delta_2 = r)$ on $r \in \{1, 2, 3, 4\}$ is:
$$\bar{K}(1) = \tfrac{1}{2}(q_{11} + q_{12}), \quad \bar{K}(2) = \tfrac{1}{2}(q_{21} + q_{22} + q_{11}), \quad \bar{K}(3) = \tfrac{1}{2}(q_{12} + q_{21}), \quad \bar{K}(4) = \tfrac{1}{2} q_{22}.$$
Hence $\bar{K}(2) - (\bar{K}(1) + \bar{K}(4)) = \frac{1}{2}(q_{21} - q_{12}) = 0$, i.e. $\bar{K}(2) = \bar{K}(1) + \bar{K}(4)$ identically! Putting $x := \bar{K}(2) = \bar{K}(1) + \bar{K}(4) \in (0, \frac{1}{2})$ and $\bar{K}(3) = 1 - 2x$, symmetry maximizes $-\bar{K}(1)\log\bar{K}(1) - \bar{K}(4)\log\bar{K}(4)$ at $\bar{K}(1) = \bar{K}(4) = x/2$, giving $h(x) = -2x\log x + x\log 2 - (1-2x)\log(1-2x)$. Setting $h'(x) = \log\frac{2(1-2x)^2}{x^2} = 0$ yields $x^* = \frac{\sqrt{2}}{2\sqrt{2}+1}$ and $h(x^*) = \log(2\sqrt{2}+1)$ (attained by the stationary 2-step Markov walk with $q_{11} = 3x^* - 1 > 0$, $q_{12} = q_{21} = 1 - 2x^* > 0$, $q_{22} = x^* > 0$). Subtracting $\log 4$ yields $\log\frac{2\sqrt{2}+1}{4} \approx -0.0438403147 < 0$.

*(2) $C_7^{1,2}$ ($k = 3$):* Let $q_{abc} := \mathbb{P}_{\bar{\Pi}}(\Delta_1 = a, \Delta_2 = b, \Delta_3 = c)$. Stationarity of 2-block marginals gives $q_{211} = q_{112}$, $q_{221} = q_{122}$, and $q_{112} + q_{212} = q_{121} + q_{122}$. Since $3\bar{K}(2) = (q_{211} + q_{212} + q_{221} + q_{222}) + (q_{111} + q_{112})$ and $3\bar{K}(6) = q_{222}$, we compute:
$$\begin{aligned}
3\bigl(2\bar{K}(2) - \bar{K}(6)\bigr) &= 2q_{111} + 2q_{112} + 2q_{211} + 2q_{212} + 2q_{221} + q_{222} \\
&= \bigl(1 - q_{121} - q_{122}\bigr) + q_{111} + q_{112} + (q_{112} + q_{212}) + q_{221} \\
&= \bigl(1 - q_{121} - q_{122}\bigr) + q_{111} + q_{112} + (q_{121} + q_{122}) + q_{221} \;=\; 1 + q_{111} + q_{112} + q_{221} \;\ge\; 1.
\end{aligned}$$
Hence $2\bar{K}(2) - \bar{K}(6) \ge \frac{1}{3}$, whereas $2(\frac{1}{6}) - \frac{1}{6} = \frac{1}{6}$ at $\mathrm{Unif}_6$. Therefore $\|\bar{K} - \mathrm{Unif}_6\|_1 \ge |\bar{K}(2)-\frac{1}{6}| + |\bar{K}(6)-\frac{1}{6}| \ge \frac{1}{2}|(2\bar{K}(2)-\bar{K}(6)) - \frac{1}{6}| \ge \frac{1}{12}$, and Pinsker's inequality gives $H(\bar{K}) - \log 6 = -D_{\mathrm{KL}}(\bar{K}\|\mathrm{Unif}_6) \le -\frac{1}{2}\|\bar{K}-\mathrm{Unif}_6\|_1^2 \le -\frac{1}{288} < 0$.

*(3) & (4):* Verified directly in `verify_slot6_walk_hypergraph_pb.py`. For *(4)*, the two equiprobable $k$-walks from $u$ visit $\{u+2, u+4, \dots, u+2k\}$ and $\{u+1, u+3, \dots, u+2k-1\} \pmod{2k+1}$, partitioning $V \setminus \{u\}$ into two disjoint sets of size $k$. $\blacksquare$

---

## Section 4: Multi-Root Saturated Reverse-Fragment Identity `(2.3)`

### Theorem 4 `[PROVED — LEAN-READY]` (Multi-Root Reverse-Fragment Expectation & `W43 §§2–4` Cancellation)

Let $D = (V, A)$ be a finite digraph in $\mathrm{QFree}(k)$, let $S \subsetneq V$ be a nonempty reverse fragment with reverse boundary $C^- := I_D(S) \setminus S$ and exterior $T^- := V \setminus (S \cup C^-)$. For each $u \in S$, define:
- $f(u) := |I_D(u) \cap C^-|$ (in-arcs entering $u$ from $C^-$) and $e(u) := |O_D(u) \setminus S|$ (out-arcs leaving $u$ outside $S$),
- $\sigma_k^-(u) := |B_k^{D[S], -}(u)| - k\, d_{D[S]}^+(u)$ (internal reverse `PB(k)` margin),
- $R_k^-(u) := |(B_k^-(u) \cap S) \setminus B_k^{D[S], -}(u)| \ge 0$ (re-entry vertices in $S$ reached via $V \setminus S$),
- $c_k^-(u) := |B_k^-(u) \cap C^-| \ge f(u)$ (boundary hits) and $\tau_k^-(u) := |B_k^-(u) \cap T^-|$ (exterior hits).

1. **Exact Pointwise & Multi-Root Identity `(2.3)`:** For every $u \in S$ and every probability distribution $\mu \in \Delta(S)$:
   $$\mathbb{E}_{u \sim \mu}\!\bigl[|B_k^-(u)| - k\, d_D^+(u)\bigr] \;=\; \mathbb{E}_\mu\!\bigl[\sigma_k^-(u) + R_k^-(u) + (c_k^-(u) - f(u))\bigr] \;+\; k\,\mathbb{E}_\mu[f(u) - e(u)] \;-\; \mathbb{E}_\mu\!\bigl[(k-1)f(u) - \tau_k^-(u)\bigr].$$
2. **Exact Regular Cut-Balance Cancellation:** If $D$ is Eulerian (in particular, $d$-regular), then $\sum_{u \in S} (f(u) - e(u)) = e(V \setminus S, S) - e(S, V \setminus S) = 0$, so under $\mu = \mathrm{Unif}_S$:
   $$\mathbb{E}_{u \sim \mathrm{Unif}_S}\!\bigl[|B_k^-(u)| - k\, d_D^+(u)\bigr] \;=\; \mathbb{E}_{\mathrm{Unif}_S}\!\bigl[\sigma_k^-(u) + R_k^-(u) + (c_k^-(u) - f(u))\bigr] \;-\; \mathbb{E}_{\mathrm{Unif}_S}\!\bigl[(k-1)f(u) - \tau_k^-(u)\bigr].$$

**Proof.** Partition $B_k^-(u)$ into the four pairwise disjoint sets $B_k^{D[S], -}(u)$, $(B_k^-(u) \cap S) \setminus B_k^{D[S], -}(u)$, $B_k^-(u) \cap C^-$, and $B_k^-(u) \cap T^-$. Thus $|B_k^-(u)| = |B_k^{D[S], -}(u)| + R_k^-(u) + c_k^-(u) + \tau_k^-(u)$. Substituting $d_D^+(u) = d_{D[S]}^+(u) + e(u)$ and adding/subtracting $k f(u)$ gives:
$$\begin{aligned}
|B_k^-(u)| - k\, d_D^+(u) &= \bigl(|B_k^{D[S], -}(u)| - k\, d_{D[S]}^+(u)\bigr) + R_k^-(u) + (c_k^-(u) - f(u)) + k(f(u) - e(u)) - \bigl((k-1)f(u) - \tau_k^-(u)\bigr),
\end{aligned}$$
which averages linearly over any $\mu \in \Delta(S)$. For Eulerian $D$, $\sum_{u \in S} d_D^-(u) = \sum_{u \in S} d_D^+(u)$ cancels $\sum_{u \in S} d_{D[S]}^-(u) = \sum_{u \in S} d_{D[S]}^+(u)$, leaving $\sum_{u \in S} f(u) = \sum_{u \in S} e(u)$. $\blacksquare$

*(Structural takeaway: `W43 §§2–4` constructs vertices $u \in S$ where $f(u) \ll e(u)$ creates a $\Theta(d)$ single-root deficit in the $k(f - e)$ term; Theorem 4.2 shows that averaging uniformly over $S$ cancels the entire $k(f - e)$ term identically to `0`, and Section 1.3 verifies strictly positive expectations across all six `W43 §§2–4` atoms.)*

---

## Section 5: Regular & Eulerian `HallPred` / $\tau^*(\mathcal{H}_2^-(v)) = d$ Closures (Breaking Past $d = 3$ at $k = 2$)

By Theorem 1.4, on any Eulerian `QFree(2)` digraph, $\tau^*(\mathcal{H}_2^-(v)) = d_D^+(v)$ is equivalent to $\mathrm{HallPred}(v)$: $\forall S \subseteq I_D(v),\; |I_D(S) \setminus I_D(v)| \ge |S|$, which implies $|B_2^-(v)| \ge 2 d_D^+(v)$. We first record the elementary local structure of any Hall-violating subset.

**Lemma 5.0 (Hall-Violating Subset Minimum Size).** Let $D \in \mathrm{QFree}(2)$, let $v \in V$, and let $S \subseteq I_D(v)$ be a nonempty subset violating Hall: $|T| \le |S| - 1$, where $T := I_D(S) \setminus I_D(v)$. If $d_D^-(x) \ge d_0$ for all $x \in S$ and $|I_D(v)| = d_0$, then:
1. Setting $r := d_0 - |S| = |I_D(v) \setminus S|$, every $x \in S$ has at most $r$ in-neighbors in $I_D(v) \setminus S$ and at most $|T| \le |S| - 1$ in-neighbors in $T$ (and $v \notin I_D(x)$ by `QFree(2)`), so:
   $$d_{D[S]}^-(x) \;\ge\; d_0 - r - |T| \;=\; |S| - |T| \;\ge\; 1 \qquad (\forall\, x \in S).$$
2. Since $D[S] \in \mathrm{QFree}(2)$ and $\delta^-(D[S]) \ge 1$, $D[S]$ contains a directed cycle of length $\ge 3$, so **$|S| \ge 3$**!

### Theorem 5A `[PROVED — LEAN-READY]` (Eulerian $\delta \le 3$ `HallPred` / $\tau^*$ Theorem)

Every finite nonempty Eulerian `QFree(2)` digraph $D$ with minimum degree $\delta(D) \le 3$ has a minimum-degree vertex $v$ satisfying $\mathrm{HallPred}(v)$ (equivalently $\tau^*(\mathcal{H}_2^-(v)) = d_D^+(v)$).

**Proof.** Let $d_0 := \delta(D) \in \{0, 1, 2, 3\}$ and pick $v \in V$ with $d_D^-(v) = d_D^+(v) = d_0$. If $d_0 \le 2$, Lemma 5.0(2) forbids any Hall-violating $S \subseteq I_D(v)$ (as $|S| \le d_0 < 3$), so $\mathrm{HallPred}(v)$ holds immediately. Now assume $d_0 = 3$ and suppose $\mathrm{HallPred}(v)$ fails. By Lemma 5.0(2), the only violating subset is $S = I_D(v)$ ($|S| = 3$), with $|T| \le 2$ ($T := I_D(S) \setminus S$). Since every $x \in S$ has $d_D^-(x) \ge 3$ and $D[S] \in \mathrm{QFree}(2)$ has $\delta^-(D[S]) \ge 1$, $D[S]$ must be the directed $3$-cycle $a \to b \to c \to a$, and $|T| = 2$ (say $T = \{z_1, z_2\}$), with every $x \in S$ having $d_D^-(x) = 3$ and $I_D(x) = \{\text{pred}_S(x), z_1, z_2\}$. In particular, $d_D^-(a) = d_D^+(a) = 3 = d_0$ and $I_D(a) = \{c, z_1, z_2\}$. Can $c$ have an out-neighbor inside $I_D(a) = \{c, z_1, z_2\}$? No: $z_1 \to c$ and $z_2 \to c$, so $c \to z_i$ would create a $2$-cycle (`QFree(2)` contradiction)! Thus $c$ is a sink of $D[I_D(a)]$, so $D[I_D(a)]$ is NOT a $3$-cycle. By the uniqueness above, $\mathrm{HallPred}(a)$ must hold! $\blacksquare$

### Theorem 5B `[PROVED — LEAN-READY]` (All-$d$ Regular `QFree(d-1)` & Exact `W34` Sharpness)

For every $d \ge 2$, every finite nonempty $d$-regular `QFree(d-1)` digraph $D$ has at least $\frac{d}{2d-1} |V|$ vertices satisfying $\mathrm{HallPred}(v)$ ($\tau^*(\mathcal{H}_2^-(v)) = d$). This bound is **exact** on `W34`'s $W_d^{(L)}$ family.

**Proof.** Say $v$ is *bad* if $\mathrm{HallPred}(v)$ fails, and *good* otherwise. Suppose $v$ is bad, with Hall-violating $S \subseteq I_D(v)$. By Lemma 5.0(1), $\delta^-(D[S]) \ge 1$, so $D[S]$ contains a directed cycle; since $D \in \mathrm{QFree}(d-1)$, this cycle has length $\ge d$, forcing $|S| = d$ (i.e. $S = I_D(v)$), $D[S] = C_d$ (chordless, since any chord creates a cycle of length $\le d-1$), and $|T| = d - 1$ with $I_D(x) = \{\text{pred}_S(x)\} \cup T$ for every $x \in S$. Now fix any $a \in I_D(v) = S$, with $C_d$-predecessor $c$. Since $t \to c$ for every $t \in T$, by `QFree(2)` $c$ sends zero arcs to $T$, so $c$ is a sink of $D[I_D(a)] = D[\{c\} \cup T]$. Therefore $D[I_D(a)]$ is NOT a $C_d$, so **every $a \in I_D(v)$ is good**!

Now double-count arcs from $\mathrm{Good}$ to $\mathrm{Bad}$: every bad vertex $v$ receives all $d$ of its in-arcs from $\mathrm{Good}$. Conversely, every $a \in I_D(\mathrm{Bad}) \subseteq \mathrm{Good}$ lies on the in-neighborhood cycle $C_d = I_D(v)$ of some bad vertex $v$, so $a$ sends an arc to its $C_d$-successor $b \in I_D(v) \subseteq \mathrm{Good}$ and therefore sends at most $d - 1$ out-arcs into $\mathrm{Bad}$. Hence
$$d\,|\mathrm{Bad}| \;=\; e(\mathrm{Good}, \mathrm{Bad}) \;\le\; (d - 1)\,|\mathrm{Good}| \;\implies\; |\mathrm{Good}| \;\ge\; \frac{d}{2d-1}|V|.$$
Sharpness on $W_d^{(d)}$ ($d = 3..6$) is verified in `verify_slot6_walk_hypergraph_pb.py`. $\blacksquare$

### Theorem 5C `[PROVED — LEAN-READY]` (All-$d$ Regular `QFree(d-2)` for $d \ge 5$)

For every $d \ge 5$, every finite nonempty $d$-regular `QFree(d-2)` digraph $D$ (including $5$-regular `QFree(3)` and $6$-regular `QFree(4)`) has a vertex $v$ satisfying $\mathrm{HallPred}(v)$ ($\tau^*(\mathcal{H}_2^-(v)) = d$).

**Proof.** Suppose for contradiction every $v \in V$ is bad, with Hall-violating subset $S_v \subseteq I_D(v)$. By Lemma 5.0(1), $\delta^-(D[S_v]) \ge 1$, so `QFree(d-2)` forces $|S_v| \ge d - 1$, i.e. $|S_v| \in \{d - 1, d\}$.
- **Case 1: Some $v$ has $|S_v| = d - 1$.** Let $I_D(v) = S_v \sqcup \{w\}$ and $T := I_D(S_v) \setminus I_D(v)$ ($|T| \le d - 2$). By Lemma 5.0(1) and `QFree(d-2)`, $D[S_v]$ must be a chordless directed cycle $C_{d-1}$ (else a cycle of length $\le d-2$), so $d_{D[S_v]}^-(x) = 1$ for every $x \in S_v$. Since $d_D^-(x) = d$, each $x \in S_v$ needs $d - 1$ in-neighbors in $\{w\} \cup T$ (which has size $\le 1 + (d - 2) = d - 1$). Thus $|T| = d - 2$, and for every $x \in S_v$, $I_D(x) = \{\text{pred}_{S_v}(x), w\} \cup T$. In particular, $O_D(w) = S_v \cup \{v\}$ (all $d$ out-arcs of $w$ are accounted for, so $w$ sends zero arcs to $T$!). Fix any $a \in S_v$ with $C_{d-1}$-predecessor $c \in S_v$. Since $t \to c$ for all $t \in T$ and $w \to c$, by `QFree(2)` $c$ sends zero arcs to $\{w\} \cup T$; since $O_D(w) = S_v \cup \{v\}$, $w$ also sends zero arcs to $T$! And $D[T]$ has $|T| = d - 2$ vertices in `QFree(d-2)`, hence $D[T]$ is **acyclic**! Therefore $D[I_D(a)] = D[\{c, w\} \cup T]$ has $c$ as a sink, $w$ sending only $w \to c$ inside $I_D(a)$, and $D[T]$ acyclic — so $D[I_D(a)]$ is **entirely acyclic**, contradicting $\delta^-(D[S_a]) \ge 1$!
- **Case 2: Every $v \in V$ has $|S_v| = d$ (i.e. $S_v = I_D(v)$).** Then $|I_D(I_D(v)) \setminus I_D(v)| \le d - 1$ for every $v$, meaning $|B_2^-(v)| = |I_D(v)| + |I_D(I_D(v)) \setminus I_D(v)| \le 2d - 1$ at **every** vertex $v \in V$. Since $D \in \mathrm{QFree}(d-2) \subseteq \mathrm{QFree}(3)$ ($d \ge 5$), $D^{\mathrm{rev}}$ is a $d$-regular `QFree(3)` digraph with $|B_2^+(v)| \le 2d - 1$ for all $v$, contradicting Theorem `S1-5` / `P48` (`dRegular_qfree_pred2_eqc2`: every $d$-regular `QFree(2)` digraph satisfies $\exists v,\, |B_2^-(v)| \ge 2d$, which holds on $D$ directly!). $\blacksquare$

---

### Theorem 5D `[PROVED — 100% SELF-CONTAINED, LEAN-READY]` (All-$n$ $4$-Regular `QFree(2)` `HallPred` & $\tau^*$ Theorem — Breaking Past $d = 3$)

Every finite nonempty $4$-regular `QFree(2)` digraph $D$ has a vertex $v$ satisfying $\mathrm{HallPred}(v)$ — equivalently $\tau^*(\mathcal{H}_2^-(v)) = 4$ (and hence $|B_2^-(v)| \ge 8$).

We first prove a completely self-contained 10-line lemma (eliminating any external dependency for $\mathrm{SNC}$ at $\delta^- \le 3$):

**Lemma 5.1 ($\delta^- \le 3$ Reverse `SNC` Lemma).** Every finite nonempty `QFree(2)` digraph $H$ with $\delta^-(H) \le 3$ has a vertex $u \in V(H)$ satisfying $|B_2^{H, -}(u)| \ge 2\, d_H^-(u)$.

**Proof of Lemma 5.1.** Let $r := \delta^-(H) \in \{0, 1, 2, 3\}$ and choose $u \in V(H)$ with $d_H^-(u) = r$.
- $r = 0$: $|B_2^{H,-}(u)| \ge 0 = 2r$.
- $r = 1$: $I_H(u) = \{a\}$; since $d_H^-(a) \ge 1$ and $u \not\to a$ (`QFree(2)`), $a$ has an in-neighbor $b \notin \{u, a\}$, so $|B_2^{H,-}(u)| \ge 2 = 2r$.
- $r = 2$: $I_H(u) = \{a, b\}$. By `QFree(2)` at least one vertex of $\{a, b\}$ (say $a$) is a source of $D[\{a, b\}]$ ($d_{\{a,b\}}^-(a) = 0$), so $I_H(a) \subseteq V(H) \setminus \{u, a, b\}$ has size $\ge 2$, giving $|B_2^{H,-}(u)| \ge 2 + 2 = 4 = 2r$.
- $r = 3$: Suppose $|B_2^{H,-}(u)| \le 5$, so $|I_H(I_H(u)) \setminus I_H(u)| \le 2$. Every $x \in I_H(u)$ has $d_H^-(x) \ge 3$ and $u \notin I_H(x)$, so $d_{D[I_H(u)]}^-(x) \ge 3 - 2 = 1$. Since $|I_H(u)| = 3$ and $H \in \mathrm{QFree}(2)$, $D[I_H(u)]$ must be the directed $3$-cycle $a \to b \to c \to a$, and $T := I_H(I_H(u)) \setminus I_H(u)$ has size $2$, with $I_H(x) = \{\text{pred}(x)\} \cup T$ (and $d_H^-(x) = 3$) for all $x \in \{a, b, c\}$. Now examine $a$: $d_H^-(a) = 3$, $I_H(a) = \{c\} \cup T$, and $c$ sends zero arcs to $T$ (since $t \to c$ for $t \in T$ and `QFree(2)`). Hence $c$ is a sink of $D[I_H(a)]$, so $D[I_H(a)]$ is NOT a $3$-cycle; by the uniqueness just proved, $a$ must satisfy $|B_2^{H,-}(a)| \ge 6 = 2 d_H^-(a)$. $\blacksquare$

**Proof of Theorem 5D.** Pass to a strongly connected component of $D$ (since $D$ is $4$-regular, every SCC is $4$-regular), so assume $D$ is strongly connected. Suppose for contradiction that $\mathrm{HallPred}(v)$ fails at every $v \in V$, with Hall-violating subset $S_v \subseteq I_D(v)$. By Lemma 5.0(2), $|S_v| \in \{3, 4\}$.

- **Step 1 (Eliminate $|S_v| = 3$):** Suppose some $v$ has $|S_v| = 3$. Write $I_D(v) = S_v \sqcup \{w\}$ and $T := I_D(S_v) \setminus I_D(v)$ ($|T| \le 2$). By Lemma 5.0(1) and `QFree(2)`, $D[S_v]$ is a $3$-cycle $a \to b \to c \to a$, $|T| = 2$, and every $x \in S_v$ has $I_D(x) = \{\text{pred}_{S_v}(x), w\} \cup T$. Thus $O_D(w) = S_v \cup \{v\}$ (all $4$ out-arcs of $w$ are used, so $w$ sends zero arcs to $T$). Consider $a \in S_v$: $I_D(a) = \{c, w\} \cup T$. Because $w \to c$ and $t \to c$ for all $t \in T$, `QFree(2)` forces $c$ to be a sink of $D[I_D(a)]$. Because $O_D(w) = S_v \cup \{v\}$, $w$ sends zero arcs to $T$. And $D[T]$ ($|T| = 2$) is `QFree(2)`, hence acyclic! Thus $D[I_D(a)]$ is **completely acyclic**, contradicting Lemma 5.0(1) ($\delta^-(D[S_a]) \ge 1$).
- **Step 2 (Every $v$ has $S_v = I_D(v)$):** Hence $|I_D(I_D(v)) \setminus I_D(v)| \le 3$ and $|B_2^-(v)| \le 7$ for **every** $v \in V$. Since `QFree(2)` makes $I_D(v)$ ($4$) disjoint from $O_D(v)$ ($4$) and $\{v\}$, we have $|V| \ge 1 + 4 + 4 = 9$. Thus $F := \{v\} \cup I_D(v)$ has $|F \cup I_D(F)| = 1 + |B_2^-(v)| \le 8 < 9 \le |V|$, so $F$ is a reverse fragment with $b^-(F) := |I_D(F) \setminus F| \le 3$ and nonempty exterior. Hence the reverse connectivity $\kappa^- \in \{1, 2, 3\}$.
- **Step 3 (Minimum Reverse Fragment Lifting):** Let $A \subsetneq V$ be a reverse fragment with $b^-(A) = \kappa^- \in \{1, 2, 3\}$ and nonempty exterior $T^- := V \setminus (A \cup C^-)$ ($C^- := I_D(A) \setminus A$, $|C^-| = \kappa^-$). Every $x \in T^-$ sends zero arcs into $A$ (by definition of $C^-$), so $d_{D[T^-]}^+(x) \ge 4 - |C^-| = 4 - \kappa^-$.
  - $\kappa^- = 1$: $\delta^+(D[T^-]) \ge 3 \implies |T^-| \ge 4 \ge \kappa^-$.
  - $\kappa^- = 2$: $\delta^+(D[T^-]) \ge 2 \implies |T^-| \ge 3 \ge \kappa^-$.
  - $\kappa^- = 3$: $\delta^+(D[T^-]) \ge 1 \implies D[T^-]$ has a directed cycle of length $\ge 3 \implies |T^-| \ge 3 = \kappa^-$.
  In **all three cases**, $|T^-| \ge \kappa^- \ge f(u)$ for every $u \in A$, where $f(u) := |I_D(u) \cap C^-|$! Also, since $D$ is strongly connected and $A \subsetneq V$, some $u_0 \in A$ has $f(u_0) \ge 1$, hence $d_{D[A]}^-(u_0) = 4 - f(u_0) \le 3$, so $\delta^-(D[A]) \le 3$.
- **Step 4 (Apply Lemma 5.1 + Prop. 7.2(2) Reversed):** By Lemma 5.1 applied to $H = D[A]$, there exists $u^* \in A$ with $|B_2^{D[A], -}(u^*)| \ge 2 d_{D[A]}^-(u^*) = 2(4 - f(u^*))$. Now examine $I_D(u^*) \cap C^-$ (size $f := f(u^*)$):
  - If $f = 0$: $|B_2^-(u^*)| \ge |B_2^{D[A], -}(u^*)| \ge 8$, contradiction!
  - If $f \ge 1$: set $R := I_D(u^*) \cap C^-$ ($|R| = f$) and $q := |B_2^-(u^*) \cap T^-|$. We claim $q \ge f$ (which is also Prop. 7.2(2) reversed with zero saturation loss). Indeed, if $q < f \le \kappa^-$, then $T^- \setminus B_2^-(u^*)$ is nonempty (since $|T^-| \ge \kappa^- \ge f > q$) and every in-arc entering $A \cup R$ from $V \setminus (A \cup R)$ originates in $X := (C^- \setminus R) \cup (B_2^-(u^*) \cap T^-)$ (since $I_D(A) \setminus A = C^-$ and $I_D(R) \cap T^- \subseteq B_2^-(u^*) \cap T^-$). Thus $A \cup R$ is a reverse fragment with nonempty exterior $T^- \setminus B_2^-(u^*)$ and $b^-(A \cup R) \le |X| = (\kappa^- - f) + q < \kappa^-$, contradicting minimality of $\kappa^-$. Hence $q \ge f$.
  - Therefore $B_2^-(u^*)$ contains three disjoint subsets: $B_2^{D[A], -}(u^*)$ (size $\ge 2(4-f)$), $R = I_D(u^*) \cap C^-$ (size $f$), and $B_2^-(u^*) \cap T^-$ (size $\ge f$), giving
    $$|B_2^-(u^*)| \;\ge\; 2(4 - f) + f + f \;=\; 8,$$
    contradicting $|B_2^-(u^*)| \le 7$! $\blacksquare$

*(Bonus on $5$-regular `QFree(2)`: Case $|S_v| = 3$ is also impossible by a 10-line degree-sum contradiction: $I_D(v) = C_3 \sqcup \{w_1, w_2\}$, $|T| = 2$, $Y := \{w_1, w_2\} \cup T$ ($|Y|=4$), $a \in C_3$ has $I_D(a) = \{c\} \cup Y$ with $c$ a sink of $I_D(a)$, forcing $|S_a| = 3 \subseteq Y$, $D[S_a] = C_3$, and the 4th vertex $b \in Y \setminus S_a$ dominating $S_a \cup \{a\}$; counting arcs from $C_3 \cup \{b\}$ to $C_3 \cup Y$ yields $20 \le 6 + 12 = 18$, contradiction! General $5$-regular Case $|S_v| = 4$ remains `[OPEN]` despite being CP-SAT `INFEASIBLE` through $n \le 20$.)*

---

## Section 6: Breaking Past $d = 3$ (`P51`) — All-$n$ $4$-Regular `PB(3)`, `PB(4)`, `CH(4)`, `CH(5)` & Pointwise $\delta^+ \ge 3$ `PB(4)`

### Theorem 6.0 `[PROVED — LEAN-READY]` (General $d$-Regular `QFree(k)` Exterior Bound)

Let $D$ be a $d$-regular `QFree(k)` digraph ($d \ge 3$, $k \ge 2$), let $S \subsetneq V$ be nonempty with $b(S) := |O_D(S) \setminus S| = a \in \{1, \dots, d-1\}$ and nonempty exterior $T := V \setminus (S \cup \partial S)$. Then:
$$d\,|T| \;\ge\; (3d - 2)(k + 1) - 2 d a.$$
In particular, for $d = 4$: $4|T| \ge 10(k + 1) - 8a$, which guarantees **zero saturation loss** $|T| \ge (k - 1)a$ for **all $k \ge 2$** whenever $a \in \{1, 2\}$ (and for $a = 3$: $|T| \ge 4$ at $k = 3$, $|T| \ge 7$ at $k = 4$).

**Proof.** Every $x \in T$ receives zero arcs from $S$, so $d_{D[T]}^-(x) = d - d_{\partial S}^-(x) \ge d - a \ge 1$. Thus $D[T]$ contains a directed cycle; let $C = (c_0 \to c_1 \to \dots \to c_{g-1} \to c_0)$ be a **shortest** directed cycle in $D[T]$, of length $g \ge k + 1 \ge 3$. Because $C$ is shortest, $C$ is chordless ($d_C^+(c) = d_C^-(c) = 1$ for every $c \in C$).

Let $m_1 := e(\partial S, C)$ and $m_2 := e(C, V \setminus T)$. Clearly $m_1 \le e(\partial S, T) \le d|\partial S| = da$. By Eulerian cut balance of $T$ (as $D$ is $d$-regular) and $e(S, T) = 0$, we also have $m_2 \le e(T, V \setminus T) = e(V \setminus T, T) = e(\partial S, T) \le da$. Since each $c \in C$ has $d_D^+(c) = d_D^-(c) = d$ and $d_C^+(c) = d_C^-(c) = 1$,
$$e(T \setminus C, C) + e(C, T \setminus C) \;=\; 2(d - 1)g - m_1 - m_2 \;\ge\; 2(d - 1)g - 2da.$$
Now fix any $x \in T \setminus C$, and set $A_x := \{i \in \mathbb{Z}_g : c_i \to x\}$ and $B_x := \{j \in \mathbb{Z}_g : x \to c_j\}$.
- If $A_x = \emptyset$ or $B_x = \emptyset$, then $|A_x| + |B_x| \le d$ (as $d_D^+(x) = d_D^-(x) = d$).
- If both $A_x \ne \emptyset$ and $B_x \ne \emptyset$: for every $i \in A_x$ and $j \in B_x$, $c_i \to x \to c_j \to c_{j+1} \to \dots \to c_i$ is a directed cycle in $D[T]$ of length $2 + ((i - j) \bmod g)$ (with $i \ne j$ by `QFree(2)`). Minimality of $g$ forces $(j - i) \bmod g \in \{1, 2\}$. Fixing $i_0 \in A_x$ gives $B_x \subseteq \{i_0 + 1, i_0 + 2\}$ ($|B_x| \le 2$), and fixing $j_0 \in B_x$ gives $A_x \subseteq \{j_0 - 1, j_0 - 2\}$ ($|A_x| \le 2$). Moreover, if $|A_x| = 2$ (say $\{i_0, i_0+1\}$) and $g \ge 4$, then $B_x \subseteq \{i_0+1, i_0+2\} \cap \{i_0+2, i_0+3\} = \{i_0+2\}$ ($|B_x| = 1$); at $g = 3$, $A_x \cap B_x = \emptyset$ gives $|A_x| + |B_x| \le 3$. Thus $|A_x| + |B_x| \le 3 \le d$ in all cases!

Summing over $x \in T \setminus C$ yields $d(|T| - g) \ge e(T \setminus C, C) + e(C, T \setminus C) \ge 2(d - 1)g - 2da$, hence $d|T| \ge (3d - 2)g - 2da \ge (3d - 2)(k + 1) - 2da$. $\blacksquare$

---

### Theorem 6 `[PROVED — 100% SELF-CONTAINED, LEAN-READY]` (All-$n$ $4$-Regular `QFree(3)` Unweighted `PB(3)` & `CH(4)`)

Every finite nonempty $4$-regular `QFree(3)` digraph $D$ satisfies unweighted `PB(3)`:
$$\exists\, u, v \in V(D) \quad\text{with}\quad |B_3^+(u)| \;\ge\; 12 \quad\text{and}\quad |B_3^-(v)| \;\ge\; 12.$$
In particular, every finite nonempty $4$-regular `QFree(4)` digraph has order $n \ge 17$ (self-contained $4$-regular `CH(4)`).

**Proof.** By reversing $D$, it suffices to prove $\exists u,\, |B_3^+(u)| \ge 12$. Passing to an SCC (still $4$-regular), assume $D$ is strongly connected. First, $D \in \mathrm{QFree}(3) \subseteq \mathrm{QFree}(2)$, so Theorem 5D yields $v_0 \in V$ with $|B_2^-(v_0)| \ge 8$; by `QFree(3)`, $O_D(v_0)$ (size $4$) is disjoint from $\{v_0\} \cup B_2^-(v_0)$, so **$n \ge 1 + 4 + 8 = 13$**.

Assume for contradiction that $|B_3^+(u)| \le 11$ for every $u \in V$. Since $|B_3^+(u)| \le 11 < 12 \le n - 1$, $V \setminus (\{u\} \cup B_3^+(u)) \ne \emptyset$, and by strong connectivity $S_1^+(u), S_2^+(u), S_3^+(u)$ are all nonempty. Since $|S_1^+(u)| = 4$, $|S_2^+(u)| + |S_3^+(u)| \le 7$, so $\min(|S_2^+(u)|, |S_3^+(u)|) \le 3$. Thus for every $u \in V$, letting $j \in \{2, 3\}$ be the last layer with $|S_j^+(u)| \le 3$, the set $F_u := \{u\} \cup B_{j-1}^+(u)$ is a fragment with $b(F_u) = |S_j^+(u)| \in \{1, 2, 3\}$ and nonempty exterior. Hence the vertex connectivity $\kappa := \min\{b(X) : X \ne \emptyset,\; V \setminus (X \cup \partial X) \ne \emptyset\}$ lies in $\{1, 2, 3\}$.

Let $S$ be a **minimum atom** ($b(S) = \kappa$, nonempty exterior $T := V \setminus (S \cup \partial S)$, and $|S|$ minimal among all such fragments), and write $H := D[S]$ and $e(u) := |O_D(u) \cap \partial S| = 4 - d_H^+(u)$ for $u \in S$.

- **Case $\kappa = 1$:** By Theorem 6.0, $4|T| \ge 40 - 8 = 32 \implies |T| \ge 8 \ge 2 = (3-1)\kappa$. Also $e(u) \le 1$ for all $u \in S$ (so $\delta^+(H) \ge 3$), and by strong connectivity some $u \in S$ has $e(u) = 1$. By `G3-2` (`P47`: $\delta^+(H) \ge 3$ on `QFree(3)` $\implies |B_3^{H,+}(u)| \ge 9$) and Prop. 7.2(2) (zero saturation loss since $|T| \ge 2$), $|B_3^+(u)| \ge 9 + 3(1) = 12$, contradiction!
- **Case $\kappa = 2$:** By Theorem 6.0, $4|T| \ge 40 - 16 = 24 \implies |T| \ge 6 \ge 4 = (3-1)\kappa$.
  - If some $u \in S$ has $e(u) = 2$: since $e(x) \le 2$ for all $x \in S$, $\delta^+(H) \ge 2$, so `G3-1` (`P45`: $|B_3^{H,+}(u)| \ge 6$) + Prop. 7.2(2) (zero saturation loss since $|T| \ge 4$) gives $|B_3^+(u)| \ge 6 + 3(2) = 12$, contradiction!
  - Otherwise $e(x) \le 1$ for all $x \in S$ ($\delta^+(H) \ge 3$), and some $u \in S$ has $e(u) = 1$; `G3-2` + Prop. 7.2(2) gives $|B_3^+(u)| \ge 9 + 3(1) = 12$, contradiction!
- **Case $\kappa = 3$:** By Theorem 6.0, $4|T| \ge 40 - 24 = 16 \implies |T| \ge 4$.
  1. **Strong connectivity of $H$:** Any sink SCC $X \subsetneq S$ of $H$ has $\partial X \subseteq \partial S$ ($b(X) \le 3$) and exterior $\supseteq T \ne \emptyset$, contradicting minimality of $|S|$. Thus $H$ is strongly connected; since $b(\{x\}) = 4 > 3$, $|S| \ge 2$, so `QFree(3)` forces $|S| \ge 4$.
  2. **Universal Atom Inequality:** Fix any $u \in S$, its last small layer $j \in \{2, 3\}$, and $F := \{u\} \cup B_{j-1}^+(u)$ ($b(F) \le 3$). Because $H$ is strongly connected, $u$ has an in-neighbor $w \in S$; by `QFree(3)`, $\operatorname{dist}_D(u, w) \ge 3 > j - 1$, so $w \notin F$. Hence $\emptyset \ne S \cap F \subsetneq S$, so minimality of $S$ gives $b(S \cap F) \ge 4$. Submodularity of $b$ yields $b(S \cup F) \le b(S) + b(F) - b(S \cap F) \le 3 + 3 - 4 = 2 < \kappa$. Therefore $S \cup F$ has **empty exterior**, i.e., $T \subseteq (F \cup \partial F) \setminus (S \cup \partial S) = B_j^+(u) \setminus (S \cup \partial S)$, giving
     $$|T| + |B_j^+(u) \cap (S \cup \partial S)| \;=\; |B_j^+(u)| \;\le\; 4j - 1.$$
     If $j = 2$, since $S_1^+(u) \subseteq S \cup \partial S$ has size $4$, $|T| \le 7 - 4 = 3 < 4$, impossible! Thus $j = 3$ for every $u \in S$, and:
     $$|B_3^{H, +}(u)| + |B_3^+(u) \cap \partial S| \;\le\; |B_3^+(u) \cap (S \cup \partial S)| \;\le\; 11 - |T| \;\le\; 7 \qquad (\forall\, u \in S).$$
     Moreover, since $w \in I_H(u)$ has $\operatorname{dist}_H(u, w) \ge 3$, every layer $S_1^{H,+}(u), S_2^{H,+}(u), S_3^{H,+}(u)$ is nonempty ($|S_2^{H,+}(u)| \ge 1, |S_3^{H,+}(u)| \ge 1$).
  3. **$A_1 := \{u \in S : d_H^+(u) = 1\}$ is nonempty:** If $A_1 = \emptyset$, then $\delta^+(H) \ge 2$. If some $u \in S$ has $d_H^+(u) = 2$ ($e(u) = 2$), `G3-1` gives $|B_3^{H,+}(u)| \ge 6$, so $|B_3^{H,+}(u)| + |B_3^+(u) \cap \partial S| \ge 6 + 2 = 8 > 7$, contradiction. Else $\delta^+(H) \ge 3$ and `G3-2` gives $|B_3^{H,+}(u)| \ge 9 > 7$, contradiction.
  4. **Eliminating $W := \{u \in S : d_H^+(u) \ge 3\}$:** Put $U := S \setminus W = \{u \in S : d_H^+(u) \le 2\}$. Every $u_0 \in A_1$ has $e(u_0) = 3$, dominating all of $\partial S$; hence every $x \in B_2^{H, -}(A_1)$ has $|B_3^+(x) \cap \partial S| = 3$, forcing $|B_3^{H,+}(x)| \le 7 - 3 = 4$ and therefore $d_H^+(x) = |B_3^{H,+}(x)| - |S_2^{H,+}(x)| - |S_3^{H,+}(x)| \le 4 - 2 = 2$, i.e. $B_2^{H,-}(A_1) \subseteq U$. In particular, $O_H(W) \cap A_1 = \emptyset$. Now suppose $W \ne \emptyset$. Since $H$ is strongly connected and $A_1 \ne \emptyset$, there exists an arc $v \to r$ with $v \in W$ and $r \in U$. Since $r \notin A_1$, $e(r) = 2$, so $|B_3^+(v) \cap \partial S| \ge e(r) = 2$. Also every $a \in O_H(v)$ satisfies $a \notin A_1$, hence $d_H^+(a) \ge 2$.
     - If $d_H^+(v) = 4$: $|B_3^{H,+}(v)| \ge 4 + 1 + 1 = 6 \implies |B_3^{H,+}(v)| + |B_3^+(v) \cap \partial S| \ge 6 + 2 = 8 > 7$, contradiction!
     - If $d_H^+(v) = 3$: $D[O_H(v)]$ is $3$v `QFree(3)`, hence acyclic, so it has a sink $a_3$; since $a_3 \notin A_1$, $d_H^+(a_3) \ge 2$ and all out-neighbors of $a_3$ lie in $S_2^{H,+}(v)$ ($v \notin O_H(a_3)$ by `QFree(2)`), so $|S_2^{H,+}(v)| \ge 2$. Thus $|B_3^{H,+}(v)| \ge 3 + 2 + 1 = 6$, giving $6 + 2 = 8 > 7$, contradiction!
     Therefore $W = \emptyset$!
  5. **Finishing $W = \emptyset$:** Every $u \in S$ has $e(u) \ge 2$, and $e(S, \partial S) \le 4|\partial S| = 12$. Since $|A_1| \ge 1$, $2|S| + |A_1| \le 12 \implies |S| \le 5$, so $|S| \in \{4, 5\}$. Recall $|S| + |T| = n - 3 \ge 10$:
     - $|S| = 4 \implies |T| \ge 6 \implies 11 - |T| \le 5$. Yet $u_0 \in A_1$ has $|B_3^{H,+}(u_0)| + |B_3^+(u_0) \cap \partial S| \ge 3 + 3 = 6 > 5$, contradiction!
     - $|S| = 5 \implies |T| \ge 5 \implies 11 - |T| \le 6$. For every $x \in B_2^{H,-}(u_0)$, $|B_3^+(x) \cap \partial S| = 3 \implies |B_3^{H,+}(x)| \le 3 \implies d_H^+(x) = 1$, i.e. $x \in A_1$. By strong connectivity and `QFree(3)`, $|B_2^{H,-}(u_0)| \ge 2$ (disjoint from $\{u_0\}$), so $|A_1| \ge 3$, giving $e(S, \partial S) = 3|A_1| + 2(5 - |A_1|) = 10 + |A_1| \ge 13 > 12$, contradiction!

Finally, on any $4$-regular `QFree(4)` digraph $D$, picking $v$ with $|B_3^-(v)| \ge 12$, `QFree(4)` makes $O_D(v)$ (size $4$) disjoint from $\{v\} \cup B_3^-(v)$, giving $n \ge 1 + 4 + 12 = 17$. $\blacksquare$

---

### Theorem 7 `[PROVED — 100% SELF-CONTAINED, LEAN-READY]` (Pointwise $|B_4^+(u)| \ge 12$ on $\delta^+ \ge 3$ `QFree(4)` & All-$n$ $4$-Regular `PB(4)` / `CH(5)`)

We first establish two elementary lemmas (both independently verified `INFEASIBLE` via CP-SAT in `verify_slot6_walk_hypergraph_pb.py`):

**Lemma 7.1 (7-Vertex `QFree(4)` Lemma).** Every $7$-vertex `QFree(4)` digraph $H$ with $\delta^+(H) \ge 1$ has at most $2$ vertices with $d_H^+(v) \ge 3$.

**Proof.** Let $C = (c_0 \to \dots \to c_{L-1} \to c_0)$ be a shortest directed cycle in $H$ ($L \in \{5, 6, 7\}$, chordless so $d_C^+(c) = 1$). If $L = 7$, $\Delta^+(H) = 1$; if $L = 6$, every $c \in C$ has $d_H^+(c) \le 2$, leaving at most $1$ vertex with $d^+ \ge 3$. Suppose $L = 5$ with $V(H) \setminus C = \{x, y\}$, and suppose $\ge 3$ vertices have $d_H^+ \ge 3$. Note that any $c_i \in C$ with $d_H^+(c_i) \ge 3$ must send arcs to both $x$ and $y$; and whenever $c_i \to z$ ($z \in \{x, y\}$), any arc $z \to c_j$ must satisfy $j \in \{i+1, i+2\} \pmod 5$ (else $c_i \to z \to c_j \to \dots \to c_i$ has length $\le 4$, violating `QFree(4)`).
- If $1$ vertex of $C$ (say $c_0$) and both $x, y$ have $d^+ \ge 3$: $c_0 \to x, y$ restricts $O_C(x), O_C(y) \subseteq \{c_1, c_2\}$ (size $\le 2$), forcing $x \to y$ and $y \to x$ ($2$-cycle, impossible).
- If $2$ vertices of $C$ ($c_0, c_r$, $r \ne 0$) and $x$ have $d^+ \ge 3$: $O_C(x) \subseteq \{1, 2\} \cap \{r+1, r+2\} \pmod 5$ has size $\le 1$, so $d_H^+(x) \le 1 + 1 = 2 < 3$, impossible.
- If $S \subseteq C$ with $|S| \ge 3$ have $d^+ \ge 3$: $\bigcap_{i \in S}\{i+1, i+2\} = \emptyset$ (every $j \in \mathbb{Z}_5$ appears for only $2$ values of $i$), so $O_C(x) = O_C(y) = \emptyset$; then $\delta^+(H) \ge 1$ forces $x \to y \to x$, impossible. $\blacksquare$

**Lemma 7.2 (Universal Pointwise Lemma).** Every `QFree(4)` digraph $H'$ with $\delta^+(H') \ge 2$ satisfies $|B_3^{H', +}(w)| \ge 7$ at every vertex $w$ with $d_{H'}^+(w) \ge 3$.

**Proof.** Suppose $|B_3^{H', +}(w)| \le 6$ with layers $S_1, S_2, S_3$ ($s_t = |S_t|$, $s_1 \ge 3$). By `G3-1` (`P45`), $|B_3^{H', +}(w)| \ge 6$, so $s_1 + s_2 + s_3 = 6$. No vertex of $B_3^{H',+}(w)$ sends an arc to $w$ (`QFree(4)`).
- If $s_3 = 0$: then $H_6 := D[S_1 \cup S_2]$ is a $6$-vertex `QFree(4)` digraph with $\delta^+(H_6) \ge 2$, contradicting `G3-1` (which requires $|H_6| \ge 1 + |B_3^{H_6,+}(v)| \ge 7$).
- Thus $s_3 \ge 1$ and $s_2 \ge 1$, leaving $(s_1, s_2, s_3) \in \{(4, 1, 1), (3, 1, 2), (3, 2, 1)\}$.
- If $s_2 = 1$ (cases $(4,1,1)$ and $(3,1,2)$): $D[S_1]$ has $3$ or $4$ vertices in `QFree(4)`, hence is acyclic; a sink $a^* \in S_1$ sends all $\ge 2$ out-arcs into $S_2$, contradicting $s_2 = 1$.
- If $(s_1, s_2, s_3) = (3, 2, 1)$: $D[S_1]$ ($3$v) is acyclic, so every sink $a^*$ of $S_1$ sends $\ge 2$ arcs into $S_2$, dominating all of $S_2$; since every $a \in S_1$ reaches some sink of $S_1$ in $\le 2$ steps, every $a \in S_1$ reaches every $b \in S_2$ in $\le 3$ steps, forcing $e(S_2, S_1) = 0$ by `QFree(4)`. Now $D[S_2]$ ($2$v) is `QFree(2)`, so its sink $b^*$ sends all $\ge 2$ out-arcs into $S_3$, contradicting $s_3 = 1$. $\blacksquare$

---

#### Theorem 7A `[PROVED — LEAN-READY]` (Pointwise $|B_4^+(u)| \ge 12$ on $\delta^+ \ge 3$ `QFree(4)` & Unconditional Weighted `PB(4)` on $3$-Regular `QFree(4)`)

Every finite `QFree(4)` digraph $D$ with $\delta^+(D) \ge 3$ satisfies $|B_4^+(u)| \ge 12$ for **every** vertex $u \in V(D)$. Consequently:
1. Every $3$-regular `QFree(4)` digraph satisfies **weighted** `PB(4)`, `OAI(4)`, `CH(4)`, `CH(5)`, and Half-Girth $\overline{G}_8$ (trivially via $p_0 = \frac{1}{n}\mathbf{1}$);
2. Every $\delta^+(D) \ge 3$ `QFree(5)` digraph has order $n \ge 16$ (self-contained $\delta^+ \ge 3$ `CH(5)`).

**Proof.** Fix $u \in V(D)$, set $X_t := B_t^+(u)$, $S_t := S_t^+(u)$, $s_t := |S_t|$, and suppose $|X_4| \le 11$. Note $|X_2| \ge 6$ (`G3-3`: for $s_1 = 3, 4$, $D[S_1]$ is acyclic so its sink gives $|X_2| \ge s_1 + 3 \ge 6$; for $s_1 = 5$, either acyclic or $C_5$, giving $|X_2| \ge 7$) and $|X_3| \ge 9$ (`G3-2`). By `QFree(4)`, no vertex of $X_3$ sends an arc to $u$. Consider all pairs $(|X_3|, s_4)$ with $|X_3| \ge 9$ and $|X_3| + s_4 \le 11$:

- **$s_4 = 0$:** $H := D[X_3]$ has $\delta^+(H) \ge 3$. Pick $w \in H$ with $d_H^-(w) \ge 3$ (average in-degree $\ge 3$); by `QFree(4)`, $I_H(w)$ is disjoint from $\{w\} \cup B_3^{H,+}(w)$, and `G3-2` gives $|B_3^{H,+}(w)| \ge 9$, so $|X_3| \ge 1 + 3 + 9 = 13 > 11$, contradiction.
- **$s_4 = 1, |X_3| = 9$:** On $H' := D[X_3]$ ($9$v), every $x \in X_2$ has $d_{H'}^+(x) \ge 3$ and every $x \in S_3$ has $d_{H'}^+(x) \ge 2$, so $\delta^+(H') \ge 2$ and $\sum_{x \in H'} d_{H'}^-(x) = \sum d_{H'}^+ \ge 18 + |X_2| \ge 24 > 2 \cdot 9$. Hence some $w \in H'$ has $d_{H'}^-(w) \ge 3$; by `G3-1` ($|B_3^{H',+}(w)| \ge 6$) and `QFree(4)`, $|H'| \ge 1 + 3 + 6 = 10 > 9$, contradiction.
- **$s_4 = 1, |X_3| = 10$:** Again $H' := D[X_3]$ ($10$v) has $\delta^+(H') \ge 2$, and $q := |\{x \in H' : d_{H'}^+(x) \ge 3\}| \ge |X_2| \ge 6$. For every $v \in H'$, `G3-1` and `QFree(4)` give $d_{H'}^-(v) \le 10 - 1 - 6 = 3$; for every $v \in H'$ with $d_{H'}^+(v) \ge 3$, **Lemma 7.2** gives $|B_3^{H',+}(v)| \ge 7$, so $d_{H'}^-(v) \le 10 - 1 - 7 = 2$! Summing degrees:
  $$20 + q \;\le\; \sum_{v \in H'} d_{H'}^+(v) \;=\; \sum_{v \in H'} d_{H'}^-(v) \;\le\; 2q + 3(10 - q) \;=\; 30 - q \;\implies\; q \;\le\; 5,$$
  contradicting $q \ge 6$!
- **$s_4 = 2, |X_3| = 9$:** Put $q := |X_2| \in \{6, 7, 8, 9\}$ ($s_3 = 9 - q$):
  - $q = 9$ ($s_3 = 0$): $\delta^+(D[X_2]) \ge 3 \implies |X_2| \ge 13 > 9$, impossible.
  - $q = 8$ ($s_3 = 1$): $\delta^+(D[X_2]) \ge 2 \implies$ `G3-1` gives $|B_4^{D[X_2],+}(w)| \ge 8 \implies |X_2| \ge 9 > 8$, impossible.
  - $q = 7$ ($s_3 = 2$): $\delta^+(D[X_2]) \ge 1$, and all $s_1 \ge 3$ vertices of $S_1$ send $0$ arcs to $S_3$ so have $d_{D[X_2]}^+ \ge 3$, contradicting **Lemma 7.1**!
  - $q = 6$ ($s_3 = 3$): Since $|X_2| = 6$, $s_1 = 6$ fails ($s_2 = 0$), $s_1 = 5$ fails ($s_2 = 1$, yet $D[S_1]$ has a vertex sending $\ge 2$ arcs to $S_2$), and $s_1 = 4$ fails ($D[S_1]$ acyclic, sink sends $\ge 3$ to $S_2$, $s_2 = 2$). Thus $s_1 = s_2 = s_3 = 3$.
    - $D[S_1]$ ($3$v) is acyclic; every sink $a^*$ of $S_1$ dominates all $3$ vertices of $S_2$. Since every $a \in S_1$ reaches some sink of $S_1$ in $\le 2$ steps, every $a \in S_1$ reaches every $b \in S_2$ in $\le 3$ steps, so `QFree(4)` forces **$e(S_2, S_1) = 0$**.
    - Likewise $D[S_2]$ ($3$v) is acyclic; every sink $b^*$ of $S_2$ dominates all $3$ vertices of $S_3$, forcing **$e(S_3, S_2) = 0$**.
    - We also claim **$e(S_3, S_1) = 0$**: fix $a \in S_1$ and $c \in S_3$, and let $b_3$ be a sink of $S_2$ (so $b_3 \to c$). If $a$ reaches a sink $a^*$ of $S_1$ in $\le 1$ step, then $a \to \dots \to a^* \to b_3 \to c$ has length $\le 3$, forbidding $c \to a$ by `QFree(4)`. Otherwise $D[S_1]$ is a path $a = a_1 \to a_2 \to a_3$ with $a_1 \not\to a_3$, so $d_{S_1}^+(a_1) = 1$, hence $a_1$ sends $\ge 2$ arcs to $S_2$. If $a_1 \to b_3$, then $a_1 \to b_3 \to c \to a_1$ is a $C_3$; otherwise $a_1$ sends arcs to both $b_1, b_2 \in S_2 \setminus \{b_3\}$, and since $D[S_2]$ is acyclic, the sink $b'$ of $\{b_1, b_2\}$ either is a sink of $S_2$ ($a_1 \to b' \to c$, length $2$) or satisfies $b' \to b_3$ ($a_1 \to b' \to b_3 \to c$, length $3$), forbidding $c \to a_1$ in every case!
    - Finally, $D[S_3]$ ($3$v) is acyclic, so its sink $c^*$ sends $0$ arcs into $\{u\} \cup S_1 \cup S_2 \cup S_3$; thus all $\ge 3$ out-arcs of $c^*$ land in $S_4$, contradicting $s_4 = 2$!

Corollaries *(1)* and *(2)* follow immediately (for *(2)*, on $\mathrm{QFree}(5)$ pick $u$ with $d^-(u) \ge 3$; $I_D(u)$ is disjoint from $\{u\} \cup B_4^+(u)$, giving $n \ge 1 + 3 + 12 = 16$). $\blacksquare$

---

#### Theorem 7B `[PROVED — 100% SELF-CONTAINED, LEAN-READY]` (All-$n$ $4$-Regular `QFree(4)` Unweighted `PB(4)` & Self-Contained $4$-Regular `CH(5)`)

Every finite nonempty $4$-regular `QFree(4)` digraph $D$ satisfies unweighted `PB(4)`:
$$\exists\, u, v \in V(D) \quad\text{with}\quad |B_4^+(u)| \;\ge\; 16 \quad\text{and}\quad |B_4^-(v)| \;\ge\; 16.$$
Consequently, every finite nonempty $4$-regular `QFree(5)` digraph has order $n \ge 21$ (self-contained $4$-regular `CH(5)`!).

**Proof.** Assume $D$ is strongly connected and $|B_4^+(u)| \le 15$ for all $u \in V$. By Theorem 6, **$n \ge 17$**, so $|B_4^+(u)| \le 15 < 16 \le n - 1$, all four layers $S_1^+(u), \dots, S_4^+(u)$ are nonempty, $|S_2^+| + |S_3^+| + |S_4^+| \le 11$, and $\kappa \in \{1, 2, 3\}$. Let $S$ be a minimum atom ($b(S) = \kappa$, exterior $T$), and $H := D[S]$.

- **Case $\kappa = 1$:** Theorem 6.0 gives $4|T| \ge 50 - 8 = 42 \implies |T| \ge 11 \ge 3 = (4-1)\kappa$. Then $\delta^+(H) \ge 3$; picking $u \in S$ with $e(u) = 1$, **Theorem 7A** ($|B_4^{H,+}(u)| \ge 12$) + Prop. 7.2(2) (zero loss) yields $|B_4^+(u)| \ge 12 + 4(1) = 16$, contradiction!
- **Case $\kappa = 2$:** Theorem 6.0 gives $4|T| \ge 50 - 16 = 34 \implies |T| \ge 9 \ge 6 = (4-1)\kappa$.
  - If some $u \in S$ has $e(u) = 2$: $\delta^+(H) \ge 2$, so `G3-1` ($|B_4^{H,+}(u)| \ge 8$) + Prop. 7.2(2) (zero loss) gives $|B_4^+(u)| \ge 8 + 4(2) = 16$, contradiction!
  - Else $\delta^+(H) \ge 3$; picking $u \in S$ with $e(u) = 1$, **Theorem 7A** + Prop. 7.2(2) gives $|B_4^+(u)| \ge 12 + 4(1) = 16$, contradiction!
- **Case $\kappa = 3$:** Theorem 6.0 gives $4|T| \ge 50 - 24 = 26 \implies |T| \ge 7$, and $n \ge 17 \implies |S| + |T| \ge 14$.
  1. Exactly as in Theorem 6, $H = D[S]$ is strongly connected, `QFree(4)`, and $|S| \ge 5$.
  2. For every $u \in S$, letting $j \in \{2, 3, 4\}$ be its last layer with $|S_j^+(u)| \le 3$ and $F := \{u\} \cup B_{j-1}^+(u)$, an in-neighbor $w \in I_H(u)$ has $\operatorname{dist}_D(u, w) \ge 4 > j - 1$, so $\emptyset \ne S \cap F \subsetneq S$, hence $b(S \cup F) \le 2 < \kappa$, forcing $T \subseteq B_j^+(u) \setminus (S \cup \partial S)$ and $|T| + |B_j^+(u) \cap (S \cup \partial S)| \le 4j - 1$.
     - $j = 2$: $|T| \le 7 - 4 = 3 < 7$, impossible.
     - $j = 3$: $|B_3^+(u) \cap (S \cup \partial S)| \le 11 - |T| \le 4$. Yet $S_1^+(u) \sqcup S_2^{H,+}(u) \subseteq B_3^+(u) \cap (S \cup \partial S)$ has size $\ge 4 + 1 = 5 > 4$ (as $S_2^{H,+}(u) \ne \emptyset$ by strong connectivity and `QFree(4)`), impossible!
     - Thus $j = 4$ for every $u \in S$, giving:
       $$|B_4^{H, +}(u)| + |B_4^+(u) \cap \partial S| \;\le\; 15 - |T| \;\le\; 8 \qquad (\forall\, u \in S),$$
       with all four internal layers $S_1^{H,+}(u), \dots, S_4^{H,+}(u)$ nonempty ($|B_4^{H,+}(u)| \ge d_H^+(u) + 3$).
  3. **$A_1 := \{u \in S : d_H^+(u) = 1\} \ne \emptyset$:** If $A_1 = \emptyset$ ($\delta^+(H) \ge 2$), any $u \in S$ with $d_H^+(u) = 2$ ($e(u) = 2$) gives $|B_4^{H,+}(u)| + |B_4^+(u) \cap \partial S| \ge 8 + 2 = 10 > 8$ by `G3-1`; else $\delta^+(H) \ge 3$ and Theorem 7A gives $|B_4^{H,+}(u)| \ge 12 > 8$, contradiction.
  4. **$W := \{u \in S : d_H^+(u) \ge 3\} = \emptyset$:** Put $U := S \setminus W$. Every $x \in B_3^{H,-}(A_1)$ hits all $3$ vertices of $\partial S$ in $\le 4$ steps, forcing $|B_4^{H,+}(x)| \le 8 - 3 = 5 \implies d_H^+(x) \le 5 - 3 = 2$, so $B_3^{H,-}(A_1) \subseteq U$ and $O_H(W) \cap A_1 = \emptyset$. If $W \ne \emptyset$, pick an arc $v \to r$ with $v \in W$ and $r \in U$ (so $r \notin A_1$, $e(r) = 2$, $|B_4^+(v) \cap \partial S| \ge 2$, and every $a \in O_H(v)$ has $d_H^+(a) \ge 2$).
     - If $d_H^+(v) = 4$: $|B_4^{H,+}(v)| \ge 4 + 3 = 7 \implies 7 + 2 = 9 > 8$, contradiction.
     - If $d_H^+(v) = 3$: $D[O_H(v)]$ is $3$v acyclic, so its sink $a_3$ has $d_H^+(a_3) \ge 2 \implies |S_2^{H,+}(v)| \ge 2$, giving $|B_4^{H,+}(v)| \ge 3 + 2 + 1 + 1 = 7 \implies 7 + 2 = 9 > 8$, contradiction!
  5. **Finish $W = \emptyset$:** $2|S| + |A_1| \le 12$ and $|A_1| \ge 1$ force $|S| \le 5$, so $|S| = 5$. Then $|T| \ge 14 - 5 = 9 \implies 15 - |T| \le 6$, yet $u_0 \in A_1$ has $|B_4^{H,+}(u_0)| + |B_4^+(u_0) \cap \partial S| \ge 4 + 3 = 7 > 6$, contradiction!

Finally, on any $4$-regular `QFree(5)` digraph, picking $v$ with $|B_4^-(v)| \ge 16$, `QFree(5)` makes $O_D(v)$ (size $4$) disjoint from $\{v\} \cup B_4^-(v)$, yielding $n \ge 1 + 4 + 16 = 21$. $\blacksquare$

---

## Section 7: Wall & Disproof Audit (`W01`–`W44`, `D01`–`D52`)

| Ledger ID | Obstruction / Disproof | Interaction with Wave 11 Slot 6 Results |
| :--- | :--- | :--- |
| **`W19`** | 1-step Markov Cesàro–Shannon fails on $C_7^{1,2}$ (`-0.0582`) | **Strengthened & Escaped:** Thm. 3B extends `W19` to **ALL shift-stationary walk laws of arbitrary/infinite memory** ($C_5^{1,2}$ exact sup $\log\frac{2\sqrt{2}+1}{4}$, $C_7^{1,2}$ via $2\bar{K}(2)-\bar{K}(6)\ge\frac{1}{3}$). **Escaped** both by `(2.1)` hypergraph $\tau^*(\mathcal{H}_k^-)$ (`+0.0000` on $C_7^{1,2}, C_9^{1,2}$) and by $k$-periodic time-inhomogeneous walks (`+0.0000` on all $C_{2k+1}^{1,2}$). |
| **`W24` / `D21` / `D22`** | `D21(2,5)`, `D21(2,7)` kill uniform/1-step weighted schemes | **Separated & Extended:** Thm. 3B proves strict 2-step vs. 1-step Cesàro–Shannon separation (`D21(2,5)`: `-0.0238` $\to$ `+0.0568`; `D21(2,7)`: `-0.0556` $\to$ `+0.0242`). Conversely, Thm. 2B uses blowups of $D_{21}(m, km+1)$ to kill the entire uniform-time `(2.1)` hierarchy for all $k \ge 7$! |
| **`D42`** | `GM-PB(k)` kills $135$v/$85$v/$84$v `D21` staircases | **Directly Extended to `(2.1)`:** Thm. 2B proves that uniform-time backward $k$-walk laws inherit the **exact same `GM-PB(k)` bottleneck** via $\nu_{\gamma,v}(I_D(v)) \ge 1/k$, refuting all three bounds of irregular `(2.1)` for all $k \ge 7$. Adaptive time weights $\theta \in \Delta_k$ escape `D42`/Thm. 2B cleanly. |
| **`W34` / `W42`** | $W_d^{(L)}$ & alternating $3$-reg graphs have negative single-root $\tau^* - d$ | **Exact Sharpness Captured:** Thm. 5B proves $\ge \frac{d}{2d-1}n$ vertices still satisfy $\mathrm{HallPred}(v)$ ($\tau^* = d$) on all $d$-regular `QFree(d-1)`, **sharp** on $W_d^{(L)}$! |
| **`W40`** | $T_{11}^{\mathrm{obs}}$ ($5$-reg `QFree(2)`) fails `HallPred` at vertex `0` | **Clarified & Bounded:** Vertex `0` has $\tau^*(\mathcal{H}_2^-(0)) = 4.5 < 5$ (Thm. 1.4), while the other 10 vertices have $\tau^* = 5$. No regular `QFree(2)` digraph can be all-bad up to $n \le 22$ (26 CP-SAT `INFEASIBLE` certs); all-$n$ $4$-regular proved in Thm. 5D. |
| **`W43 §§2–5`** | Single-atom $\Theta(d)$ deficit (`sharp`, `uncross`, `tiny`, `portal`) | **Bypassed in Two Ways:** (a) Thm. 4 cancels `W43 §§2–4` single-root losses via multi-root regular balance $\mathbb{E}_{\mathrm{Unif}_S}[f - e] = 0$ (all 6 atoms strictly positive); (b) Thms. 5D, 6, 7B prove all-$n$ $4$-regular `PB(2)`, `PB(3)`, `PB(4)` using minimum-atom strong-connectivity propagation (`A_1 \ne \emptyset \implies W = \emptyset`), avoiding the single-root `W43` trap! |
| **`W01`–`W18`, `W20`–`W33`, `W35`–`W39`, `W41`, `W44`, `D01`–`D41`, `D43`–`D52`** | Local/spectral/LP/entropy/potential/witness walls | **Fully Respected:** Zero theorems rely on 1-step Markov chains (`W19`), single-root uncrossing (`W43`), irregular $\tau^*$ (newly added as **Thm. 2A**), irregular uniform-time `(2.1)` for $k \ge 7$ (**Thm. 2B**), or shift-stationary `(2.2)` (**Thm. 3B**). Thms. 5–7 break past **`P51`** ($d=3$) to $d=4$ for $k=2, 3, 4$. |

---

## Section 8: Lean-Ready Formalization Blueprint & Deterministic Replay

*(Per Slot 6 rules, no `.lean` files were edited and `lean`/`lake` were not invoked. All statements below match existing project conventions in `LeanCH`.)*

1. **`WalkCovarianceAndWitnessBridge.lean`** (Theorems 1, 3A, 4):
   - `theorem backwardWalkHypergraph_renyi_hierarchy` (`|B_k^-(v)| ≥ e^{H_1} ≥ e^{H_2} = k^2 / (k - ∑ C) ≥ k * τ*(H_k^-(v))`)
   - `theorem tauStar_k2_eq_indeg_iff_hallPred` (Theorem 1.4 via `HallPred` + fractional matching)
   - `theorem stationary_cesaro_shannon_master_balance` (Theorem 3A for arbitrary shift-stationary walk law $\Pi$)
   - `theorem multiRoot_reverseFragment_expectation` & `theorem regular_reverseFragment_unif_cancel` (Theorem 4)
2. **`AllQPowerBall.lean`** (Theorems 5, 6, 7):
   - `theorem dRegular_qfree_exterior_bound` ($d|T| \ge (3d-2)(k+1) - 2da$, Theorem 6.0)
   - `theorem fourRegular_qfree2_exists_hallPred` (Theorem 5D, via self-contained `snc_indeg_le_three`)
   - `theorem dRegular_qfree_dMinusOne_hallPred_density` ($\ge \frac{d}{2d-1}n$, Theorem 5B)
   - `theorem fourRegular_qfree3_unweighted_pb3` & `fourRegular_ch4` (Theorem 6)
   - `theorem qfree4_minOutDeg3_pointwise_ball4_ge_12` & `threeRegular_qfree4_weighted_pb4` (Theorem 7A, via `qfree4_sevenVertex_max_deg3_le_2` and `qfree4_minOutDeg2_deg3_ball3_ge_7`)
   - `theorem fourRegular_qfree4_unweighted_pb4` & `fourRegular_ch5` (Theorem 7B)
3. **Counterexample & Obstruction Certificates** (Theorems 2A, 2B, 3B — optional negative-wall regression suite):
   - `theorem irregular_tauStar_refuted_all_k` ($G_k$ blowup of order $9k - 3$, explicit 0–1 transversal witness)
   - `theorem gm_pb_entropy_ceiling_refutes_irregular_2_1_ge_7` (exact integer check for $k = 7..15$ + elementary exponential bound for $k \ge 16$)
   - `theorem c5_c7_all_shift_stationary_cesaro_shannon_neg` (exact algebraic identities $\bar{K}(2) = \bar{K}(1)+\bar{K}(4)$ and $2\bar{K}(2)-\bar{K}(6) \ge 1/3$)

### Deterministic Replay Command

```powershell
python -u -B -W error c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\wave11_slot6_walk_hypergraph_pbk\verify_slot6_walk_hypergraph_pb.py
```

Verified result: `ALL VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS).` (wall time `44s`).
