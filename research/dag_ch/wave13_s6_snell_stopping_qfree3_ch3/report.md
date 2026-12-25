# Wave 13 Slot 6 — Frontier II (`LiteralCH3` Beyond `TT-Free`) & Irregular `PB(k)`: `QFree(3)`-Scoped `(SNELL-2)`, Depth-$k$ Snell DP (`SNELL-k`), Wald–Shannon Entropy, & Beyond-`TT-Free` Closures

> **Slot:** Wave 13 Slot 6 (`Gemini Neon (XHigh)`)  
> **Grounding:** [`cycle1_carbon_extremal_entropic/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_carbon_extremal_entropic/report.md) (Section 2 Blueprint 2 & Blueprint 3 Stage 3.2), [`wave12_t2a_irregular_renyi2_k2_ch3/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t2a_irregular_renyi2_k2_ch3/report.md) (`V60`, `D59`, `W53`, `W40`, `D54`, `D42`)  
> **Standalone Verifier:** [`verify_s6_snell_qfree3.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s6_snell_stopping_qfree3_ch3/verify_s6_snell_qfree3.py) — verified under `python -u -B -W error` (**`EXIT=0`, `0` warnings, `45.85s`**).

---

## Executive Summary & Headline Verdict Table

Wave 13 Slot 6 executed the four mandatory Day-1 falsifiable kill-tests (**Tests 6A–6D**) on Carbon B's causal backward stopping program (`(SNELL-2)`, pure-$P^*$ stopping, depth-$k$ `(SNELL-k)`, and global tilted kernels $Q$), established all three required generic Lean-ready DATG theorems (**Theorems 1–3**), proved a complete exact no-go trichotomy for fixed/equivariant global kernels (**Theorem 4**), and crossed the **`TT-Free` $\to$ Transitive-Triangle `QFree(3)`** barrier with **four unconditional all-$n$, all-$d$ closure theorems** (**Theorems 5A–5D**).

### Headline Verdict Table

| Claim / Route | Status | Exact Witness / Proof Summary | Strategic Impact on `LiteralCH3` & `PB(k)` |
| :--- | :---: | :--- | :--- |
| **Test 6A — Fixed-$P^*$ `(SNELL-2)` on General `QFree(3)`** | **`[DISPROVED]`** *(cyclic $I_D$)* / **`[OPEN]`** *(acyclic $I_D$ & `TT-free`)* | Beats `D59` $G_2[3,10,5,2,7]$ (`24 > 20`), `W19` $C_7^{1,2}$ (exact `4 = 2d^+`), `W53` $10^4:1$ pinch (`19001 > 18000`), and passes all `14` extreme-pinch ($10^6:1$) acyclic-$I_D$ `QFree(3)` templates + `456` random sat `QFree(3)` (`n=8..40`). **REFUTED** on **16-vertex 5-regular VT Cayley `QFree(3)` $C_4[C_4]$** via zero-float rational dual $\lambda = (\frac{65}{81}, 1, \frac{85}{81}, \frac{80}{81})$: **$\mathcal{E}_2^{\mathrm{Snell}}(v; P^*) = \frac{806}{81} < 10$ (ratio $\frac{403}{405} \approx 0.995062$)** and Shannon **`0.997403 < 1`** at every vertex! Also refuted on `9v` `QFree(2)` $C_3[C_3]$ (**$\frac{293}{296} = 0.989865$**, Shannon `0.994652`) and `28v` `QFree(3)` $C_4[C_7^{1,2}]$ (`0.993071`). | **Kills** fixed-$P^*$ `(SNELL-2)` (both Rényi-2 and Shannon!) on general multiscale `QFree(3)` digraphs with cyclic $D[I_D(v)]$. Survives with `0` violations on `TT-free` & acyclic-$I_D$ `QFree(3)`! |
| **Test 6B — Pure-$P^*$ Stopping (`q_1 = P^*`) vs. `(2.1-θ)` vs. Shannon `(2.1)`** | **Pure-$P^*$: `[DISPROVED]`** / **`(2.1-θ)` & Shannon `(2.1)`: `[SURVIVES 100%]`** | **Pure-$P^*$ stopping REFUTED ALREADY on 7v 2-regular `QFree(3)` $C_7^{1,2}$**: exact rational $\sigma^* = (\frac{9}{35}, \frac{19}{35})$ gives $e^{H_2} = \frac{35}{9} < 4$ (**ratio $\frac{35}{36} = 0.972222$**) and Shannon **`0.985409 < 1`** at every vertex! Meanwhile, **BOTH Adaptive-$\theta$ `(2.1-θ)` AND Uniform-Time Shannon `(2.1)`** pass 100% of extreme-pinch `QFree(3)` tests AND hit exact `1.000000` on $C_4[C_4]$, $C_4[C_7^{1,2}]$, $C_7^{1,2}[C_4]$. | Proves step-1 freedom is mandatory; confirms **Uniform-Time Shannon `(2.1)`** and **Adaptive-$\theta$ `(2.1-θ)`** as the two unrefuted $k=2$ engines for Unrestricted `LiteralCH3`. |
| **Test 6C — All-$k$ Fixed-$P^*$ Depth-$k$ Snell DP `(SNELL-k)` ($k \ge 3$)** | **`[DISPROVED — ALL k ≥ 3, ALL d ≥ 2]`** | **6-line closed-form zero-float proof** on pure unweighted vertex-transitive $d$-regular circulants $C_{kd+1}^{1..d}$: $\mathcal{E}_2^{\mathrm{Snell},(k)}(v; P^*) \le kd - \frac{d^2}{5d^2+6d+4} < kd$ (**exact `53/54 = 0.981481`** on 7v $C_7^{1,2}$ at $k=3$!). Also certified-dual refuted on `D59` $k=6$ Shannon killer `stair(7;3,4;3,19)` (`dual_ub = 0.957147 < 1`) and `D54` $k=7$ `D21(5,36)` (`dual_ub = 0.884120 < 1`). | **Completely eliminates** fixed-$P^*$ `(SNELL-k)` for all $k \ge 3$ due to multi-step binomial CLT diffusion. |
| **Test 6D — Tilted / Equivariant / Unconstrained Global Kernel $Q$ Trichotomy** | **`[PROVED]`** *(Exact 3-Way Trichotomy)* | **(i) Canonical diffusive $Q$** ($P^*, Q_{\mathrm{unif}}, Q_{\mathrm{Parry}}, Q_{w/d^+}$): all fail `k=6, 7` and $C_{kd+1}^{1..d}$. **(ii) $\mathrm{Aut}$-invariant global $Q$:** cures $C_{kd+1}^{1..d}$ (`1.000000`, $Q_{\mathrm{maxjump}}$), $C_4[C_4]$ (`1.000000`, $Q_{1/3}$), `k=6 stair` (`1.0108`, $Q_{\mathrm{hybrid}}$), `k=7 D21` (`1.0088`, $Q_{\mathrm{hybrid}}$) — **YET REFUTED** on **28v 9-regular `QFree(3)` $C_4[C_7^{1,2}]$** (and ALL $C_4[C_{3d_1+1}^{1..d_1}], d_1 \ge 2$) for **EVERY $\alpha \in (0, \infty]$** (4-line negative discriminant $\Delta = (3d_1+1)(1-d_1) < 0$; best invariant `H2 = 0.999194`, `H1 = 0.999595`). **(iii) Unconstrained $v$-independent global $Q$:** 5-line **Subtree-Proportional BFS Tree Theorem** proves $\max_Q \mathcal{E}_\alpha^{\mathrm{Snell},(k)}(v; Q) = |B_k^-(v)|_w$ for all $k, \alpha, v$! | Completely resolves the global-$Q$ design space: equivariant $Q$ is strictly blocked on multiscale `QFree(3)`, while unconstrained $Q$ is identically equivalent to `PB(k)`. |
| **Thms 1–3 — Lean-Ready Generic DATG Foundations** | **`[PROVED — LEAN-READY]`** | **(Thm 1)** 4-line `qfree3_pb2_implies_literalCH3`; **(Thm 2)** All-$k$ exact zero-gap Snell-envelope Rényi-$\alpha$ stopping duality ($\forall k \ge 1, \alpha \in [0, \infty]$) + history-to-Markov flow identity + BFS equivalence; **(Thm 3)** Exact 6-term Wald–Shannon stopped Markov balance identity (verified to `2.22e-16`) + exact TT-confusion annihilation ($\sigma|_{M(v)} \equiv 0 \implies H(\tau \mid X_0, X_{-\tau}) \equiv 0$) + 2-step expansion vs. TT-confusion criterion. | Permanent reusable DATG infrastructure directly extending `AllQPowerBall.lean` and `MengerCycleFlowerAndRegularPB.lean`. |
| **Thms 5A–5D — Crossing `TT-Free` $\to$ Transitive-Triangle `QFree(3)`** | **`[PROVED — ALL n, ALL d]`** | **(5A)** 4-line **Weighted-Eulerian & Weighted-In-Regular Source-in-$I_D(v^*)$** full-hierarchy closure ($\mathcal{E}_\infty^{\mathrm{Snell}} \ge 2 d_w^+$, allowing full $TT_d$ in $I_D(v^*)$!); **(5B)** 4-line **Weighted-Out-Regular `TT-Free` `(SNELL-2)`** ($\frac{d}{M} + dM \ge 2d$) + **$\phi_{\max}$ Source-Maximizer Closure** (closing $C_7^{1,2}$, ALL $L_{3,k}$, ALL `Greedy-Cap-TT` at $q=3$!); **(5C)** 6-line **Zero-Calculus $(1 + \log 2)$ Acyclic-$I_D$ Theorem** on arbitrarily irregular weighted `QFree(3)` digraphs with full $TT_r$ ($|V|_w \ge w_{v^*} + (2 + \log 2)\delta_w^+(D) > w_{v^*} + 2.693147\,\delta_w^+(D)$!); **(5D)** 5-line **Exact Substitution Additivity** for Uniform-Time Shannon `(2.1)` & `PB(k)` closing ALL weighted `TT-free`-outer DAG-substitutions $H[D_0,\dots,D_{m-1}]$ ($\Theta(n^3)$ TTs) AND ALL multiscale `QFree(3)` towers (including every `(SNELL-2)` killer $C_4[C_4], C_4[C_7^{1,2}], C_7^{1,2}[C_7^{1,2}]$!). | Four genuinely new, elementary, all-$n$, all-$d$ theorems crossing far beyond `TT-free` into dense transitive-triangle `QFree(3)` digraphs! |

---

## Section 1: Day-1 Falsifiable Kill-Test Census (Tests 6A–6D)

Before attempting any proof, we ran the four mandatory ruthless kill-tests using certified primal–dual convex solvers (exact SLSQP + Pairwise Frank–Wolfe for $k = 2$, unpruned Fully-Corrective Frank–Wolfe with exact Snell-DP oracle for $k \ge 3$, Grassmann–Taksar–Heyman subtraction-free stationary solver for $10^6:1$ weights, and zero-float `fractions.Fraction` Snell-DP dual verifiers).

### 1.1 Sanity Checks & Test 6A / 6B Comparison (`k = 2`, `QFree(3)` & Extreme $10^6:1$ Pinches)

| Benchmark / Family | Class | Fixed-$P^*$ `(SNELL-2)` $H_2$ | Fixed-$P^*$ `(SNELL-2)` $H_1$ | Pure-$P^*$ Stopping ($H_2$ / $H_1$) | Adaptive-$\theta$ `(2.1-θ)` | Uniform Shannon `(2.1)` | Verdict |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `D59` $G_2[3,10,5,2,7]$ (`27v`) | `TT-free`, `QFree(2)` | **`1.354217`** (`v=0: 24>20`) | $\ge 1.354$ | `1.354` / `1.421` | `1.500000` | `1.200000` | All beat `D59` |
| `W19` $C_7^{1,2}$ (`7v`, 2-reg) | `QFree(3)` (TT) | **`1.000000`** (`4 = 2d^+`) | `1.000000` | **`35/36 = 0.972222`** / **`0.985409`** | `1.000000` | `1.000000` | **KILLS Pure-$P^*$!** |
| `W53` 4v $10^4:1$ pinch | `QFree(2)` tourn. | **`10000.5`** (`v=0: 19001>18000`) | $\ge 10000.5$ | `7832.1` / `8645.1` | `10000.5` (`v=0: 10001<18000`) | `10000.5` | `(SNELL-2)` immune to `W53` pinch |
| **`C_3[C_3]` (`9v`, 4-reg VT)** | **`QFree(2)` (cyclic $I_D$)** | **`293/296 = 0.989865`** | **`0.994652`** | `< 0.990` / `< 0.995` | **`1.000000`** | **`1.000000`** | **KILLS `(SNELL-2)` on `QFree(2)`!** |
| **`C_4[C_4]` (`16v`, 5-reg VT Cayley)** | **`QFree(3)` (cyclic $I_D$)** | **`403/405 = 0.995062`** | **`0.997403`** | `< 0.995` / `< 0.997` | **`1.000000`** | **`1.000000`** | **KILLS `(SNELL-2)` on `QFree(3)`!** |
| **`C_4[C_7^{1,2}]` (`28v`, 9-reg VT)** | **`QFree(3)` (cyclic $I_D$)** | **`0.993071`** *(best inv. $Q$: **`0.999194`**)* | **`0.996348`** *(best inv. $Q$: **`0.999595`**)* | `< 0.994` | **`1.000000`** | **`1.000000`** | **KILLS ALL $\mathrm{Aut}$-inv $Q$!** |
| `C_7^{1,2}[C_4]` (`28v`) / `C_7^{1,2}[C_7^{1,2}]` (`49v`) | `QFree(3)` (cyclic $I_D$) | **`0.997239`** / **`0.996067`** | **`0.998547`** / **`0.997926`** | `< 0.998` | **`1.000000`** | **`1.000000`** | Multiscale `QFree(3)` kills |
| `D21(1,4)`, `D21(2,7)`, `D21(3,10)` ($10^6:1$) | `QFree(3)` (acyclic $I_D$) | `1.1456` / `1.0624` / `1.0406` | $\ge 1.040$ | `1.0000` / **`0.9722`** (`D21(2,7)`) | `1.3870` / `1.2131` / `1.1456` | `1.2909` / `1.1221` / `1.0769` | Acyclic-$I_D$ survives |
| `stair(4;2,2;1,4)`, `stair(5;2,3;2,7)` ($10^6:1$) | `QFree(3)` (acyclic $I_D$) | `1.0771` / `1.0761` | $\ge 1.076$ | **`0.9787`** (`stair(4;2,2)`) | `1.1809` / `1.2162` | `1.0866` / `1.1518` | Acyclic-$I_D$ survives |
| $L_{3,2}$, $L_{3,3}$, `Greedy-Cap-TT(3,1..2,4)` ($10^6:1$) | `QFree(3)` (acyclic $I_D$) | `1.000001`–`1.000631` | $\ge 1.000$ | `< 1` at pinches | `1.000001`–`1.1431` | `1.000001`–`1.1345` | Acyclic-$I_D$ survives |
| `C_4[TT_4]`, `C_5[TT_4]`, `C_7^{1,2}[TT_3]` ($10^6:1$) | `QFree(3)` (acyclic $I_D$) | `1.000001`–`1.002732` | $\ge 1.000$ | `< 1` at pinches | `1.000001`–`1.0187` | `1.000001`–`1.0186` | Acyclic-$I_D$ survives |
| `D31` $L_4(7;3,3)$ ($10^6:1$) & `D30` 144v prime | `QFree(3)` (acyclic $I_D$) | `1.2301` / `1.3918` | $\ge 1.230$ | `1.2339` / `1.2940` | `1.4133` | `1.2652` | Acyclic-$I_D$ survives |
| `456` random sat `QFree(3)` ($n=8..40$, $10^6:1$) + SA | `QFree(3)` + `TT-free` | `min = 2.0000` (sat), `1.0019` (SA), `1.0000` (`TT-free`) | $\ge 1.000$ | fails on TT | `0` violations | `0` violations | `0` violations on acyclic-$I_D$ & `TT-free`! |

### 1.2 Test 6C & Test 6D Audit (`(SNELL-k)` for $k = 2..16$, Canonical vs. Tilted Global Kernels $Q$)

| Instance | $k$ | Fixed-$P^*$ `(SNELL-k)` (`primal` / `dual_ub`) | Other Canonical Diffusive $Q$ (`Q_unif`, `Q_parry`, `Q_{w/d^+}`) | Explicit Equivariant Global $Q$ Repair (Test 6D) | Verdict |
| :--- | :---: | :---: | :---: | :---: | :--- |
| $C_5^{1,2}, C_7^{1..3}, C_9^{1..4}, C_{13}^{1..6}$ | 2 | **`1.000000`** / `1.000000` | `1.000000` | $Q_{\mathrm{maxjump}}$: `1.000000` | Tight at $k = 2$ |
| **$C_7^{1,2}$ (`7v`, 2-reg VT `QFree(3)`)** | **3** | **`53/54 = 0.981481`** (exact!) | **`53/54`** (all coincide by VT) | **$Q_{\mathrm{maxjump}}$: `1.000000`** | **KILLED ($P^*$) / CURED ($Q_{\mathrm{maxjump}}$)** |
| **$C_{13}^{1..4}$ (`13v`, 4-reg VT `QFree(3)`)** | **3** | **`0.963950`** *(exact 6-line UB $\frac{80}{81} = 0.9877$)* | **`0.963950`** | **$Q_{\mathrm{maxjump}}$: `1.000000`** | **KILLED ($P^*$) / CURED ($Q_{\mathrm{maxjump}}$)** |
| **$C_{kd+1}^{1..d}$ ($\forall k \ge 3, d \ge 2$)** | **$\ge 3$** | **$\le 1 - \frac{d}{k(5d^2+6d+4)} < 1$** (`0.8587` at $k=6,d=6$) | **$< 1$** | **$Q_{\mathrm{maxjump}}$: `1.000000`** | **ALL-$k \ge 3$ KILLED ($P^*$) / CURED** |
| `D21(5, 16)` $w = [20, 1, 1]$ (`48v`) | 3 | `0.996737` / **`0.999440 < 1`** | `< 1` | $Q_{\mathrm{hybrid}}$: `> 1` | **KILLED ($P^*$)** |
| `D21(3, 13)` $w = [20, 1, 1]$ (`39v`) | 4 | `0.995642` / **`0.997030 < 1`** | `< 1` | $Q_{\mathrm{hybrid}}$: `> 1` | **KILLED ($P^*$)** |
| `D21(3, 16)` $w = [25.4, 1, 1.8]$ (`48v`) | 5 | `0.951269` / **`0.962047 < 1`** | `< 1` | $Q_{\mathrm{hybrid}}$: `> 1` | **KILLED ($P^*$)** |
| **`D59` `stair(7;3,4;3,19)` (Shannon killer!)** | **6** | `0.927046` / **`0.957147 < 1`** | `Q_unif`: `0.9918`, `Q_parry`: `0.9627` (**all $< 1$**) | **$Q_{\mathrm{hybrid}}(p_{\mathrm{near}}=0.30)$: `1.010810 > 1`** | **KILLED ($P^*$) / CURED ($Q_{\mathrm{hybrid}}$)** |
| **`D54` `D21(5, 36)` $w = [139, 101, 20]$** | **7** | `0.855212` / **`0.884120 < 1`** | `Q_unif`: `0.9157`, `Q_parry`: `0.9089`, `Q_{w/d^+}`: `0.9112` (**all $< 1$**) | **$Q_{\mathrm{hybrid}}$: `1.008756 > 1`** | **KILLED ($P^*$) / CURED ($Q_{\mathrm{hybrid}}$)** |
| `D59` `D21(1, k+1)` $w=[20k-1,21,20]$ ($k=4..16$) | 4..16 | `1.1935` ($k=4$) $\to$ `1.0526` ($k=16$) | `> 1` | `> 1` | Single-jump $m=1$ survives |
| `D42` `135v` ($k=6$), `85v` ($k=7$), `84v` ($k=8$) | 6..8 | `1.1811` / `1.1357` / `1.1060` | `> 1` | `> 1` | Unweighted `D42` survives |

---

## Section 2: Lean-Ready Generic DATG Foundations (`qfree3_pb2_implies_literalCH3` & All-$k$ Snell-Envelope Duality)

### Theorem 1 `[PROVED — LEAN-READY]` (`qfree3_pb2_implies_literalCH3`, 4-Line Exact Scoping Theorem)

*Let $D = (V, A)$ be a finite nonempty `QFree(3)` digraph (no directed cycles of length $1, 2$, or $3$). Suppose there exists a vertex $v \in V$ such that $2 d^+(v) \le |B_2^-(v)|$. Then $|V| \ge 3\delta^+(D) + 1$. Consequently, unweighted `PB(2)` restricted solely to `QFree(3)` digraphs implies Unrestricted `LiteralCH3`.*

*Proof (4 lines).*
We claim the three subsets $\{v\}$, $O_D(v) := \{u \in V : v \to u\}$, and $B_2^-(v) := \{u \in V : \exists \text{ directed } 1\text{- or }2\text{-walk } u \to \dots \to v\}$ are pairwise disjoint:
1. $v \notin O_D(v)$ (no 1-cycle $v \to v$) and $v \notin B_2^-(v)$ (no 1-cycle $v \to v$ and no 2-cycle $v \to y \to v$).
2. If $u \in O_D(v) \cap B_2^-(v)$, then $v \to u$ together with either $u \to v$ (a 2-cycle) or $u \to y \to v$ (a 3-cycle) contradicts $D \in \mathrm{QFree}(3)$.
Hence $|V| \ge |\{v\}| + |O_D(v)| + |B_2^-(v)| \ge 1 + d^+(v) + 2 d^+(v) = 3 d^+(v) + 1 \ge 3\delta^+(D) + 1$. $\square$

---

### Theorem 2 `[PROVED — LEAN-READY]` (All-$k$ Exact Snell-Envelope Rényi-$\alpha$ Stopping Duality & Subtree-BFS Equivalence)

Let $(D = (V, A), w)$ be a finite digraph with positive vertex weights $w \in \mathbb{R}_{>0}^V$, let $Q$ be any global ($v$-independent) backward Markov kernel supported on $D^{\mathrm{rev}}$ ($Q(y, x) \ge 0$, $\sum_{x \in I_D(y)} Q(y, x) = 1$, $Q(y, x) > 0 \implies x \to y$), let $k \ge 1$, and fix $v \in V$ with $I_D(v) \ne \emptyset$.

1. **Part 2A (Exact History-to-Markov Flow Equivalence):**
   Let $\mathcal{P}_{\mathrm{hist}}^{(k)}(v; Q)$ be the set of all stopped vertex laws $\nu(u) = \mathbb{P}(X_{-\tau} = u)$ obtained by choosing an arbitrary step-1 distribution $q_1 \in \Delta(I_D(v))$, running $X_{-(t+1)} \mid \mathcal{F}_t \sim Q(X_{-t}, \cdot)$ for $t = 1, \dots, k - 1$ ($\mathcal{F}_t := \sigma(X_{-1}, \dots, X_{-t})$), and stopping at an arbitrary randomized **causal** (adapted) stopping time $\tau \in \{1, \dots, k\}$. Define the $O(k|V|)$-variable Markovian time-state stopping flow polytope $\mathcal{P}_{\mathrm{stop}}^{(k)}(v; Q) \subseteq \Delta(B_k^-(v))$ consisting of all $\nu(u) = \sum_{t=1}^k s_t(u)$ generated by nonnegative vectors $(m_t, s_t, a_t)_{t=1}^k$ satisfying:
   $$m_1 \in \Delta\bigl(I_D(v)\bigr), \qquad s_t + a_t = m_t \;\;(1 \le t \le k-1), \qquad m_{t+1} = a_t^\top Q \;\;(1 \le t \le k-1), \qquad s_k = m_k.$$
   Then $\mathcal{P}_{\mathrm{hist}}^{(k)}(v; Q) = \mathcal{P}_{\mathrm{stop}}^{(k)}(v; Q)$.

2. **Part 2B (Exact Zero-Gap All-$k$ Snell-Envelope Rényi-$\alpha$ Duality):**
   Define $\mathcal{E}_\alpha^{\mathrm{Snell},(k)}(v; Q) := \max_{\nu \in \mathcal{P}_{\mathrm{stop}}^{(k)}(v; Q)} e^{H_\alpha^{(w)}(\nu)}$ for $\alpha \in [0, \infty]$, where $e^{H_\alpha^{(w)}(\nu)} = \bigl(\sum_u w_u^{1-\alpha}\nu(u)^\alpha\bigr)^{1/(1-\alpha)}$ (with standard limits at $\alpha \in \{0, 1, \infty\}$). For any vector $g \in \mathbb{R}^{B_k^-(v)}$, define the backward **Snell superharmonic DP** $V_k(g; Q) := g$ and $V_t(g; Q)(u) := \min\bigl(g_u,\; (Q V_{t+1}(g; Q))(u)\bigr)$ for $t = k - 1, \dots, 1$ (and the dual max-Snell DP $\overline{V}_k(g; Q) := g$, $\overline{V}_t(g; Q)(u) := \max(g_u, (Q \overline{V}_{t+1}(g; Q))(u))$). Then exact zero-gap duality holds for EVERY $k \ge 1$ and EVERY $\alpha \in [0, \infty]$:
   - **$\alpha \in (1, \infty]$ (conjugate $\beta = \frac{\alpha}{\alpha - 1} \in [1, \infty)$; $\alpha = 2 \iff \beta = 2$):**
     $$\mathcal{E}_\alpha^{\mathrm{Snell},(k)}(v; Q) \;=\; \min_{\lambda \in \mathbb{R}_{\ge 0}^{B_k^-(v)}} \left\{ \sum_{u \in B_k^-(v)} w_u \lambda_u^\beta \;:\; V_1(\lambda; Q)(y) \ge 1 \;\;\forall y \in I_D(v) \right\}.$$
     In particular, at $\alpha = 2$, `(SNELL-k)` is a pure convex QP in both primal and lifted dual form ($v_t \le \lambda$, $v_t \le Q v_{t+1}$, $v_1|_{I_D(v)} \ge 1$), and its linear minimization oracle over $\mathcal{P}_{\mathrm{stop}}^{(k)}(v; Q)$ is solved in $O(k|A|)$ time by the exact Snell DP $\min_{\nu} \langle g, \nu \rangle = \min_{y \in I_D(v)} V_1(g; Q)(y)$.
   - **$\alpha = 1$ (Shannon entropy — Log-Snell / Multiplicative-Snell DP):**
     $$\mathcal{E}_1^{\mathrm{Snell},(k)}(v; Q) \;=\; \inf_{z \in \mathbb{R}_{>0}^{B_k^-(v)}} \left\{ \sum_{u \in B_k^-(v)} w_u z_u \;:\; V_1(\log z; Q)(y) \ge 0 \;\;\forall y \in I_D(v) \right\},$$
     equivalently $W_k(u) = z_u$, $W_t(u) = \min\bigl(z_u,\; \prod_x W_{t+1}(x)^{Q(u, x)}\bigr)$, $W_1(y) \ge 1\ \forall y \in I_D(v)$.
   - **$\alpha \in (0, 1)$:**
     $$\mathcal{E}_\alpha^{\mathrm{Snell},(k)}(v; Q) \;=\; \inf_{z \in \mathbb{R}_{>0}^{B_k^-(v)}} \left\{ \sum_{u \in B_k^-(v)} w_u z_u \;:\; \overline{V}_1\bigl(z^{1 - 1/\alpha}; Q\bigr)(y) \le 1 \;\;\forall y \in I_D(v) \right\}.$$
   - **$\alpha = 0$:** $\mathcal{E}_0^{\mathrm{Snell},(k)}(v; Q) = w\bigl(\{u \in B_k^-(v) : \exists\, 1 \le t \le k,\; \exists y \in I_D(v),\; Q^{t-1}(y, u) > 0\}\bigr) \le |B_k^-(v)|_w$.

3. **Part 2C (Exact Subtree-Proportional BFS Tree Equivalence):**
   For **every** finite weighted digraph $(D, w)$ (with $I_D(u) \ne \emptyset$ for all $u$), **every** $k \ge 1$, **every** $\alpha \in [0, \infty]$, and **every** $v \in V$:
   $$\max_{Q \text{ Markov on } D^{\mathrm{rev}}} \mathcal{E}_\alpha^{\mathrm{Snell},(k)}(v; Q) \;=\; \bigl|B_k^-(v)\bigr|_w.$$

*Proof.*
- **Part 2A:** Given any adapted stopping time $\tau \in \{1, \dots, k\}$, set $m_t(u) := \mathbb{P}(\tau \ge t, X_{-t} = u)$, $s_t(u) := \mathbb{P}(\tau = t, X_{-t} = u)$, $a_t(u) := \mathbb{P}(\tau > t, X_{-t} = u)$. Clearly $s_t + a_t = m_t$, $s_k = m_k$, and $\nu(u) = \sum_{t=1}^k s_t(u)$. Because $\{\tau > t\} \in \mathcal{F}_t$ and $X_{-(t+1)} \mid \mathcal{F}_t \sim Q(X_{-t}, \cdot)$, we have $m_{t+1}(x) = \sum_u \mathbb{P}(\tau > t, X_{-t} = u) Q(u, x) = (a_t^\top Q)(x)$. Conversely, any flow $(m_t, s_t, a_t)$ defines a Markovian stopping probability $\sigma_t(u) := s_t(u) / m_t(u) \in [0, 1]$ (when $m_t(u) > 0$) realizing the exact same marginal $\nu$.
- **Part 2B (Weak Duality — 3 lines):** For ANY flow $(m_t, s_t, a_t) \in \mathcal{P}_{\mathrm{stop}}^{(k)}(v; Q)$ and ANY vector $g$, since $V_t \le g$ and $V_t \le Q V_{t+1}$ for $1 \le t \le k-1$ and $V_k = g$:
  $$\sum_u m_t(u) V_t(u) \;=\; \sum_u s_t(u) V_t(u) + \sum_u a_t(u) V_t(u) \;\le\; \sum_u s_t(u) g_u + \sum_x (a_t^\top Q)(x) V_{t+1}(x) \;=\; \sum_u s_t(u) g_u + \sum_x m_{t+1}(x) V_{t+1}(x).$$
  Telescoping $t = 1, \dots, k$ gives $\sum_{y \in I_D(v)} m_1(y) V_1(g; Q)(y) \le \sum_{u} \nu(u) g_u$ (and the reverse inequality $\sum_u \nu(u) g_u \le \sum_y m_1(y) \overline{V}_1(g; Q)(y)$ for $\overline{V}_t$). Applying Hölder ($\alpha \in (1, \infty)$: $g = \lambda \implies 1 \le \langle \nu, \lambda \rangle \le (e^{H_\alpha^{(w)}(\nu)})^{-1/\beta} (\sum w_u \lambda_u^\beta)^{1/\beta}$), Gibbs–Jensen ($\alpha = 1$: $g = \log z \implies \langle \nu, \log z \rangle \ge 0 \implies H_1^{(w)}(\nu) \le \log\sum w_u z_u$), or reverse-exponent Hölder ($\alpha \in (0, 1)$: $g = z^{1-1/\alpha} \implies \langle \nu, g \rangle \le 1 \implies e^{H_\alpha^{(w)}(\nu)} \le \sum w_u z_u$) immediately yields weak duality.
- **Part 2B (Strong Duality):** $\mathcal{P}_{\mathrm{stop}}^{(k)}(v; Q)$ is a compact nonempty polytope defined by linear inequalities. For $\alpha \in (1, \infty)$, minimizing the strictly convex objective $F(\nu) = \sum w_u^{1-\alpha}\nu(u)^\alpha$ over the linear flow polytope satisfies linear-constraint KKT optimality with zero duality gap: there exist multipliers $\mu \in \mathbb{R}$ (for $\sum m_1 = 1$) and $u_t \in \mathbb{R}^{B_k^-(v)}$ (for flow conservation) such that $\tilde{\lambda}_x := (\nu^*(x)/w_x)^{\alpha - 1}$ satisfies $u_k = \tilde{\lambda}$, $u_t \le \tilde{\lambda}$, $u_t \le Q u_{t+1}$ ($1 \le t \le k-1$), $u_1(y) \ge \mu$ ($\forall y \in I_D(v)$), and $\mu = \langle \nu^*, \tilde{\lambda} \rangle = F(\nu^*) > 0$. Setting $\lambda^* := \tilde{\lambda} / \mu \ge 0$, backward induction using monotonicity of $Q \ge 0$ gives $V_t(\lambda^*; Q) \ge u_t / \mu$ for all $t$, hence $V_1(\lambda^*; Q)(y) \ge 1$ on $I_D(v)$ and $\sum w_u (\lambda_u^*)^\beta = \mu^{-\beta} \sum w_u^{1-\alpha} (\nu^*(u))^\alpha = F(\nu^*)^{1/(1-\alpha)} = e^{H_\alpha^{(w)}(\nu^*)}$. The cases $\alpha = 1$ ($z_u^* = \frac{\nu^*(u)}{w_u} e^{H_1^{(w)}(\nu^*)}$), $\alpha \in (0, 1)$, and $\alpha \in \{0, \infty\}$ follow identically by KKT/LP duality.
- **Part 2C (5-line Subtree-Proportional BFS Construction):** Let $T$ be any backward shortest-path BFS tree rooted at $v$ spanning $B_k^-(v)$ of depth $\le k$, with children $\mathrm{ch}_T(u) \subseteq I_D(u)$ and subtree weight $W_T(u) := \sum_{x \in \mathrm{subtree}_T(u)} w_x$ (so $\sum_{y \in \mathrm{ch}_T(v)} W_T(y) = |B_k^-(v)|_w$). Define the global Markov kernel $Q_{\mathrm{BFS}}$ by $Q_{\mathrm{BFS}}(u, x) := \frac{W_T(x)}{\sum_{x' \in \mathrm{ch}_T(u)} W_T(x')}$ for every internal node $u$ of $T$ and $x \in \mathrm{ch}_T(u)$ (and arbitrary valid rows elsewhere). At $v$, run the causal stopping policy $m_1(y) := W_T(y) / |B_k^-(v)|_w$ ($y \in \mathrm{ch}_T(v)$) and stop probability $\sigma(u) := w_u / W_T(u)$ at every node $u \in T$ (note leaves have $W_T(u) = w_u \implies \sigma(u) = 1$). By induction down $T$, the arriving mass at every $u \in B_k^-(v)$ is $m_{\mathrm{dist}(u,v)}(u) = W_T(u) / |B_k^-(v)|_w$, so the stopped mass is **exact uniform** $\nu(u) = m_{\mathrm{dist}(u,v)}(u) \cdot \frac{w_u}{W_T(u)} = \frac{w_u}{|B_k^-(v)|_w}$, achieving $e^{H_\alpha^{(w)}(\nu)} = |B_k^-(v)|_w$ for EVERY $\alpha \in [0, \infty]$! $\square$

*(Verified to `1e-13` on $C_4[C_7^{1,2}]$ ($k=2$), `D21(5,36)` ($k=7$), and `stair(7;3,4;3,19)` ($k=6$) in `verify_s6_snell_qfree3.py` Section 2D.)*

---

## Section 3: Exact Wald–Shannon Stopped Markov Entropy Balance Identity & Pure-$P^*$ Refutation

Let $(D = (V, A), w)$ be any finite strongly connected weighted digraph, $P(x, y) := \frac{w_y}{d_w^+(x)}\mathbf{1}_{x \to y}$, $\pi^\top P = \pi^\top$ ($\pi > 0$), $P^*(y, x) := \frac{\pi_x P(x, y)}{\pi_y}$, and $\Phi(u) := \log\frac{\pi_u}{w_u}$. For any causal $k=2$ stopping policy $\sigma(v, y) \in [0, 1]$ ($y \in I_D(v)$) on the stationary backward chain $(X_0, X_{-1}, X_{-2})$ ($X_0 \sim \pi$, transitions $P^*$, $\mathbb{P}(\tau = 1 \mid X_0 = v, X_{-1} = y) = \sigma(v, y)$), let $\nu_v^{(\sigma)}(u) := \mathbb{P}(X_{-\tau} = u \mid X_0 = v)$, $\bar{\nu}(u) := \sum_v \pi_v \nu_v^{(\sigma)}(u)$, $p_2(v) := \sum_{y} P^*(v, y)(1 - \sigma(v, y))$, and $q_1^{(2)}(y \mid v) := \frac{P^*(v, y)(1 - \sigma(v, y))}{p_2(v)}$.

### Theorem 3 `[PROVED — LEAN-READY]` (Exact Wald–Shannon Balance, TT-Confusion Annihilation, & Pure-$P^*$ Refutation)

1. **Part 3A (Exact 6-Term Wald–Shannon Stopped Markov Balance Identity):**
   For **every** finite strongly connected weighted digraph $(D, w)$ and **every** causal stopping rule $\sigma(v, y) \in [0, 1]$:
   $$\begin{aligned}
   \sum_{v \in V} \pi_v H_1^{(w)}\bigl(\nu_v^{(\sigma)}\bigr)
   &\;=\; \underbrace{\sum_{u \in V} \bar{\nu}(u)\log d_w^+(u)}_{\text{Stopped-marginal log-degree}}
   \;+\; \underbrace{\sum_{v, y} \pi_v P^*(v, y)\, h_2\bigl(\sigma(v, y)\bigr)}_{\text{Stopping decision entropy}}
   \;+\; \underbrace{\mathbb{P}(\tau = 2)\, D_{\mathrm{KL}}\!\bigl(q_1^{(2)}(\cdot \mid X_0) \,\big\|\, P^*(X_0, \cdot)\bigr)}_{\ge\, 0\text{ (Step-1 selection surplus)}} \\
   &\qquad +\; \underbrace{\mathbb{P}(\tau = 2)\, I\bigl(X_{-1}; X_{-2} \mid X_0, \tau = 2\bigr)}_{\ge\, 0\text{ (2-step branching surplus)}}
   \;+\; \underbrace{\Delta\Phi(\sigma)}_{\text{Local potential drift}}
   \;-\; \underbrace{H\bigl(\tau \mid X_0, X_{-\tau}\bigr)}_{\text{TT time-confusion penalty}},
   \end{aligned}$$
   where $h_2(p) := -p\log p - (1-p)\log(1-p)$ and
   $$\Delta\Phi(\sigma) \;:=\; \mathbb{E}_\pi\!\Bigl[\mathbf{1}_{\tau = 1}\bigl(\Phi(X_0) - \Phi(X_{-1})\bigr) + \mathbf{1}_{\tau = 2}\bigl(\Phi(X_{-1}) - \Phi(X_{-2})\bigr)\Bigr].$$
   *Specializations:*
   - Whenever $(D, w)$ is **weighted-Eulerian** ($d_w^+ = d_w^-$, so $\pi_u \propto w_u$ and $\Phi \equiv \mathrm{const}$), $\Delta\Phi(\sigma) \equiv 0$ for EVERY stopping policy $\sigma$.
   - Whenever $\sigma(v, y) \equiv \frac{1}{2}$ (constant), $\bar{\nu} = \pi$, $h_2 \equiv \log 2$, $D_{\mathrm{KL}} = 0$, $\Delta\Phi = 0$, recovering `V60` Theorem 4B identically!
   - *(All-$k$ Telescoping Form):* For any $k \ge 1$ and any causal stopping time $\tau \in \{1, \dots, k\}$ adapted to $\mathcal{F}_t = \sigma(X_0, X_{-1}, \dots, X_{-t})$, expanding $H_1^{(w)}(X_{-1}, \dots, X_{-\tau}, \tau \mid X_0)$ sequentially gives the exact all-$k$ identity:
     $$\sum_v \pi_v H_1^{(w)}(\nu_v^{(\tau)}) = \mathbb{E}_\pi\!\left[\sum_{t=1}^\tau \log d_w^+(X_{-t})\right] + \sum_{t=1}^{k-1} \mathbb{E}_\pi\!\bigl[\mathbf{1}_{\tau \ge t}\, h_2(\sigma_t(\mathcal{F}_t))\bigr] + \Bigl(D_{\mathrm{KL}}(\bar{\nu}\|\pi) + H_1^{(w)}(\bar{\nu}) - H_1^{(w)}(\pi)\Bigr) - H(\tau \mid X_0, X_{-\tau}) - H(X_{-1},\dots,X_{-(\tau-1)} \mid X_0, X_{-\tau}, \tau).$$
     *(Note the exact weighted entropy difference $H_1^{(w)}(\bar{\nu}) - H_1^{(w)}(\pi)$ with base measure $w$, correcting the unweighted $H(\bar{\nu}) - H(\pi)$ shorthand in Carbon B's sketch.)*

2. **Part 3B (Exact TT-Confusion Annihilation & Refutation of Pure-$P^*$ Causal Stopping):**
   - **(Exact TT-Confusion Annihilation):** Let $M(v) := I_D(v) \cap R_2^-(v)$ be the transitive-triangle base overlap at $v$. Setting $\sigma(v, y) := 0$ for all $y \in M(v)$ forces $\operatorname{supp}(X_{-1} \mid \tau = 1, X_0 = v) \subseteq I_D(v) \setminus R_2^-(v)$ and $\operatorname{supp}(X_{-2} \mid \tau = 2, X_0 = v) \subseteq R_2^-(v)$ to be **100% disjoint**, annihilating time-confusion identically: $H(\tau \mid X_0, X_{-\tau}) \equiv 0$ on EVERY digraph with arbitrary transitive triangles!
   - **(Exact Rational Refutation of Pure-$P^*$ Causal Stopping on 7v `QFree(3)` $C_7^{1,2}$):** Fixing step 1 to $q_1 = P^*$ is **strictly too rigid** even on the 7-vertex 2-regular `QFree(3)` circulant $C_7^{1,2}$ ($d^+ = 2$, $2d^+ = 4$): for any $(\sigma_5, \sigma_6) \in [0, 1]^2$, $\nu = (\frac{1-\sigma_5}{4}, \frac{2-\sigma_5-\sigma_6}{4}, \frac{\sigma_5}{2} + \frac{1-\sigma_6}{4}, \frac{\sigma_6}{2})$ on $\{3, 4, 5, 6\}$ minimizes $\sum \nu_u^2$ uniquely at $\sigma^* = (\frac{9}{35}, \frac{19}{35})$ with $\nu^* = (\frac{13}{70}, \frac{3}{10}, \frac{17}{70}, \frac{19}{70})$, giving at **every** vertex:
     $$\max_{\sigma \in [0, 1]^2} e^{H_2(\nu_v^{(\sigma)})} \;=\; \frac{35}{9} \;<\; 4 \;=\; 2 d^+(v) \quad\Bigl(\text{ratio } \frac{35}{36} \approx 0.972222\Bigr), \qquad \max_{\sigma \in [0, 1]^2} \frac{e^{H_1(\nu_v^{(\sigma)})}}{2 d^+(v)} \;=\; 0.985409 \;<\; 1.$$

3. **Part 3C (2-Step Expansion vs. TT-Confusion `PB(2)` Closure):**
   Every strongly connected weighted digraph $(D, w)$ satisfying $\frac{1}{2} I_\Pi(X_1; X_2 \mid X_0) \ge H_\Pi(T \mid X_{-T}, X_0)$ (strictly generalizing `TT-free` where $H_\Pi = 0$) satisfies weighted Shannon `(2.1)` and weighted `PB(2)`.

*Proof of Part 3A.* By the chain rule on $(X_{-\tau}, \tau) \mid X_0$:
$$H_1^{(w)}(X_{-\tau} \mid X_0) + H(\tau \mid X_0, X_{-\tau}) = H(\tau \mid X_0) + \mathbb{P}(\tau=1) H_1^{(w)}(X_{-1} \mid X_0, \tau=1) + \mathbb{P}(\tau=2) H_1^{(w)}(X_{-2} \mid X_0, \tau=2).$$
Because the base weight $w$ acts only on $X_{-2}$ (not $X_{-1}$), the chain rule on $(X_{-1}, X_{-2}) \mid (X_0, \tau=2)$ gives
$$H_1^{(w)}(X_{-2} \mid X_0, \tau=2) = H_1^{(w)}(X_{-2} \mid X_0, X_{-1}, \tau=2) + I(X_{-1}; X_{-2} \mid X_0, \tau=2).$$
Using $-\log\frac{P^*(u, x)}{w_x} = \log d_w^+(x) + \Phi(u) - \Phi(x)$ (from $P^*(u, x) = \frac{\pi_x w_u}{\pi_u d_w^+(x)}$) and causality $X_{-2} \perp \tau \mid (X_0, X_{-1})$:
- The $\tau = 1$ terms combine with $-\sum_v \pi_v p_1(v)\log p_1(v)$ from $H(\tau \mid X_0)$ (canceling $\log p_1(v)$) to yield $\sum_{v,y}\pi_v P^*(v,y)\sigma(v,y)\bigl[\log d_w^+(y) + \Phi(v) - \Phi(y) - \log\sigma(v,y)\bigr]$.
- The $\tau = 2$ conditional entropy gives $\sum_{v,y,x}\pi_v P^*(v,y)(1-\sigma(v,y)) P^*(y,x)\bigl[\log d_w^+(x) + \Phi(y) - \Phi(x)\bigr]$.
- Finally, adding and subtracting $-\sum_{v,y}\pi_v P^*(v,y)(1-\sigma(v,y))\log(1-\sigma(v,y))$ turns $-\sum_{v,y}\pi_v P^*(v,y)\sigma\log\sigma - \sum_v \pi_v p_2(v)\log p_2(v)$ into $\sum_{v,y}\pi_v P^*(v,y) h_2(\sigma(v,y)) + \sum_{v,y}\pi_v P^*(v,y)(1-\sigma(v,y))\log\frac{1-\sigma(v,y)}{p_2(v)} = \sum_{v,y}\pi_v P^*(v,y) h_2(\sigma(v,y)) + \mathbb{P}(\tau=2)\, D_{\mathrm{KL}}(q_1^{(2)} \| P^*)$.
Collecting the $\log d_w^+$ terms yields $\sum_u \bar{\nu}(u)\log d_w^+(u)$, establishing the exact identity. *(Verified to `0.00e+00`–`1.78e-15` in `verify_s6_snell_qfree3.py` Section 3.)* $\square$

---

## Section 4: Complete All-$k \ge 3$, Multi-Scale, & Equivariant Global-$Q$ No-Go Theorems for `(SNELL-k)`

### Theorem 4 `[PROVED — ZERO-FLOAT EXACT RATIONAL CERTIFICATES]` (Complete Refutation of Fixed-$P^*$ & Equivariant-Global-$Q$ `(SNELL-k)`)

1. **Part 4A (All-$k \ge 3$, All-$d \ge 2$ Closed-Form Refutation of Fixed-$P^*$ `(SNELL-k)` Even on Vertex-Transitive Circulants):**
   For **every** integer $k \ge 3$ and **every** integer $d \ge 2$, the unweighted vertex-transitive $d$-regular `QFree(k)` circulant $C_{kd+1}^{1..d}$ satisfies at **every** vertex $v \in \mathbb{Z}_{kd+1}$:
   $$\mathcal{E}_2^{\mathrm{Snell},(k)}(v; P^*) \;\le\; kd \;-\; \frac{d^2}{5 d^2 + 6 d + 4} \;<\; kd \;=\; k\, d^+(v).$$
   In particular, on the 7-vertex 2-regular `QFree(3)` circulant $C_7^{1,2}$ at $k = 3$, this bound hits the **exact optimum** $\mathcal{E}_2^{\mathrm{Snell},(3)}(v; P^*) = \frac{53}{9} < 6$ (ratio $\frac{53}{54} \approx 0.981481$). Furthermore, fixed-$P^*$ `(SNELL-k)` fails on the `D59` $k = 6$ Shannon killer `stair(7;3,4;3,19)` (`dual_ub = 0.957147 < 1`) and `D54` $k = 7$ `D21(5, 36)` (`dual_ub = 0.884120 < 1`). Conversely, Test 6D explicit equivariant global kernels cure all three: $Q_{\mathrm{maxjump}}(y, y - d) = 1$ achieves exact `1.000000` on ALL $C_{kd+1}^{1..d}$, and $Q_{\mathrm{hybrid}}$ cures `stair(7;3,4;3,19)` (`1.010810 > 1`) and `D21(5, 36)` (`1.008756 > 1`).

   *Proof of Part 4A (6 lines, zero-float!).*
   By vertex-transitivity, fix $v = 0$ and label $B_k^-(0) = \{-1, -2, \dots, -kd\}$ by $j \in \{1, \dots, kd\}$ (representing vertex $-j \bmod (kd+1)$). Define the 4-entry perturbation vector $h \in \mathbb{Z}^{kd}$:
   $$h_{(k-1)d - 1} := +1, \qquad h_{(k-1)d} := -1, \qquad h_{(k-1)d + 1} := d + 1, \qquad h_{kd} := -(2d + 1),$$
   and $h_j := 0$ for all other $j \in \{1, \dots, kd\}$. Compute the Snell DP $V_t(h; P^*)$ ($P^*$ averages uniformly over $\{u+1, \dots, u+d\}$):
   - At $t = k - 1$: $(P^* h)((k-1)d) = \frac{1}{d}((d+1) - (2d+1)) = -1 = h_{(k-1)d}$; $(P^* h)((k-1)d - 1) = \frac{1}{d}(-1 + (d+1)) = +1 = h_{(k-1)d - 1}$ (since $d \ge 2$, the window excludes $kd$ and contains both $(k-1)d$ and $(k-1)d + 1$); and for every $u \le (k-1)d - 2$, the window excludes $kd$ and whenever it includes $(k-1)d$ it also includes $(k-1)d - 1$, giving $(P^* h)(u) \ge 0 = h_u$. Hence $V_{k-1}((k-1)d) = -1$, $V_{k-1}((k-1)d - 1) = +1$, and $V_{k-1}(u) = 0$ for all $u \le (k-1)d - 2$.
   - At $t = k - 2$ (which exists with $k - 2 \ge 1$ because **$k \ge 3$**!): for $u = (k-2)d$, the window $\{(k-2)d+1, \dots, (k-1)d\}$ contains BOTH $(k-1)d - 1$ ($+1$) and $(k-1)d$ ($-1$) since $d \ge 2$, giving $(P^* V_{k-1})((k-2)d) = 0 = h_{(k-2)d}$; for all $u < (k-2)d$, the window avoids $(k-1)d$, so $(P^* V_{k-1})(u) \ge 0$. Hence $V_{k-2}(u) \ge 0$ for all $u \le (k-2)d$, and by backward induction $V_1(y) \ge 0$ for all $y \in \{1, \dots, d\}$.
   - Now set $\lambda_j := 1 + t h_j$ with $t := \frac{d}{5d^2 + 6d + 4} \in \bigl(0, \frac{1}{2d+1}\bigr)$ (since $2d^2 + d < 5d^2 + 6d + 4$, $\lambda_j > 0$ everywhere). By translation invariance and positive homogeneity of $V_1(\cdot; P^*)$, $V_1(\lambda; P^*)(y) = 1 + t V_1(h; P^*)(y) \ge 1$ for all $y \in I_D(0)$. Using $\sum h_j = -d$ and $\sum h_j^2 = 1 + 1 + (d+1)^2 + (2d+1)^2 = 5d^2 + 6d + 4$, Theorem 2B certifies:
     $$\mathcal{E}_2^{\mathrm{Snell},(k)}(0; P^*) \;\le\; \sum_{j=1}^{kd} (1 + t h_j)^2 \;=\; kd - 2 d t + (5d^2 + 6d + 4) t^2 \;=\; kd - \frac{d^2}{5d^2 + 6d + 4} \;<\; kd. \quad \square$$

2. **Part 4B (Exact Rational Refutation of Fixed-$P^*$ `(SNELL-2)` on `QFree(3)` $C_4[C_4]$ & `QFree(2)` $C_3[C_3]$):**
   - **On `QFree(3)` 16-vertex 5-regular vertex-transitive Cayley $C_4[C_4]$:** At $v = (0, 0)$, $B_2^-(0, 0)$ partitions into $u_1 = (0, 2)$ (size $1$), $u_2 = (0, 3)$ (size $1$), $B_3 = \{3\} \times \mathbb{Z}_4$ (size $4$), and $B_2 = \{2\} \times \mathbb{Z}_4$ (size $4$). Setting the exact rational potential $\lambda_1 = \frac{65}{81}$, $\lambda_2 = 1$, $\lambda_3 = \frac{85}{81}$, $\lambda_4 = \frac{80}{81}$ satisfies $\lambda_2 \ge 1$, $\lambda_3 \ge 1$, $(P^*\lambda)_{(0,3)} = \frac{1}{5}\lambda_1 + \frac{4}{5}\lambda_3 = 1$, and $(P^*\lambda)_{B_3} = \frac{1}{5}\lambda_3 + \frac{4}{5}\lambda_4 = 1$, certifying at **every** vertex:
     $$\mathcal{E}_2^{\mathrm{Snell}}(v; P^*) \;=\; \left(\frac{65}{81}\right)^2 + 1^2 + 4\left(\frac{85}{81}\right)^2 + 4\left(\frac{80}{81}\right)^2 \;=\; \frac{806}{81} \;<\; 10 \;=\; 2 d^+(v) \qquad \Bigl(\text{ratio } \frac{403}{405} \approx 0.995062\Bigr),$$
     and Shannon `(SNELL-2)` likewise fails at $\mathcal{E}_1^{\mathrm{Snell}}(v; P^*) / 10 = 0.997403 < 1$! *(By contrast, the unique equivariant kernel $Q_{1/3}$ placing probability $p = \frac{1}{3}$ on inner arcs and $\frac{2}{3}$ on outer arcs cures $C_4[C_4]$ to exact $10/10 = 1.000000$ via $s_{(0,3)} = \frac{1}{10}, a_{(0,3)} = \frac{3}{10}, a_{B_3} = \frac{6}{10}$!)*
   - **On `QFree(2)` 9-vertex 4-regular vertex-transitive $C_3[C_3]$:** The exact rational dual $\lambda = (\frac{28}{37}, 1, \frac{40}{37}, \frac{36}{37})$ certifies $\mathcal{E}_2^{\mathrm{Snell}}(v; P^*) = \frac{293}{37} < 8$ (ratio $\frac{293}{296} \approx 0.989865$, Shannon `0.994652 < 1`).

3. **Part 4C (Universal $\mathrm{Aut}$-Invariant Global-$Q$ No-Go Theorem on `QFree(3)`):**
   For **every** integer $d_1 \ge 2$, let $G := C_{3d_1+1}^{1..d_1}$ ($r := 3d_1 + 1$, $d_1$-regular, `QFree(3)`) and $D := C_4[G]$ ($4r$-vertex, $(d_1 + r)$-regular, vertex-transitive `QFree(3)`; smallest instance: **28-vertex 9-regular $C_4[C_7^{1,2}]$**). Then for **EVERY** $\mathrm{Aut}(D)$-invariant global Markov kernel $Q$ and **EVERY** Rényi order $\alpha \in (0, \infty]$ (including Shannon $\alpha = 1$, Rényi-2 $\alpha = 2$, and $\alpha \to 0^+$):
   $$\mathcal{E}_\alpha^{\mathrm{Snell}}(v; Q) \;<\; 2\, d^+(v) \qquad (\forall\, v \in V(D)).$$
   On $C_4[C_7^{1,2}]$, optimizing over ALL $\mathrm{Aut}$-invariant kernels $(p_1, p_2, p_{\mathrm{ext}})$ gives exact ceiling `0.999194 < 1` (Rényi-2) and `0.999595 < 1` (Shannon), attained at $(p_1, p_2) \approx (0, 0.345)$.

   *Proof of Part 4C (4 lines!).*
   In $D = C_4[G]$, $d^+ = d_1 + r$ and $|B_2^-(0, 0)| = 2 d_1 + 2 r = 2 d^+$ (tight!), consisting of $I_G$ ($d_1$ vertices), $R_2^G \setminus I_G$ ($d_1$ vertices), Block $3$ ($r$ vertices), and Block $2$ ($r$ vertices). Hence for ANY $\alpha \in (0, \infty]$, achieving $\mathcal{E}_\alpha^{\mathrm{Snell}}(0; Q) = 2 d^+ = |B_2^-(0, 0)|$ requires $\nu$ to be the **exact uniform** law $\frac{1}{2 d^+}$ on all $2 d^+$ vertices of $B_2^-(0, 0)$. Let $p \in [0, 1]$ be the total inner-arc probability of any $\mathrm{Aut}(D)$-invariant kernel $Q$ (so $1 - p$ is its total outer-arc probability to the previous block). Clearly $p \in (0, 1)$ is necessary to reach both $R_2^G \setminus I_G$ and Block $2$.
   - The $d_1$ vertices of $R_2^G \setminus I_G$ receive mass ONLY from continuing out of $I_G$ via inner arcs (prob $\le p$), forcing $a(I_G) \ge \frac{d_1}{2 d^+ p}$, which spills $\ge \frac{d_1(1 - p)}{2 d^+ p}$ onto Block $3$.
   - The $r$ vertices of Block $2$ receive mass ONLY from continuing out of Block $3$ via outer arcs (prob $1 - p$), forcing $a(\text{Block } 3) = \frac{r}{2 d^+ (1 - p)}$, which spills $\frac{r p}{2 d^+ (1 - p)}$ back onto Block $3$.
   - Therefore the total mass spilled onto Block $3$ strictly exceeds its uniform quota $\frac{r}{2 d^+}$:
     $$\nu(\text{Block } 3) - \frac{r}{2 d^+} \;\ge\; \frac{1}{2 d^+}\left(\frac{d_1(1 - p)}{p} + \frac{r p}{1 - p} - r\right) \;=\; \frac{(d_1 + 2r)p^2 - (2d_1 + r)p + d_1}{2 d^+\, p(1 - p)} \;>\; 0$$
     because the quadratic numerator has strictly negative discriminant $\Delta = (2d_1 + r)^2 - 4 d_1 (d_1 + 2r) = r(r - 4 d_1) = (3d_1 + 1)(1 - d_1) < 0$ for every $d_1 \ge 2$! (At $d_1 = 2, r = 7$: $16p^2 - 11p + 2 = (4p - \frac{11}{8})^2 + \frac{7}{64} \ge \frac{7}{64} > 0$.) $\square$

---

## Section 5: Crossing the `TT-Free` $\to$ Transitive-Triangle `QFree(3)` Gap (Four Unconditional All-$n$, All-$d$ Closures)

Every counterexample to fixed-$P^*$ `(SNELL-2)` in Theorem 4 has a **directed cycle inside $I_D(v)$** (no source in $D[I_D(v)]$). Meanwhile, **Uniform-Time Shannon `(2.1)`** and **Adaptive-$\theta$ `(2.1-θ)`** survive every multiscale and extreme-pinch `QFree(3)` test with `0` violations, and **fixed-$P^*$ `(SNELL-2)`** survives every `TT-free` and acyclic-$I_D$ `QFree(3)` test with `0` violations. We now prove **four elementary, zero-Zeno, all-$n$, all-$d$ theorems** pushing rigorously across the `TT-Free` $\to$ Transitive-Triangle `QFree(3)` gap.

### Theorem 5A `[PROVED — LEAN-READY]` (4-Line Weighted-Eulerian & Weighted-In-Regular Source-in-$I_D(v^*)$ Full-Hierarchy Closure — Arbitrary Transitive Triangles up to Full $TT_d$)

*Let $(D, w)$ be ANY finite digraph with positive vertex weights $w > 0$ that is either:*
1. ***Weighted-Eulerian** ($d_w^+(u) = d_w^-(u) > 0$ for all $u \in V$), OR*
2. ***Weighted-in-regular** ($d_w^-(u) = c > 0$ for all $u \in V$, arbitrarily non-Eulerian $d_w^+$).*

*Let $v^* \in \arg\min_{u \in V} d_w^+(u)$. Suppose the induced in-neighborhood $D[I_D(v^*)]$ has **at least one source** $y_0 \in A_{\mathrm{src}}(v^*) := \{y \in I_D(v^*) : I_D(y) \cap I_D(v^*) = \emptyset\}$ (in particular, this holds unconditionally whenever $D[I_D(v^*)]$ is **acyclic** — allowing up to $\binom{|I_D|}{2}$ transitive triangles / a complete transitive tournament $TT_d$ inside $I_D(v^*)$! — OR whenever $D \in \mathrm{QFree}(q)$ and $|I_D(v^*)| \le q$). Then at $v^*$:*
- *In case (1) (weighted-Eulerian), the **entire fixed-$P^*$ Snell hierarchy closes even at Rényi-$\infty$**:*
  $$\bigl|B_2^-(v^*)\bigr|_w \;\ge\; \mathcal{E}_1^{\mathrm{Snell}}(v^*; P^*) \;\ge\; \mathcal{E}_2^{\mathrm{Snell}}(v^*; P^*) \;\ge\; \mathcal{E}_\infty^{\mathrm{Snell}}(v^*; P^*) \;\ge\; 2\, d_w^+(v^*).$$
- *In case (2) (weighted-in-regular), the **entire $Q_{\mathrm{unif}}$-Snell hierarchy closes even at Rényi-$\infty$**:*
  $$\bigl|B_2^-(v^*)\bigr|_w \;\ge\; \mathcal{E}_\infty^{\mathrm{Snell}}(v^*; Q_{\mathrm{unif}}) \;\ge\; 2 c \;\ge\; 2\, d_w^+(v^*).$$

*Proof (4 lines).*
- **Case (1):** Since $d_w^+ = d_w^-$, $\pi_u = w_u / w(V)$ is stationary for $P$, so $P^*(y, x) = \frac{w_x}{d_w^+(x)}\mathbf{1}_{x \to y}$. Set $d_* := d_w^+(v^*) = d_w^-(v^*) = \min_u d_w^+(u)$. Define the causal stopping policy at $v^*$ by $s_y := \frac{w_y}{2 d_*}$ for all $y \in I_D(v^*)$ ($\sum s_y = \frac{1}{2}$) and $a_{y_0} := \frac{1}{2}$ (with $a_y = 0$ for $y \ne y_0$). Because $y_0 \in A_{\mathrm{src}}(v^*)$, $\operatorname{supp}(s) = I_D(v^*)$ and $\operatorname{supp}(P^*(y_0, \cdot)) = I_D(y_0)$ are **100% disjoint**, with $\frac{\nu(y)}{w_y} = \frac{1}{2 d_*}$ on $I_D(v^*)$ and $\frac{\nu(x)}{w_x} = \frac{1}{2 d_w^+(x)} \le \frac{1}{2 d_*}$ on $I_D(y_0)$. Hence $\mathcal{E}_\infty^{\mathrm{Snell}}(v^*; P^*) = (\max_u \frac{\nu(u)}{w_u})^{-1} \ge 2 d_* = 2 d_w^+(v^*)$.
- **Case (2):** Double-counting gives $\sum_u w_u d_w^+(u) = \sum_v w_v d_w^-(v) = c\, w(V)$, so $d_w^+(v^*) \le c$. Setting $s_y := \frac{w_y}{2c}$ on $I_D(v^*)$ and $a_{y_0} := \frac{1}{2}$ under $Q_{\mathrm{unif}}(y, x) = \frac{w_x}{c}\mathbf{1}_{x \to y}$ gives $\frac{\nu(u)}{w_u} = \frac{1}{2c}$ on $I_D(v^*) \sqcup I_D(y_0)$, so $\mathcal{E}_\infty^{\mathrm{Snell}}(v^*; Q_{\mathrm{unif}}) = 2c \ge 2 d_w^+(v^*)$. $\square$

---

### Theorem 5B `[PROVED — LEAN-READY]` (4-Line Weighted-Out-Regular `TT-Free` `(SNELL-2)` Closure & $\phi_{\max}$ Source-Maximizer Closure)

*Let $(D, w)$ be ANY finite strongly connected **weighted-out-regular** digraph ($d_w^+(u) = d > 0$ for all $u \in V$, arbitrarily non-Eulerian, arbitrary $w > 0$). Define the stationary density $\phi_u := \pi_u / w_u$, pick $v^* \in \arg\max_{u \in V} \phi_u$, normalize $p_u := \phi_u / \phi_{v^*} \in (0, 1]$, and set $L := d_w^-(v^*) \ge d$. Then:*
1. ***Universal Weighted-Out-Regular `TT-Free` Fixed-$P^*$ `(SNELL-2)` Closure (4 lines):*** *If $D[I_D(v^*)]$ is edgeless (in particular, on **every** weighted-out-regular `TT-free` digraph), letting $M := \max_{y \in I_D(v^*)} p_y \in (0, 1]$,*
   $$\mathcal{E}_2^{\mathrm{Snell}}(v^*; P^*) \;\ge\; L + d\, M \;\ge\; \frac{d}{M} + d\, M \;\ge\; 2 d.$$
2. ***Source-Maximizer Transitive-Triangle Closure:*** *For ANY weighted-out-regular digraph WITH arbitrary transitive triangles and nonempty source set $A_{\mathrm{src}}(v^*) \subseteq I_D(v^*)$,*
   $$\mathcal{E}_2^{\mathrm{Snell}}(v^*; P^*) \;\ge\; L + d \max_{y \in A_{\mathrm{src}}(v^*)} p_y.$$
   *(Verified in `verify_s6_snell_qfree3.py` Section 4B to unconditionally close `C_7^{1,2}` at exact `1.0000`, `L_{3,2}` at `1.1000`, `L_{3,4}` at `1.1488`, `Greedy-Cap-TT(3,1,6)` at `1.1327`, and `Greedy-Cap-TT(3,2,4)` at `1.0625`!)*
3. ***Unconditional Oriented Flux-TT Floor (Even With Cycles in $I_D(v^*)$!):*** *Defining the internal TT-flux fraction $\rho_{\mathrm{TT}}^{\mathrm{flux}}(v^*) := \frac{2}{d^2}\sum_{x \to y \text{ in } I_D(v^*)} (w_x p_x)(w_y p_y) \in [0, 1)$,*
   $$\bigl|B_2^-(v^*)\bigr|_w \;\ge\; L + \frac{d^2}{L} - \frac{1}{2}\rho_{\mathrm{TT}}^{\mathrm{flux}}(v^*)\, d \;\ge\; \left(2 - \frac{1}{2}\rho_{\mathrm{TT}}^{\mathrm{flux}}(v^*)\right) d \;\ge\; \frac{3}{2} d.$$

*Proof (4 lines each).*
Since $d_w^+ \equiv d$, stationarity reads $d\, p_y = \sum_{x \to y} w_x p_x$ for all $y \in V$, and $P^*(y, x) = \frac{w_x p_x}{d\, p_y}\mathbf{1}_{x \to y}$. Because $p_x \le 1$, for EVERY $y \in V$:
$$e^{-H_2^{(w)}}\bigl(P^*(y, \cdot)\bigr) \;=\; \frac{1}{d^2 p_y^2} \sum_{x \to y} w_x p_x^2 \;\le\; \frac{1}{d^2 p_y^2}\sum_{x \to y} w_x p_x \;=\; \frac{1}{d\, p_y} \quad\Longrightarrow\quad e^{H_2^{(w)}}\bigl(P^*(y, \cdot)\bigr) \;\ge\; d\, p_y.$$
- For (1)–(2): for any $y_0 \in A_{\mathrm{src}}(v^*)$, $I_D(v^*)$ and $\operatorname{supp}(P^*(y_0, \cdot)) = I_D(y_0)$ are disjoint, so mixing uniform stop $s_y \propto w_y$ on $I_D(v^*)$ with continuation $a_{y_0}$ in proportion $L : e^{H_2^{(w)}}(P^*(y_0, \cdot))$ yields $\mathcal{E}_2^{\mathrm{Snell}}(v^*; P^*) \ge L + e^{H_2^{(w)}}(P^*(y_0, \cdot)) \ge L + d\, p_{y_0}$. When $D[I_D(v^*)]$ is edgeless, $A_{\mathrm{src}}(v^*) = I_D(v^*)$ and $d = \sum_{y \in I_D(v^*)} w_y p_y \le M L \implies L \ge d/M$, giving $L + dM \ge d/M + dM \ge 2d$.
- For (3): for every $y \in I_D(v^*)$, $w(B_2^-(v^*) \setminus I_D(v^*)) \ge w(I_D(y) \setminus I_D(v^*)) \ge \sum_{x \in I_D(y) \setminus I_D(v^*)} w_x p_x = d\, p_y - \sum_{x \in I_D(y) \cap I_D(v^*)} w_x p_x$. Averaging with weights $\frac{w_y p_y}{d}$ over $y \in I_D(v^*)$ and applying Cauchy–Schwarz ($\sum w_y p_y^2 \ge d^2 / L$) gives $w(B_2^-(v^*) \setminus I_D(v^*)) \ge \frac{d^2}{L} - \frac{1}{2}\rho_{\mathrm{TT}}^{\mathrm{flux}}(v^*)\, d$; adding $L$ and using $L + d^2/L \ge 2d$ finishes (3). $\square$

---

### Theorem 5C `[PROVED — LEAN-READY, ZERO CALCULUS]` (6-Line $(1 + \log 2)$ Acyclic-$I_D$ Theorem on Arbitrarily Irregular Weighted `QFree(3)` Digraphs with Full $TT_r$ Transitive Triangles)

*Let $(D = (V, A), w)$ be **ANY** finite strongly connected weighted digraph ($w \in \mathbb{R}_{>0}^V$, arbitrarily irregular, non-Eulerian, arbitrary degree, with **arbitrary transitive triangles up to full $TT_r$**), and set $d := \delta_w^+(D) = \min_{u \in V} d_w^+(u) > 0$. Define the flux potential $\psi_u := \frac{\pi_u}{w_u d_w^+(u)} > 0$ and pick $v^* \in \arg\max_{u \in V} \psi_u$ ($D_0 := d_w^+(v^*) \ge d$). Whenever the induced subdigraph $D[I_D(v^*)]$ is **acyclic** (e.g., no $C_4$ inside $I_D(v^*)$ on `QFree(3)`!):*
$$\bigl|B_2^-(v^*)\bigr|_w \;\ge\; (1 + \log 2)\, \delta_w^+(D) \;+\; \bigl(d_w^+(v^*) - \delta_w^+(D)\bigr).$$
*Consequently, on **every** such `QFree(3)` digraph (arbitrarily irregular and non-Eulerian):*
$$\bigl|V(D)\bigr|_w \;\ge\; w_{v^*} \;+\; (2 + \log 2)\,\delta_w^+(D) \;+\; 2\bigl(d_w^+(v^*) - \delta_w^+(D)\bigr) \;>\; w_{v^*} \;+\; 2.693147\,\delta_w^+(D).$$

*Proof (6 lines, elementary finite sums — zero calculus, only $\log(1 + x) \le x$!).*
Normalize $q_u := \psi_u / \psi_{v^*} \in (0, 1]$ ($q_{v^*} = 1$). Stationarity of $\pi$ reads $d_w^+(y)\, q_y = \sum_{x \to y} w_x q_x$ for every $y \in V$. Let $I_D(v^*) = \{y_1, \dots, y_r\}$ be a **topological ordering** of the DAG $D[I_D(v^*)]$ ($y_i \to y_j \implies i < j$), write $w_i := w_{y_i}$, $q_i := q_{y_i}$, $L := \sum_{i=1}^r w_i$, $S_k := \sum_{i=1}^k w_i q_i$ ($S_0 = 0$, $S_r = D_0 \ge d$), $s := w(B_2^-(v^*) \setminus I_D(v^*))$, and $\gamma := s / d \ge 0$.
1. If $\gamma \ge 1$, then $L \ge S_r = D_0$ and $s \ge d$, so $|B_2^-(v^*)|_w = L + s \ge D_0 + d = 2d + (D_0 - d) > (1 + \log 2) d + (D_0 - d)$ (full `LiteralCH3` $w_{v^*} + 3d$ on `QFree(3)`!).
2. Assume $0 \le \gamma < 1$. For every $j \in \{1, \dots, r\}$, every in-neighbor of $y_j$ inside $I_D(v^*)$ precedes $j$ in the topological order, so using $q_x \le 1$ and $d_w^+(y_j) \ge d$:
   $$d\, q_j - S_{j-1} \;\le\; d_w^+(y_j)\, q_j - \sum_{i < j} w_i q_i \;\le\; \sum_{x \in I_D(y_j) \setminus I_D(v^*)} w_x q_x \;\le\; w\bigl(I_D(y_j) \setminus I_D(v^*)\bigr) \;\le\; s \;=\; \gamma d,$$
   hence $q_j \le \min(1,\, \gamma + S_{j-1}/d)$ (in particular $\gamma \ge q_1 > 0$).
3. Define $F : [0, \infty) \to \mathbb{R}$ by $F(t) := \log(\gamma + t)$ on $[0, 1 - \gamma]$ and $F(t) := t - (1 - \gamma)$ on $[1 - \gamma, \infty)$. Then $F$ is $C^1$ and **concave** with $F'(t) = \frac{1}{\min(1,\, \gamma + t)}$ (elementary check: $F(b) - F(a) \le F'(a)(b - a)$ follows directly from $\log(1 + x) \le x$!).
4. Setting $t_j := S_j / d$ (so $t_0 = 0$, $t_r = D_0 / d \ge 1$, and $t_j - t_{j-1} = \frac{w_j q_j}{d}$), concavity of $F$ gives for every $j \in \{1, \dots, r\}$:
   $$F(t_j) - F(t_{j-1}) \;\le\; \frac{t_j - t_{j-1}}{\min(1,\, \gamma + t_{j-1})} \;=\; \frac{w_j q_j / d}{\min(1,\, \gamma + S_{j-1}/d)} \;\le\; \frac{w_j}{d}.$$
5. Telescoping over $j = 1, \dots, r$ yields $\frac{L}{d} \ge F(D_0/d) - F(0) = \bigl(\frac{D_0}{d} - 1 + \gamma\bigr) + \log\frac{1}{\gamma}$.
6. Adding $\gamma = s / d$ and minimizing $2\gamma + \log\frac{1}{\gamma} \ge 1 + \log 2$ (equality at $\gamma = \frac{1}{2}$, via $\log(2\gamma) \le 2\gamma - 1$) proves:
   $$\frac{|B_2^-(v^*)|_w}{d} \;=\; \frac{L}{d} + \gamma \;\ge\; \left(\frac{D_0}{d} - 1\right) + 2\gamma + \log\frac{1}{\gamma} \;\ge\; (1 + \log 2) + \left(\frac{D_0}{d} - 1\right).$$
On `QFree(3)`, Theorem 1 adds $w_{v^*} + D_0$, giving $|V(D)|_w \ge w_{v^*} + (2 + \log 2) d + 2(D_0 - d)$. *(Beats both the $\frac{3}{2} d$ oriented floor and the Golden Ratio $\frac{1+\sqrt{5}}{2} d \approx 1.618 d$ in 6 elementary lines!)* $\square$

---

### Theorem 5D `[PROVED — LEAN-READY]` (5-Line Exact Substitution Additivity & Multiscale Beyond-`TT-Free` Closure for Uniform-Time Shannon `(2.1)` & All-$k$ `PB(k)`)

*Let $k \ge 2$, let $H \in \mathrm{QFree}(k)$ be a finite nonempty outer digraph on $\{0, \dots, m - 1\}$, and let $G_0, \dots, G_{m-1}$ be arbitrary finite nonempty inner digraphs. Form the heterogeneous lexicographic substitution $D := H[G_0, \dots, G_{m-1}]$ with arbitrary positive vertex weights $w \in \mathbb{R}_{>0}^{V(D)}$, and define block weights $W_a := \sum_{u \in V(G_a)} w_u$.*

1. **Exact Disjoint-Support Entropy Additivity:** For any two probability distributions $\nu_1, \nu_2$ with **disjoint supports** and exponential weighted entropies $A := e^{H_\alpha^{(w)}(\nu_1)}, B := e^{H_\alpha^{(w)}(\nu_2)}$ ($\alpha \in \{1, 2\}$), mixing $\nu := \frac{A}{A+B}\nu_1 + \frac{B}{A+B}\nu_2$ satisfies the exact identity
   $$e^{H_\alpha^{(w)}(\nu)} \;=\; A + B \qquad (\alpha \in \{1, 2\}).$$
2. **Heterogeneous Substitution Closure for Shannon `(2.1)`, Fixed-$\theta$ Rényi-2 `(2.1)`, & `PB(k)`:**
   Suppose $(H, W)$ satisfies weighted uniform-time Shannon `(2.1)` (resp. weighted `PB(k)`, resp. fixed-$\theta$ Rényi-2 `(2.1)` with a shared $\theta \in \Delta_k$), and EVERY inner module $(G_a, w|_{V_a})$ either (i) is a **DAG** (so it has a sink $v^*$ with $d_{G_a, w}^+(v^*) = 0$) OR (ii) satisfies the same inequality. Then $D = H[G_0, \dots, G_{m-1}]$ ALSO satisfies weighted uniform-time Shannon `(2.1)` (resp. weighted `PB(k)`, resp. fixed-$\theta$ Rényi-2)!
3. **Massive Unconditional Beyond-`TT-Free` Corollaries (ALL-$n$, ALL-$d$, Arbitrary $w > 0$):**
   - **All Weighted `TT-Free`-Outer DAG-Substitutions $H[D_0, \dots, D_{m-1}]$:** Combining Part (2) with `V60` Theorem 4A proves **both weighted Shannon `(2.1)` and weighted `PB(k)`** (and **Unrestricted `LiteralCH3`** whenever $H \in \mathrm{QFree}(3)$!) for every weighted substitution of **arbitrary heterogeneous DAGs** $D_a$ (including complete transitive tournaments $TT_{r_a}$ with $\Theta(n^3)$ transitive triangles!) into ANY $k$-shortcut-free / `TT-free` outer digraph $H$ (closing ALL $C_h[TT_{r_0}, \dots, TT_{r_{h-1}}]$ for $h \ge 3$, $G_2[TT_{r_0}, \dots, TT_{r_4}]$, and all 4-partite cyclic transitive-tournament cascades)!
   - **All Arbitrary-Depth Multiscale `QFree(3)` Substitution Towers:** Every iterated substitution tower generated by `TT-free` digraphs, DAGs, vertex-transitive `QFree(3)` digraphs, and any Shannon-`(2.1)` base satisfies weighted Shannon `(2.1)`, `PB(2)`, and `LiteralCH3` — **unconditionally closing every single fixed-$P^*$ and equivariant-global-$Q$ `(SNELL-2)` killer** ($C_4[C_4]$, $C_4[C_7^{1,2}]$, $C_7^{1,2}[C_4]$, $C_7^{1,2}[C_7^{1,2}]$, $C_{10}^{1,2,3}[C_7^{1,2}]$) at exact `1.000000`!

*Proof (5 lines).*
Pick $a^* \in V(H)$ witnessing $(H, W)$ (so $\exists \gamma_H \in \Delta(\mathcal{H}_{k, H}^-(a^*))$ with $B := e^{H_1^{(W)}(\nu_{\gamma_H, a^*})} \ge k\, d_{H, W}^+(a^*)$). Pick $v^* \in V(G_{a^*})$ to be either a sink of $G_{a^*}$ (when $G_{a^*}$ is a DAG, $d_{G_{a^*}, w}^+(v^*) = 0$) or the Shannon-`(2.1)` witness of $(G_{a^*}, w|_{V_{a^*}})$ (with $\gamma_{\mathrm{in}} \in \Delta(\mathcal{H}_{k, G_{a^*}}^-(v^*))$ and $A := e^{H_1^{(w)}(\nu_{\gamma_{\mathrm{in}}, v^*})} \ge k\, d_{G_{a^*}, w}^+(v^*)$).
1. Lift $\gamma_H$ to $\gamma_{\mathrm{out}} \in \Delta(\mathcal{H}_{k, D}^-(v^*))$ by splitting each block $k$-walk $(c_0 \to \dots \to c_{k-1} \to a^*)$ proportionally to $\prod_{t=0}^{k-1} \frac{w_{u_t}}{W_{c_t}}$ over $V(G_{c_0}) \times \dots \times V(G_{c_{k-1}})$; its marginal satisfies $\nu_{\mathrm{out}}(u) = \nu_{\gamma_H, a^*}(c) \frac{w_u}{W_c}$ on $V(G_c)$, preserving exact entropy $e^{H_1^{(w)}(\nu_{\mathrm{out}})} = e^{H_1^{(W)}(\nu_{\gamma_H, a^*})} = B$.
2. Because $H \in \mathrm{QFree}(k)$, $a^* \notin B_{k, H}^-(a^*)$, so $\operatorname{supp}(\nu_{\mathrm{in}}) \subseteq V(G_{a^*})$ and $\operatorname{supp}(\nu_{\mathrm{out}}) \subseteq \bigsqcup_{c \in B_{k, H}^-(a^*)} V(G_c)$ are **100% disjoint**.
3. If $G_{a^*}$ is a DAG, take $\gamma_D := \gamma_{\mathrm{out}}$ directly ($B \ge k\, d_{H, W}^+(a^*) = k\, d_{D, w}^+(v^*)$). Otherwise set $\gamma_D := \frac{A}{A+B}\gamma_{\mathrm{in}} + \frac{B}{A+B}\gamma_{\mathrm{out}} \in \Delta(\mathcal{H}_{k, D}^-(v^*))$. By Part (1) ($H_1^{(w)}(\lambda\nu_1 + (1-\lambda)\nu_2) = h_2(\lambda) + \lambda\log A + (1-\lambda)\log B = \log(A + B)$ at $\lambda = \frac{A}{A+B}$):
   $$e^{H_1^{(w)}(\nu_{\gamma_D, v^*})} \;=\; A + B \;\ge\; k\, d_{G_{a^*}, w}^+(v^*) + k\, d_{H, W}^+(a^*) \;=\; k\, d_{D, w}^+(v^*).$$
The identical argument closes weighted `PB(k)` and fixed-$\theta$ Rényi-2 (via $(\frac{\lambda^2}{A} + \frac{(1-\lambda)^2}{B})^{-1} = A + B$). $\square$

---

## Section 6: Strategic Diagnosis, Lean Formalization Roadmap, & Replay Command

### 6.1 Exact Surviving Frontier for Unrestricted `LiteralCH3` & Irregular `PB(k)`

Our Day-1 kills and proofs sharply separate the viable vs. refuted routes for Frontier II (`LiteralCH3`) and Irregular `PB(k)`:
- **Closed / Refuted Dead Ends (Log to Ledger):**
  1. **Pure-$P^*$ causal stopping (`q_1 = P^*`)** — refuted on 7v `QFree(3)` $C_7^{1,2}$ ($\frac{35}{36}$ Rényi-2, `0.9854` Shannon).
  2. **All-$k \ge 3$ fixed-$P^*$ depth-$k$ Snell DP `(SNELL-k)`** — refuted for ALL $k \ge 3, d \ge 2$ on $C_{kd+1}^{1..d}$ ($\le kd - \frac{d^2}{5d^2+6d+4}$, exact `53/54` on $C_7^{1,2}$ at $k=3$) and on `D59` $k=6$ (`0.9571`) and `D54` $k=7$ (`0.8841`).
  3. **Fixed-$P^*$ `(SNELL-2)` on general multiscale `QFree(3)` (and `QFree(2)`)** — refuted on 16v `QFree(3)` $C_4[C_4]$ ($\frac{403}{405}$ Rényi-2, `0.9974` Shannon) and 9v `QFree(2)` $C_3[C_3]$ ($\frac{293}{296}$ Rényi-2, `0.9947` Shannon).
  4. **$\mathrm{Aut}$-invariant global-$Q$ `(SNELL-2)` on `QFree(3)`** — refuted for ALL $\alpha \in (0, \infty]$ on 28v `QFree(3)` $C_4[C_7^{1,2}]$ and ALL $C_4[C_{3d_1+1}^{1..d_1}]$ ($d_1 \ge 2$).
- **Sharp Surviving Open Targets (`0` Violations Across All Tests):**
  1. **Irregular Uniform-Time Shannon `(2.1)` at $k = 2$ (and $k \in \{3, 4, 5\}$):** Survives 100% of extreme-pinch `QFree(3)` tests AND is now **proved closed under arbitrary heterogeneous substitutions** (Theorem 5D) — reducing Unrestricted `LiteralCH3` strictly to **prime, non-`TT-free` `QFree(3)` digraphs**!
  2. **Adaptive-$\theta$ Rényi-2 `(2.1-θ)` for all $k \ge 2$:** Survives 100% of all tests ($k = 2..16$, `C_4[C_4]`, `C_4[C_7^{1,2}]`, `D59`, `D54`, `D42`, `10^6:1` pinches).
  3. **Fixed-$P^*$ `(SNELL-2)` scoped to `TT-free` & acyclic-$I_D$ `QFree(3)` digraphs:** `0` violations across all `TT-free` SA and all acyclic-$I_D$ `QFree(3)` templates (`10^6:1` pinches), already proved unconditionally for weighted-Eulerian source-admitting (Thm 5A) and weighted-out-regular `TT-free` + source-maximizer families (Thm 5B).

### 6.2 Recommended Lean Formalization Modules (Zero-`sorry`, Pure Elementary Finite Sums)
1. **`LeanCH/DATG/SnellStoppingDuality.lean`** — Theorem 1 (`qfree3_pb2_implies_literalCH3`, 4 lines), Theorem 2A–2C (all-$k$ exact Snell-envelope Rényi-$\alpha$ stopping duality + Subtree-BFS equivalence), Theorem 3 (exact 6-term Wald–Shannon identity + TT-confusion annihilation), and Theorem 4A–4C (exact closed-form refutations on $C_{kd+1}^{1..d}$, $C_4[C_4]$, $C_3[C_3]$, and $C_4[C_7^{1,2}]$).
2. **`LeanCH/DATG/BeyondTTFreeQFree3.lean`** — Theorem 5A (4-line weighted-Eulerian & in-regular source-in-$I_D(v^*)$ full-hierarchy closure), Theorem 5B (4-line weighted-out-regular `TT-free` & $\phi_{\max}$ source-maximizer closure), Theorem 5C (6-line zero-calculus $(1 + \log 2)$ / $(2 + \log 2)$ acyclic-$I_D$ theorem via $\log(1+x) \le x$), and Theorem 5D (5-line exact substitution additivity for Shannon `(2.1)` & all-$k$ `PB(k)`).

### 6.3 Deterministic Verification Replay
```powershell
python -u -B -W error c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\wave13_s6_snell_stopping_qfree3_ch3\verify_s6_snell_qfree3.py
```
Expected result: `ALL VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS, ~46s).`
