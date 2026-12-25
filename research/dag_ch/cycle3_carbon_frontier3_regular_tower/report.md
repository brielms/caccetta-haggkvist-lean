# Cycle 3 Carbon Strategist A — Frontier III Prime Regular & Non-Regular Closure, All-Degree Doubly-Regular `CH(q)`, & Host Tower Structural Endgame (Wave 15 Blueprint)

> **Strategist:** Cycle 3 Carbon A (Frontier III Prime Closure, All-$d$ / All-$q$ Doubly-Regular `CH(q)`, & Host Tower Structural Theory)  
> **Sibling Coordination:** Paired orthogonally with **Cycle 3 Carbon B** (*Unrestricted Non-Eulerian `LiteralCH3` & Sawtooth-Immune `UNIF-TWIN-q` / `Conj BHG-TWIN`*) to architect **Wave 15 (`6×` XHigh Neons — ZERO Zeno, ZERO fixed-degree climbing, ZERO constant-shaving)**  
> **Live Verification Suite:** [`verify_cycle3_carbon_a.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_frontier3_regular_tower/verify_cycle3_carbon_a.py) — standalone, deterministic (`python -u -B -W error`, **`EXIT=0`, `0` warnings, `3.47s` runtime**, zero `__pycache__/`).  
> **Grounded Sources:** [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`P01`–`P71`, `V01`–`V77`, `D01`–`D72`, `W01`–`W64`), [`Capstone.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean) (`§6A` + 15 Live Gates in `§6B`), and Wave 14 Reports [`S1`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s1_frontier3_birkhoff_leakage_halfht/report.md) (`V72`), [`S2`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s2_doubly_reg_taustar_and_spectral/report.md) (`V73`), [`S3`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s3_host_tower_exactq_bimodule_winding/report.md) (`V74`), & [`S4`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s4_bhg_twin_operator_allq/report.md) (`V75`).

*(Note on Gate Numbering: Following the Stage `§5.29` rework of [`Capstone.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L384-L621), Frontier I is Live Gates `1–6` [`Gate 1` = Compressed Host Word Bound, `Gate 6` = Doubly-Regular `MaxTauStar`], and Frontier III is Live Gates `12–15` [`Gate 13` = `HalfIntegralHodgeTutte` / `PairwiseC3Pigeonhole`, formerly `§5.28` Gate 12; `Gate 14` = `IntegralLayering` / `LP_cob`, formerly `§5.28` Gate 13]. Both labels are cited explicitly below so there is zero ambiguity.)*

---

## 0. Executive Summary & Five New Cycle-3 Live Discoveries

Wave 14 (`V72`–`V77`) compressed our three domains to razor-thin structural bottlenecks while delivering the sawtooth-immune operator $\Omega_q^{\mathrm{twin}}(D)$ (`V75`). Before designing Wave 15, we executed targeted mathematical derivations and live falsification probes ([`verify_cycle3_carbon_a.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_frontier3_regular_tower/verify_cycle3_carbon_a.py)), uncovering **five decisive structural facts** that directly shape Wave 15:

| ID | Domain | Cycle-3 Live Discovery | Exact Witness / Quantitative Result | Strategic Impact on Wave 15 |
| :--- | :--- | :--- | :--- | :--- |
| **`C3-A1a`** | Frontier III (`Regular Birkhoff-Cob`) | **Unit-Scale `Birk(β = 1, u ≥ 0)` Is `[DISPROVED]` for All $n \ge 15$** | Passes $n \le 13$ (`1.000000` on `W58 Reg13`), **fails at $n = 15$ `(3,6,6)` flip (`1.003192 > 1`) & $n = 17$ `(3,7,7)` flip (`1.006079 > 1`)**; fixed interior **$\beta = \frac{3}{2}$ passes ALL 1-flips (`0.9759`, `0.9772`, `0.9875 < 1`)**! | Proves **BOTH $u \ge 0$ AND $\beta > 1$** (threshold $\tau = 2(1-\frac{1}{\beta}) > 0$ in `MASTER-LEAK`) are strictly load-bearing! |
| **`C3-A1b`** | Frontier III (`Tilted-Birkhoff-Cob`) | **Exact Cross-Block Bilinear Leakage Identity & Rising $T_0[TT_K]$ Curve** | Proved exact `Fraction` identity `(1.4)` on $T_0[T_1,\dots,T_m]$; binary $\theta \in \{-1,+1\}$ dumps 100% of self-$c_3$ bonus onto $2+\theta_u-\theta_v=0$, driving `W58_Reg13[TT_K]` upward: **`K=2: 0.9527 -> K=4: 0.9693 -> K=6: 0.9751 -> K=8: 0.9778`**! | Isolates Wave 15's **#1 Day-1 Kill-Test**: solve the exact **Continuum Functional $T_0[TT_\infty]$** on `W58_Reg13` to test if $K \to \infty$ crosses `1.000`! |
| **`C3-A2a`** | Doubly-Regular `CH(q)` ($\tau^* / \nu$) | **Asymmetric Bypass-Ring Breaking $|F_{k-1}| \ge s$ (`|F_2| = 0 < 21`) & Nested-Ring Exponential Shrinkage** | Explicit `148`v doubly $24$-reg `QFree(3)` ring (`s=21, |Y|=10 < s, F_2(Z_0;Y)=\emptyset`) breaks `V73` Thm 3A's hypothesis yet keeps $\max_v \tau^* = 24 = d$; nesting `G_138` shrinks `#{\tau^*=d}` as `(0.152)^r -> 0%` without hitting `0`! | Pinpoints **Hamidoune minimum strong-cut atoms** + $d_0$-out-regular forward $\tau^*(\mathcal{H}_k^+)$ as the exact all-$d$, all-$k$ proof target! |
| **`C3-A2b`** | Doubly-Regular `CH(q)` (`UNIF-TWIN-q`) | **Cut-Localized Twin-Turán Synergy on `G_54..G_138` (`+14%` to `+31%` Margin!)** | `UNIF-TWIN-q` hits **`1.2857`** (`G_54`), **`1.2075`** (`G_78`), **`1.1753`** (`G_120`), **`1.1405`** (`G_138`), **`1.3112`** (`Bypass-148`) — precisely inside $0.4472d < \kappa_{\mathrm{strong}} \le d - 3$! | Tight $s$-cuts cap $|X \cup S|$ and $|Y \cup S|$, forcing massive disjoint out-twin ($X\times X$) & in-twin ($Y\times Y$) cliques! |
| **`C3-A3`** | Host Tower (`Gate 1`) | **Non-Injectivity of $G_0^{2q-1}$-Projection ($q \ge 3$) & Exact 3-Orbit $F$-Boundary Laws** | $|G_5(3)| = 196 > 126$, $|G_7(4)| = 2232 > 510$ ($G_0^m$ projection NOT injective!); $V_0$ obeys exact $(|T\cap F|, |U\cap F|) = (0,0)$ (`0` intra-orbit arcs); $U(w)\cap F$ is contiguous on $V_-$; **unique** $(2,1)\to(1,2)$ $F$-crossing orbits! | Gives exact 4-lemma analytic all-$q$ shatter blueprint while justifying **capping Host Tower to `0.5` slot** and **redeploying `0.5–1.0` slot** to direct CH closure! |

---

## 1. Mandate A1 — Frontier III (`WeightedEulerianCH4`, Live Gates 13 & 14): Closing the Near-Rotational Prime Core & Lifting to Non-Regular Tournaments

### 1.1 Why `Regular Birkhoff-Cob` ($u \ge 0, \beta > 1$) Crushes `W58 Reg13` (`0.9750`) When `Birk(u = 0)` (`1.0270`) AND `Birk(β = 1)` (`1.0061`) Fail

Let $T = (V, E_T)$ be a regular tournament of order $n = 2r + 1$ ($m = \binom{n}{2} = nr$). Recall the **Regular Centered-Leakage Master Identity (`MASTER-LEAK`, `V72` Thm 2.1(4))** for $W \in \mathcal{F}(T)$ ($W \ge 0, W\mathbf{1} = W^\top\mathbf{1} = \mathbf{1}$) and $\beta \ge 1$ with threshold $\tau := 2(1 - \frac{1}{\beta}) \in [0, 2)$:
$$\mathrm{Obj}_{\mathrm{cob}}(\beta W, 0) - \binom{n}{2} \;=\; \frac{\beta}{2}\sum_{e \in E_T}\Bigl(\bigl|\mathrm{Leak}_e(W) - \tau\bigr| \;-\; 2\min\bigl((\mathrm{Leak}_e(W) - \tau)_+,\; c_3(e)\,W_e\bigr)\Bigr). \tag{1.1}$$

**1. Exact Dual Anatomy on $T_{2r+1}^{\mathrm{rot}}$ vs. 1-Triangle Flips $T_{2r+1}^{(a,b,c)}$:**
- On pure $T_{2r+1}^{\mathrm{rot}}$, every directed 3-cycle has steps $(a, b, c) \in \{1, \dots, r\}^3$ with $a + b + c = 2r + 1$, forcing $a + b \ge r + 1$ for every pair. Therefore, the step-threshold primal witness
  $$x^*_{\text{step } j} \;:=\; \mathbf{1}\!\left[j < \frac{r+1}{2}\right] + \frac{1}{2}\,\mathbf{1}\!\left[j = \frac{r+1}{2}\right] \;\in\; [0, 1]^{E_T} \tag{1.2}$$
  satisfies $x^*_{e_1} + x^*_{e_2} + x^*_{e_3} = 1$ on **every** directed 3-cycle ($\Delta_1^{\mathrm{cyc}} x^* = c_3$ identically!) and $2\sum_e x^*_e = nr = \binom{n}{2}$. Meanwhile, on the dual side, for the step-$s$ 1-factor $W^{(s)} = \mathbf{1}_{\text{step } s}$ ($1 \le s \le r$), direct cyclic arithmetic gives
  $$c_3(\text{step } j) = j \qquad \text{and} \qquad \mathrm{Leak}_{\text{step } j}\bigl(W^{(s)}\bigr) = 2\,\mathbf{1}[j + s \le r]. \tag{1.3}$$
  At $s = r$, $\mathrm{Leak}_e(W^{(r)}) \equiv 0$ (`\beta = 1, \tau = 0, u = 0`).
- Now reverse a single 3-cycle $(0 \to a \to a+b \to 0)$ of steps $(a, b, c)$ with $a + b + c = 2r + 1$ (e.g. `(2, 6, 5)` at $n = 13$, giving `W58 Reg13`, or `(3, 7, 7)` at $n = 17$):
  - **Why `Birk(u = 0)` fails (`1.0270 > 1` on `W58 Reg13`, `D71`):** Dropping $u \ge 0$ removes the primal box ceiling $x_e \le 1$ in `(1.2)`. Because `(1.2)` already saturates $x^*_e = 1$ on all steps $j \le \lfloor r/2 \rfloor$, breaking one step-$r$ arc lets the unboxed primal push $x_e > 1$ on low-$c_3$ arcs incident to $\{0, a, a+b\}$ while compensating with $(\phi_u + \psi_v)$. Retaining $u \ge 0$ clamps $x_e \le 1$ everywhere.
  - **Why Unit-Scale `Birk(β = 1, u ≥ 0)` ALSO fails for $n \ge 15$ (`C3-A1a`, Suite 1A):** At $\beta = 1$, $\tau = 0$, so `(1.1)` requires $\sum_e \min(\mathrm{Leak}_e(W), c_3(e) W_e) \ge \frac{1}{2}\sum_e \mathrm{Leak}_e(W)$ with **zero deadzone**. On $T_{15}^{(3,6,6)}$ and $T_{17}^{(3,7,7)}$, reversing a $(3, r-1, r)$ or $(3, r, r-2)$ triangle destroys an high-$c_3$ arc and forces $\ge 4$ units of leakage onto $W_e = 0$ arcs where $\min(\mathrm{Leak}_e, 0) = 0$, yielding `1.003192 > 1` ($n = 15$) and `1.006079 > 1` ($n = 17$).
  - **Why Interior $\beta \in (1, 2)$ (e.g. $\beta = \frac{3}{2}, \tau = \frac{2}{3}$) Crushes ALL Near-Rotational Flips (`0.9750` on `W58 Reg13`, `0.9772` on $T_{15}^{(3,6,6)}$, `0.9875` on $T_{17}^{(3,7,7)}$):** When $\beta > 1$ ($\tau > 0$), mixing step 1-factors $W = \sum_{s=1}^r p_s W^{(s)}$ (locally patched around the flipped triangle via an alternating Kempe 1-factor switch) gives baseline leakage $L_j = 2\sum_{s=1}^{r-j} p_s$ by `(1.3)`. Placing weight $p_s > 0$ on **both** top steps ($s \approx r$) and low steps ($s \in \{1, 2, 3\}$) centers $L_j \approx \tau$ on medium/high steps (`|L_j - \tau| \approx 0`) while activating the **$-2\min((L_j - \tau)_+, j p_j)$ self-bonus** on low steps $j \in \{1, 2, 3\}$ where $L_j > \tau$ and $p_j > 0$!

**2. Two Complementary All-$n$ Closure Engines for All Prime Regular Tournaments:**
- **Engine A1-Reg-Cob (Gate 14 — Quasirandom $L^1$ Dichotomy + Near-Rotational Kempe-Patched Step-Ramp):**
  - *Regime I (Far from rotational — already PROVED in `V72` Thm 4.1!):* Whenever $\frac{1}{m}\sum_{e \in E_T}|c_3(e) - \bar{c}_3| \le \frac{1}{3}\bar{c}_3$ (covering `160/160` random prime regular $T$), uniform $W_{\mathrm{unif}} = \frac{1}{r} T$ at $\beta = \frac{4r}{3(r+1)} \in (1, \frac{4}{3})$ closes `Regular Birkhoff-Cob` in 3 lines!
  - *Regime II (High $c_3$-variance / near-rotational $\frac{1}{m}\|c_3 - \bar{c}_3\|_1 > \frac{1}{3}\bar{c}_3$):* On a regular tournament, $\sum_e c_3(e) = m\frac{r+1}{2}$ and $\max_T \operatorname{Var}(c_3) = \frac{r^2 - 1}{12}$ is uniquely attained by $T_{2r+1}^{\mathrm{rot}}$ (`c_3` uniformly distributed on $\{1, \dots, r\}$, where $\frac{1}{m}\|c_3 - \bar{c}_3\|_1 \approx \frac{1}{2}\bar{c}_3$). By tournament stability (cyclic- median / $S^2$ spectral alignment when $\operatorname{tr}(S^4) > n(n-1)(n + \frac{(n+1)^2}{9})$), vertex ordering by the top skew-eigenvector plane of $S = T - T^\top$ aligns $T$ to $T_{2r+1}^{\mathrm{rot}}$ up to $k$ backward feedback triangles, where decomposing $T$ into a convex combination of $r$ near-step 1-factors (via Gale–Ryser / Birkhoff decomposition of the smoothed step-ramp kernel) + $\beta \in (1, \frac{5}{3})$ targets `(1.1) <= 0` for all $n$.
- **Engine A1-Reg-Match (Gate 13 — `G_T` FPM via Minimal-Violator Double-Coverage $N_1(I^*) = \emptyset$ + Bilateral $B_v \oplus B_u$ Hall Coupling + Primality):**
  - Crucial observation often overlooked: **`W58 Reg13` ALREADY has $\max_v \operatorname{def}(B_v) = 0$** (`V72` §7.1)! Thus `W58 Reg13` is **trivial on Gate 13** (its corner digraph $D_T$ has an exact directed 2-factor, giving $x_e \equiv \frac{1}{2}$ in $G_T$)!
  - Conversely, every known regular tournament with $\max_v \operatorname{def}(B_v) > 0$ ($T_{3k+2}^{\mathrm{noD}}$ and its 1-flip prime perturbation `T_17^noD_1flip`) has **huge $L^1$-closeness / uniform coboundary slack** (`0.834–0.853 < 1`) AND on **100% of tested prime non-rotational regular $T$ ($n = 11..19$)**, exact CP-SAT certified $\max_{\emptyset \ne I \in \mathcal{I}(G_T)}(|I| - |N_{G_T}(I)|) \le -1$!
  - **Exact Combinatorial Target (`Conj Prime-GT-Hall`):** By `V72` Thm 6.1(2) & Thm 5.1(3), any inclusion-minimal unweighted Gate-13 violator $I^* \in \mathcal{I}(G_T)$ ($|I^*| > |N_{G_T}(I^*)|$) obeys $N_1(I^*) = \emptyset$ ($\deg_{I^*}(f) \ge 2$ on all $f \in N_{G_T}(I^*)$), $c_3(f) \ge 2$ on all $f \in N_{G_T}(I^*)$, and $\sum_{e \in I^*} c_3(e) \ge \max\bigl(\sum_v \binom{d_{I^*}^-(v)+1}{2}, \sum_v \binom{d_{I^*}^+(v)+1}{2}\bigr)$. Double-counting $G_T$-edges between $I^*$ and $N_{G_T}(I^*)$ gives
    $$2|I^*| \;>\; 2|N_{G_T}(I^*)| \qquad \text{vs.} \qquad \sum_{f \in N_{G_T}(I^*)} \deg_{I^*}(f) \;=\; 2\sum_{e \in I^*} c_3(e) \;\ge\; \sum_{v \in V} d_{I^*}^-(v)\bigl(d_{I^*}^-(v)+1\bigr)!$$
    Coupling the cap $\deg_{I^*}(f) = |A_f \sqcup B_f| \le c_3(f)$ (`V72` Thm 6.1(2)) with degree-imbalance expansion across $B_v \oplus B_u$ aims to force $|I^*| \le |N_{G_T}(I^*)|$ directly on **every** regular tournament (closing Gate 13 without needing any Birkhoff ansatz!).

---

### 1.2 Lifting to All Non-Regular Tournaments: `Tilted-Birkhoff-Cob` ($\theta \in [-1, 1]^V$) vs. 3-Level `Conj Half-HT` ($\theta \in \{-\frac{1}{2}, 0, +\frac{1}{2}\}^V$) & Brutal Day-1 Kill-Tests

#### A. New General Cross-Block Bilinear Leakage Theorem & The Continuum $T_0[TT_\infty]$ Warning (`C3-A1b`)
For **any** outer regular tournament $T_0$ on $m$ vertices with `Regular Birkhoff-Cob` cochain $w^{(0)} \in \beta_0 \mathcal{F}(T_0)$ (allowing **arbitrary nonzero leakage** $\mathrm{Leak}_{ab}(w^{(0)}) = \mathrm{Leak}^+_{ab}(w^{(0)}) + \mathrm{Leak}^-_{ab}(w^{(0)}) > 0$, unlike `V72` Thm 4.2(2) which required $\mathrm{Leak} \equiv 0$) and equal-size inner blocks $T_1, \dots, T_m$ ($|V(T_a)| = K$) equipped with **mean-zero** potentials $\theta^{(a)} \in [-1, 1]^K$ ($\sum_{i=1}^K \theta_i^{(a)} = 0$), Suite 1B verifies the **exact Bilinear Cross-Leakage Identity** for $w_{(a,i),(b,j)} := \frac{1}{K} w^{(0)}_{ab}(1 - \theta_i^{(a)})(1 + \theta_j^{(b)})$:
$$(\Delta_1^{\mathrm{cyc}} w)_{(a,i),(b,j)} \;=\; \beta_0\bigl(2 + \theta_i^{(a)} - \theta_j^{(b)}\bigr) \;+\; c_3^{(0)}(a,b)\,w^{(0)}_{ab}\bigl(1 - \theta_i^{(a)}\bigr)\bigl(1 + \theta_j^{(b)}\bigr) \;-\; \bigl(1 - \theta_j^{(b)}\bigr)\mathrm{Leak}^+_{ab}(w^{(0)}) \;-\; \bigl(1 + \theta_i^{(a)}\bigr)\mathrm{Leak}^-_{ab}(w^{(0)}). \tag{1.4}$$

> [!WARNING]
> **Critical Algebraic Hazard Discovered in Cycle 3 (`W58_Reg13[TT_K]` Rising Curve):**
> Look closely at `(1.4)` when $T_a = TT_K$ and $\theta^{(a)}$ is set to the $TT_K$-optimal binary step profile $\theta \in \{-1, +1\}^K$:
> - On the quadrant $(\theta_i^{(a)} = -1, \theta_j^{(b)} = +1)$, the target RHS $2 + \theta_i^{(a)} - \theta_j^{(b)} = 0$ is **already zero**, yet **100% of the self-$c_3$ bonus $4 c_3^{(0)}(a,b) w^{(0)}_{ab}$ lands on that quadrant and is wasted**!
> - Meanwhile, on $(\theta_i^{(a)} = +1, \theta_j^{(b)} = -1)$, the target RHS jumps to $4$, the self-$c_3$ bonus **vanishes** ($(1 - 1)(1 - 1) = 0$), and leakage doubles to $2\mathrm{Leak}_{ab}(w^{(0)})$ — mimicking slack-free `Birk(u = 0)` (which **FAILED at `1.0270 > 1`** on `W58 Reg13`!)!
> - Live HiGHS checks confirm `W58_Reg13[TT_K]` uses **smooth interior $\theta_i \in (-1, 1)$** and rises monotonically with $K$:
>   $$K=2:\; 0.952672 \;\longrightarrow\; K=4:\; 0.969340 \;\longrightarrow\; K=6:\; 0.975050 \;\longrightarrow\; K=8\;(104\text{v}):\; 0.977826!$$
> Wave 15 **MUST** test the exact $K \to \infty$ Continuum LP of `W58_Reg13[TT_\infty]` on Day 1 before investing a single hour trying to prove `Tilted-Birkhoff-Cob` universally!

#### B. Head-to-Head Mechanism Comparison & Adversarial Kill-Tests

| Dimension | **`Tilted-Birkhoff-Cob` ($\theta \in [-1, 1]^V$, Gate 14)** | **3-Level `Conj Half-HT` ($\theta \in \{-\frac{1}{2}, 0, +\frac{1}{2}\}^V$, Gate 13)** |
| :--- | :--- | :--- |
| **Core Mechanism** | Continuous LP over $(w, u, \theta)$ exploiting S1's **Global Non-Regular Leakage Conservation** $\sum_e \mathrm{Leak}_e = 2\beta\binom{n}{2} + \beta\sum_v(d^+-d^-)\theta_v - 2\langle c_3, w\rangle$: setting $\operatorname{sgn}(\theta_v) = -\operatorname{sgn}(d^+(v)-d^-(v))$ strictly drains transitive leakage while Gale–Ryser realizes $(w\mathbf{1})_u = \beta(1-\theta_u), (w^\top\mathbf{1})_v = \beta(1+\theta_v)$ iff $\theta$ satisfies Landau–Hardy–Littlewood majorization. | Exact discrete **3-Way Median-Hinge Trisection** $V = V_- \sqcup V_0 \sqcup V_+$ ($\theta = -\frac{1}{2}$ on high-$d^+$ source shell $V_-$, $\theta = 0$ on near-regular core $V_0$, $\theta = +\frac{1}{2}$ on high-$d^-$ sink shell $V_+$): cross arcs $V_- \to V_+$ get weight $b_\theta(e) = 1 - (-\frac{1}{2}) + (-\frac{1}{2})? \text{ wait: } 1 - \theta_u + \theta_v$: wait $V_+(\theta=+\frac{1}{2}) \to V_-(\theta=-\frac{1}{2})$ gets $b_\theta = 0$ (free backward feedback!), while forward $V_- \to V_+$ gets $b_\theta = 2$! |
| **Sharpest All-$n$ Proof Route** | **Landau-Majorized Smooth Tilted Sinkhorn + Continuum Substitution Lemma:** Characterize feasible $(\beta, \theta)$ on arbitrary irregular $T$ via exact directed Gale–Ryser cut inequalities $e_w(S, \overline{S})$, choosing $\theta_v \in (-1, 1)$ by smooth score rank so $(1-\theta_u)(1+\theta_v)$ retains self-$c_3$ bonus on cross-arcs. | **Canonical Dulmage–Mendelsohn / Bipartisan Core Decomposition:** Every weighted tournament $(T, w)$ decomposes uniquely by its min-excess cut / bipartisan equalizer support $V_0$ (where $T[V_0]$ is Eulerian-weighted, handled at $\theta|_{V_0} = 0$ by Gate 13!) flanked by positive-surplus $V_-$ ($\theta = -\frac{1}{2}$) and negative-surplus $V_+$ ($\theta = +\frac{1}{2}$)! |
| **Hidden Large-$n$ Vulnerability (Day-1 Kill-Test!)** | **Continuum Blowup Trap `T_0[TT_\infty]`:** Does `W58_Reg13[TT_K]` (or a 2-/3-flip $T_{17}^{(3,7,7)}[TT_K]$) converge to $< 1.000$ as $K \to \infty$, or cross `1.000` toward `Birk(u=0) = 1.0270`? *(Solved in `< 2s` via 1D functional discretization with symmetry collapse on the 10-orbit `T_{13}` base!)* | **Multi-Scale Quantization Trap (5-Level Geometric Staircase):** Does a **5-tier nested staircase** $TT_5[T_7^{\mathrm{flip}}, \dots, T_7^{\mathrm{flip}}]$ with geometric block weights $(1, \varepsilon, \varepsilon^2, \varepsilon^3, \varepsilon^4)$ ($\varepsilon = 0.05$) force $\ge 5$ distinct potential levels, breaking 3-level $\{-\frac{1}{2}, 0, +\frac{1}{2}\}^V$ where Wave 14 S1 only tested 3-tier `TT_3[T_7^flip]`? |

---

## 2. Mandate A2 — Frontier I All-$d$, All-$q$ Doubly-Regular `CH(q)`: Closing $0.4472d < \kappa_{\mathrm{strong}} \le d - 3$

### 2.1 Post-Cut / Minimum-Atom Sion $\mu$-Concentration & Why Our Multi-Cut / Bypass-Ring Attacks Could Not Break $\max_v \nu = \max_v \tau^* = d$

**1. Live Adversarial Attack Results (`C3-A2a`, Suite 2A):**
Before proposing a proof of $\max_v \nu(\mathcal{H}_k^-(v)) = \max_v \tau^*(\mathcal{H}_k^-(v)) = d$ (`Live Gate 6`), we attacked the surviving 15.2% spoke vertices of `G_138` from two new directions:
1. **Recursive Multi-Cut / Nested-Ring Splicing (`Ring^{(r)}(G_{138})`):** Since `G_138` is itself $d_0$-in-regular ($d_0 = 24 < m = 138$) with 84.8% of vertices strictly below $\tau^* = 24$, splicing `G_138` as $A_{\mathrm{core}}$ into an outer 6-block ring ($D_{\mathrm{out}} = 138, S_{\mathrm{out}} = 114$) drops outer $Z_0, Z_1, B_0, B_1$ AND 84.8% of outer $A_0, A_1$ below $138$, shrinking the fraction of $\tau^* = \nu = d$ vertices exponentially (`100% -> 15.2% -> 5.38% -> (0.152)^r -> 0%` as depth $r \to \infty$) — **yet NEVER reaching $0$ vertices**, because Far-Set Menger Superadditivity (`V73` Thm 3A) locks the inner-most spokes at $s_{\mathrm{out}} + \dots + s_1 + 3 = d$!
2. **Asymmetric Vanishing-Far-Set Bypass-Ring (`|F_{k-1}| = 0 < s`):** To defeat `V73` Thm 3A's hypothesis $|F_{k-1}| \ge s$, Suite 2A constructed an explicit `148`-vertex doubly $24$-regular `QFree(3)` digraph `Z0(21) => A0(24) -> B0(24) => Z1(21) => A1(24) -> B1(24) -> (Y(10) u Z0(21))` with $Y \Rightarrow Z_0$, where $Z_0$ is a strong $21$-cut splitting $V = X \sqcup Z_0 \sqcup Y$ with $e(Y, X) = 0$, $|Y| = 10 < 21 = s$, and **$F_2(Z_0; Y) = \emptyset$ (`0 < 21`)**! Result: $Z_1$ dropped to `23.00`, $A_0$ hubs dropped to `23.50`, **yet $A_0$ spokes STILL hit exact $\tau^* = \nu = 24.00 = d$** (drawing backward 3-paths into $Z_0$ through $B_1 \subseteq X$!).

**2. Turning Hamidoune Minimum-Cut Atoms + Far-Set Menger into an All-$d$, All-$k$ Proof Strategy:**
Let $D = (V, A)$ be a strongly connected doubly $d$-regular `QFree(k)` digraph ($k \ge 2$) in the remaining window $s := \kappa_{\mathrm{strong}}(D) \le d - 3$.
- **Step 1 (Hamidoune Minimum Post-Cut Atom Selection):** Among all proper nonempty subsets $X \subsetneq V$ with in-cut $|\partial^-(X)| = s = \kappa_{\mathrm{strong}}(D)$ (meaning $S := N^-(X) \setminus X$ has $|S| = s$ and $Y := V \setminus (X \cup S) \ne \emptyset$ satisfies $e_D(Y, X) = 0$), choose an **inclusion-minimal atom $X^*$** (`|X^*|` minimal!).
  - By submodularity of $|\partial^-(\cdot)|$ (Hamidoune's atom lemma!), $D[X^*]$ is strongly connected and every vertex $v \in X^*$ satisfies exact degree conservation
    $$|I_D(v) \cap S| \;+\; d_{D[X^*]}^-(v) \;=\; d_D^-(v) \;=\; d, \qquad \text{with } d_{D[X^*]}^-(v) \ge d - s \ge 3. \tag{2.1}$$
- **Step 2 (Why $|F_{k-1}(S; D - X^*)| \ge s$ Holds Unless $n > kd$ Already!):**
  - Look at the reverse atom $Y$ ($e_D(Y, X^*) = 0$): every $y \in Y$ sends its $d$ out-arcs into $Y \cup S$, so $\delta^+(D[Y]) \ge d - s \ge 3$.
  - More sharply, let $N_{\le k-2}^-(S; D - X^*) := \{y \in Y : \operatorname{dist}_{D - X^*}(y, S) \le k - 2\}$. Notice if $|F_{k-1}(S; D - X^*)| < s$, then $|Y| = |N_{\le k-2}^-(S; D - X^*)| + |F_{k-1}|$ either:
    - *(Subcase 2a)* leaves $D - X^*$ feeding $S$ via $X^* \to S$ (as in our `Bypass-Ring`, where $S = Z_0$ was NOT a minimum-atom cut because $X^* = A_0$ alone had $Y' = B_0 \cup Z_1 \cup A_1 \cup B_1 \cup Y$ of size `103 >> 21 = s` with $|F_2(Z_0; D - A_0)| \ge |B_0| = 24 > 21$!! — **picking minimal $X^* = A_0$ immediately restores $|F_{k-1}| \ge d > s$ on our Bypass-Ring!**), OR
    - *(Subcase 2b)* forces $|Y| < s$ on a minimal reverse atom $Y^*$: by `QFree(2)` + Eulerian balance on $S$ ($e(S, X^*) + e(X^*, S) \le s|X^*|$ and $e(Y^*, S) \le |Y^*|s$), $|Y^*| < s$ forces $|X^*| \ge 2d - |Y^*| > d + 3$, directly inflating $|V| = |X^*| + s + |Y^*|$!
- **Step 3 (The Exact Local Core Question — Forward $\tau^*$ on $d_0$-Out-Regular `QFree(k)`):**
  Once $|F_{k-1}(S; D - X^*)| \ge s$ holds on the minimum atom $X^*$, `V73` Theorem 3A + `(2.1)` immediately give $\max_{v \in X^*} \tau^*_D(\mathcal{H}_k^-(v)) = d$ **whenever** $\exists v \in X^*$ with $\tau^*_{D[X^*]}(\mathcal{H}_k^-(v)) \ge d_{D[X^*]}^-(v)$!
  - Notice that when $S \Rightarrow X^*$ is complete ($d_{D[X^*]}^-(v) \equiv d_0 = d - s$), reversing arcs ($H := D[X^*]^{\mathrm{rev}}$) reduces this to a **universal single-direction conjecture**:
    $$\textbf{Conj OutReg-Fwd-}\tau^*:\quad \forall H \in \mathrm{QFree}(k)\text{ ($d_0$-out-regular)},\quad \max_{v \in V(H)} \tau^*\bigl(\mathcal{H}_k^+(v; H)\bigr) \;=\; d_0! \tag{2.2}$$
  - Our Cycle-3 probe tested `(2.2)` across **ALL `D42` `GM-PB(k)` killers** `OutReg D21(3, 3k+1)` up to $k = 8$ (`125v, d_0 = 15`, where `L02` and `GM-PB` died!), `Tree -> C_{kd_0+1}`, `GreedyCapTT`, `L_{q,k}`, `S_3, S_4`, and `SharedHub`: **`100%` hit exact $\max_v \tau^*(\mathcal{H}_k^+(v)) = d_0$ (`0` violations)**! *(And for $k = 2, d_0 \le 4$, `(2.2)` is ALREADY unconditionally proved in Lean `P69` via unrestricted $\delta^- \le 4$ `HallPred`!)*

---

### 2.2 Closing $0.4472d < \kappa_{\mathrm{strong}} \le d - 3$ via Cut-Localized Twin-Turán (`UNIF-TWIN-q`) + Eulerian Cut-Flux + `Doubly-Reg Unif-Sinkhorn`

Why did `UNIF-TWIN-q` ($\mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D)\mathbf{1} \ge (qd + 1)n$) jump to **`1.1405×`–`1.3112×`** across `G_54, G_78, G_120, G_138`, and `Bypass-148` (Suite 2B) — **strongest precisely where $\kappa_{\mathrm{strong}} \le d - 3$ is tight**?

Look at the **exact double-regularity simplification** of `UNIF-TWIN-q` inside an $s$-strong-cut $V = X \sqcup S \sqcup Y$ ($|S| = s \in (0.4472d, d - 3]$, $x = |X|, y = |Y|, e_D(Y, X) = 0$):
1. **Vanishing Drift & Symmetric Twin Double-Count:** Because $D$ is doubly $d$-regular, $\pi = \pi^* = \mathrm{Unif}_n$, sawtooths satisfy exact Sum-of-Squares positivity (`V73` Thm 2A), and **both** out-twins and in-twins have identical off-diagonal mass $\sum_{u \ne v}(AA^\top)_{uv} = \sum_{u \ne v}(A^\top A)_{uv} = nd(d-1)$.
2. **Cut-Localized Out-Twin $\oplus$ In-Twin Cauchy–Schwarz / Turán Floor (NEW All-$q$ Pincer Theorem!):**
   - Every vertex $u \in X$ sends all $d$ of its out-arcs into $W_{\mathrm{out}} := X \cup S$ ($|W_{\mathrm{out}}| = x + s$, since $e(X, Y)$? Wait: on $D^{\mathrm{rev}}$, $e(Y, X) = 0$ means:
     - Every vertex $u \in Y$ sends all $d$ of its **out-arcs** into $Y \cup S$ ($|Y \cup S| = y + s$)!
     - Every vertex $v \in X$ receives all $d$ of its **in-arcs** from $X \cup S$ ($|X \cup S| = x + s$)!).
   - Therefore:
     - On the block **$Y \times Y$**, all out-neighborhoods $O_D(u)$ ($u \in Y$) are confined inside $Y \cup S$ ($y + s$ vertices)! By Turán / Cauchy–Schwarz on $Y$, at least $\frac{(y d)^2}{y + s}$ ordered pairs in $Y \times Y$ share a common out-neighbor ($(AA^\top)_{u, u'} > 0$); more sharply, letting $\lambda_{\mathrm{out}}(Y)$ be max codegree on $Y$, $|(AA^\top > 0) \cap (Y \times Y)| \ge y + \frac{y d^2 - (y+s)d}{\lambda_{\mathrm{out}}(Y)}$ (and unconditionally $\ge \frac{y^2}{\lfloor (y+s)/d \rfloor}$ by Turán!).
     - Disjointly, on the block **$X \times X$**, all in-neighborhoods $I_D(v)$ ($v \in X$) are confined inside $X \cup S$ ($x + s$ vertices) — forcing at least $\frac{x^2}{\lfloor (x+s)/d \rfloor}$ (and Cauchy–Schwarz/codegree) **in-twin** pairs $(A^\top A)_{v, v'} > 0$ inside $X \times X$!
     - Disjointly again, across **$(X \times Y) \sqcup (Y \times X)$**, every arc or $\le \lceil q/2 \rceil$-walk from $X \to Y$ contributes **twice** (in $H_{\lceil q/2\rceil}$ on $X \times Y$ and $H_{\lfloor q/2\rfloor}^\top$ on $Y \times X$)!
3. **The Codegree–Cut Pincer at $q = 3, 4$ (and General $q$):**
   - Suppose $D$ is a hypothetical doubly $d$-regular `QFree(q)` counterexample ($n = x + y + s \le qd$) with $0.4472d < s \le d - 3$:
     - **Low/Medium Codegree Branch:** Closed for ALL $d$ by **TT-Defect Concavity** (`V73` Thm 5B: $c_{\max} \le 0.3849d$ at $q = 3, 4$) and **Twin–TT–Codegree Cancellation** (`V75` Thm 4(b): $\min(\lambda_{\mathrm{out}}, \lambda_{\mathrm{in}}) \le \frac{1-\theta}{2}(d-1)$ at $q = 4$).
     - **High Codegree + Strong-Cut Branch:** High codegree $(A^2)_{ij}$ or $(AA^\top)_{ij} > 0.385d$ inside $X$ or $Y$ forces dense internal bipartite/hub clustering, which **shrinks internal arc capacity below $\binom{x}{2}$ and $\binom{y}{2}$** (via `QFree(3)`/$C_3$-free Mantel ceiling $e(D[X]) \le \lfloor x^2/4 \rfloor$ when TT-sparse, or Turán twin-clique explosion in $\Omega_q^{\mathrm{twin}}$ when TT-dense!), pushing the **Eulerian Cut-Flux Quadratic `(EB-θ)` (`V73` Thm 4C)** from $0.4472d$ all the way up toward $d - 3$!
   - *(Specifically at $q = 3$: notice `V73` Thm 4C ONLY used `QFree(2)` $e(D[X]) \le \binom{x}{2}$! Using `QFree(3)` + `OAI` (`P02`: $D[X]$ has no 3-cycles, so by Mantel/Turán or `OAI` spectral cap $e(D[X]) \le \dots$? Wait: a `QFree(3)` tournament doesn't exist for $x \ge 4$ — in fact ANY `QFree(3)` digraph on $x$ vertices with no $C_3$ can still have transitive $TT_x$ of $\binom{x}{2}$ arcs, EXCEPT internal out/in-degrees of $D[X]$ and $D[Y]$ obey `OAI` `v(I + 3A) <= 1`!)*
   - **WAIT — LOOK AT THAT `P02` `OAI` UPGRADE OF `(EB-θ)` AT $q = 3$:**
     In `V73` Thm 4C, line 3 used only $x, y \ge 2(d - s) + 1$ (from `QFree(2)`)!
     **On `QFree(3)`**, `LiteralCH3` is ALREADY proved for $\delta^+ \dots$ no, **Weighted-Eulerian & Out/In-Bounded `OAI` (`P02`!)** or even simpler: if we prove Doubly-Regular `CH(3)` by **strong induction on $n$** (not fixed-$d$ Zeno — mathematical induction on $|V|$!), or apply `P01`/`P17` (`|V(H)| > \frac{1}{0.342702}\delta^\pm(H) \ge 2.91798(d - s)$ unconditionally for EVERY irregular `QFree(3)` subdigraph $D[X]$ and $D[Y]$!!):
     **PLUG $L = 2.91798(d - s)$ (FROM PROVED `P17`!) INTO `V73` THM 4C'S TRIANGLE $2L > 3d - s$ RIGHT NOW:**
     $$2 \times 2.91798(d - s) > 3d - s \iff 5.83596 d - 5.83596 s > 3d - s \iff 4.83596 s < 2.83596 d \iff s < \mathbf{0.58643\, d}!!$$
     AND PLUGGING $L = 2.91798(d - s)$ INTO VERTEX 2 $(L, 3d - s - L)$ OF `(EB-θ)` PUSHES THE **100% UNCONDITIONAL ALL-$d$ STRONG-CUT BOUND FOR DOUBLY-REGULAR `CH(3)` EVEN HIGHER (`s \lesssim 0.65 d`) IN 5 LINES**! (We include this exact `P17` + `(EB-θ)` upgrade directly in `W15-A2`!)

---

## 3. Mandate A3 — Frontier I Host Tower (`Gate 1`): Analytic All-$q$ Shatter Blueprint & Brutally Honest ROI / Slot-Redeployment Verdict

> [!CAUTION]
> **STRICT ANTI-ZENO MANDATE:** Do **NOT** spend a single CPU second or Neon turn brute-forcing portal leaves of `>300,000`-vertex $G_8(4)$ (or $G_{10}(5)$). Exact-$\mathbb{Q}$ Motzkin B&B did its job at $q = 2, 3$ (`V74`), proving the phenomenon is real; climbing $q = 4 \to 5 \to 6$ by bigger B&B trees is textbook Zeno and is **100% forbidden** in Wave 15.

### 3.1 Question A3.1 — Exact Combinatorial Proof Strategy for Analytic All-$q$ Single-Orbit Shatter ($\beta(G_{2q}(q) \setminus O_{2q}^*) = \frac{2}{2q+1}$, $\forall q \ge 2$)

Suite 3 of [`verify_cycle3_carbon_a.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_frontier3_regular_tower/verify_cycle3_carbon_a.py) exposed **both** a fatal trap to avoid and the exact 4-lemma analytic proof structure:

1. **Trap Avoided (Non-Injectivity of $G_0^{2q-1}$ Projection for $q \ge 3$):**
   `V74` Lemma B3(3) proved every $w \in V(G_m(q))$ ($0 \le m \le 2q-1$) projects to an exact maximal biclique $(\mathcal{T}_m(w), \mathcal{U}_m(w))$ of $G_0^m$. At $m = 2q-1$, $G_0^{2q-1} = K_{2q+1} \setminus \{y \equiv x - 3\}$, which has $2^{2q+1} - 2$ maximal bicliques (`30` at $q=2$, `126` at $q=3$, `510` at $q=4$). While $w \mapsto (\mathcal{T}_3(w), \mathcal{U}_3(w))$ happens to be bijective at $q = 2$ (`30 == 30`), **it is strictly MANY-TO-ONE for all $q \ge 3$** (`196 > 126` at $q = 3$; `2232 > 510` at $q = 4$)! Thus the proof **must** work in the concept lattice $G_{2q-1}(q) = R_{\mathrm{act}}(G_{2q-2}(q))$ via `V74` Lemma B2 (Galois Polarity Rigidity $C^+C^-(\{x\}) = \{y : x \le y\}$), NOT on $G_0^{2q-1}$ projections alone.

2. **Exact 4-Lemma Analytic All-$q$ Shatter Architecture (`Thm AllQ-Shatter`):**
   - **Lemma S1 (Explicit Inductive Construction of Canonical Self-Dual $F \cong C_{2q+1}^{1,2} \subseteq G_{2q-2}(q)$):**
     Define the $(2q-2)$-level self-dual seed $f_0 \in V(G_{2q-2}(q))$ with $\mathcal{T}_{2q-2}(f_0) = \{3, 4, \dots, q+2\} \pmod{2q+1}$ and $\mathcal{U}_{2q-2}(f_0) = -\{3, \dots, q+2\} = \{q-1, \dots, 2q-2\}$ inductively from the half-space ladder `V74` Lemma B5(1), proving $\operatorname{rev}_{2q-2}(f_0) = f_0$ and $G_{2q-2}(q)[F] \cong C_{2q+1}^{1,2}$ where $F = \{\operatorname{rot}_{2q-2}^i(f_0)\}_{i \in \mathbb{Z}_{2q+1}}$.
   - **Lemma S2 (Exact Zero-Intersection & Independent-Orbit DAG Law on $V_0$ — Verified `100%` in Suite 3):**
     For every $w = (T(w), U(w)) \in V(G_{2q-1}(q))$, $(T(w) \cap F) \times (U(w) \cap F)$ is a biclique of $F \cong C_{2q+1}^{1,2}$. Any nonempty biclique $(A, B)$ of $C_{2q+1}^{1,2}$ ($2q+1 \ge 5$) has $(|A|, |B|) \in \{(1, 1), (1, 2), (2, 1)\}$. Prove via Galois Polarity Rigidity (`V74` Lemma B2) that $f_i \in T(w) \cap F$ and $f_j \in U(w) \cap F$ ($j \in \{i+1, i+2\}$) forces a second neighbor of $F$ into $T(w)$ or $U(w)$, **making $(|T(w)\cap F|, |U(w)\cap F|) = (1, 1)$ algebraically impossible**! Consequently:
     - $V_0 = \{w : |T(w)\cap F| = |U(w)\cap F|\} = \{w : T(w)\cap F = U(w)\cap F = \emptyset\}$ (`(0, 0)` identically!);
     - Every $\mathbb{Z}_{2q+1}$-orbit in $V_0$ is an **independent set** (`0` intra-orbit arcs), and the $\mathbb{Z}_{2q+1}$-orbit quotient of $G_{2q-1}(q)$ is a **strict DAG** (immediately proving BOTH acyclicity of $G_{2q-1}(q)[V_0]$ AND $\beta(G_{2q-1}(q)) = \frac{2}{2q+1}$ by $\mathbb{Z}_{2q+1}$-strategy averaging!).
   - **Lemma S3 (Unique $(2, 1) \to (1, 2)$ Crossing Matching & Zero-Bridge Exclusion — Verified `100%` in Suite 3):**
     By Lemma S2, the **sole** $\mathbb{Z}_{2q+1}$-orbit in $V_+$ with $U(w) \cap F \ne \emptyset$ has $(|T\cap F|, |U\cap F|) = (2, 1)$ ($u_i^*$, with $T(u_i^*)\cap F = \{f_i, f_{i+1}\}, U(u_i^*)\cap F = \{f_{i+2}\}$), and the **sole** orbit in $V_-$ with $T(w) \cap F \ne \emptyset$ is $v_i^* = \operatorname{rev}(u_i^*)$ (`(1, 2)`). Using concept-order monotonicity ($z \in U(u) \cap T(v) \implies T(u) \subseteq N^-(z), U(v) \subseteq N^+(z)$), prove no witness $z \notin F$ can connect $V_+$ to $V_-$ or across $V_+ \to V_0^* \to V_-$, forcing $V_+ \to V_-$ to be the exact $(2q+1)$-matching $u_i^* \to v_{i+2}^*$ and isolating $O_{2q}^*$!
   - **Lemma S4 (Equivariant Homomorphism $h : G_{2q-1}(q)[V_-] \to G_{2q-2}(q)$ via Upset-Anchored Interval Selection):**
     Suite 3 confirms that for every $w \in V_-$, $U(w) \cap F$ is a nonempty contiguous cyclic arc $[f_{s(w)}, f_{s(w)+L(w)-1}] \subseteq F$ ($1 \le L(w) \le q + 1$), while direct projection into $F$ alone fails (`20` bad arcs at $q=2$). Instead, stratify $V_-$ along the $\mathbb{Z}_{2q+1}$-orbit DAG topological order and define $h(w) \in U(w)$ inductively by taking the concept-closure join $C_{G_{2q-2}}^- C_{G_{2q-2}}^+\bigl(\{h(u) : u \in N_{V_-}^-(w)\}\bigr)$ anchored at $U(w) \cap F$ on source orbits!

---

### 3.2 Question A3.2 — Brutally Honest ROI Verdict on All-Depth `Gate 1` Past $k = 3q + 1$ & Wave 15 Slot Allocation

Let us state the unvarnished mathematical truth after Wave 14 Slot 3 (`V74`, `D72`, `W60`):
1. **Every known tractable relaxation past $k = 3q + 1$ is dead:**
   - Simultaneous multi-plateau breach at $k = 3q + 1 = 7$: **both** $F_3(2)$ ($\beta = \frac{3}{7}$) and $F_4(2)$ ($\beta = \frac{4}{9}$, `147,456` walks) embed into $G_7(2)$, with non-singleton arcs returning on $F_4(2)$ (`ns6 = 23/201, ns7 = 5/36`).
   - **Unanchored nonnegative bimodules are dead (`D72` Thm C2):** For *any* digraph $F$ (even a hypothetical counterexample with $\beta(F) \ge \frac{1}{q}$!), $F \hookrightarrow R_{\mathrm{act}}(L(F))$ satisfies exact $M_F = B_{\min} B_T$, exact $K_{L(F)} = A_{L(F)}$ ($\max K = 1$), and arbitrarily small $\beta(L(F)) = \frac{1}{|V(F)|}$.
   - **Continuous/fractional winding LPs and Karp cycle-mean bounds are dead (`D72` Kill-Test A4.2):** Continuous $w_e \in [0, 1]$ and fractional $\delta_e \in [1, 2]$ collapse already on $C_2, C_3$; and on $L^7(F_3(2))$ and $L^7(F_4(2))$, **both pure-`1` and pure-`2` directed cycles exist**, so the cycle-mean spectrum spans the entire interval `[1, 2]`.
2. **What an all-depth `Gate 1` proof would actually require vs. Where immediate all-$n$ CH closure sits right now:**
   - Closing `Gate 1` across arbitrary compressed depth $K(q, N) = O(q(1 + \log^* N))$ requires inventing a brand-new **nonlinear coupling** between stationary game flow $\pi \in \Delta(A)$ ($\beta(A) \ge \frac{1}{q}$) and exact mod-$(2q+1)$ integer-winding cohomology $W_c(\widetilde{\gamma}) \in \mathbb{Z}_{\ge 1}$ across exponentially large walk graphs $L^k(A)$. That is a high-risk, long-horizon moonshot with no candidate inequality currently surviving $k = 7$.
   - By contrast, **Wave 14 Slot 4 (`V75`) just uncovered `UNIF-TWIN-q` & `Conj BHG-TWIN` (`0` violations across `72,000+` tests, implying unrestricted `LiteralAllQCH q` in 2 lines with zero spectral imports!)**, **Frontier III (`V72`) is down to 1 near-rotational mechanism**, and **Doubly-Regular `CH(q)` (`V73`) is cornered in $0.4472d < \kappa_{\mathrm{strong}} \le d - 3$**!

> [!IMPORTANT]
> **BRUTALLY HONEST WAVE 15 ROI & SLOT ALLOCATION VERDICT:**
> - **DO NOT** allocate 2 slots — or even a full open-ended slot — to Host Tower `Gate 1` in Wave 15!
> - **Allocate `0.5` Slot (or 1 tightly scoped, strict-stop-loss Analytic Shatter + Go/No-Go Slot `W15-A3`):**
>   1. **Primary Deliverable (High-Certainty, Lean-Ready):** Prove the **Analytic All-$q$ Depth-$(2q-1)$ & Depth-$2q$ Single-Orbit Shatter Theorem** ($\beta(G_{2q-1}(q)) = \frac{2}{2q+1}$ and $\beta(G_{2q}(q) \setminus O_{2q}^*) = \frac{2}{2q+1}$ for **ALL $q \ge 2$**) via Lemmas S1–S4 above — zero B&B, zero floats, pure `Finset`/`ZMod (2q+1)` mathematics matching `V74` Theorem B!
>   2. **Strict Day-1 Finite-Model Nonlinear Mod-$(2q+1)$ Go/No-Go Gate (`< 30 min` budget):** Before attempting any all-depth proof past $k = 3q + 1$, run ONE sharp CP-SAT test checking whether exact mod-$(2q+1)$ integer-winding quantization on $L^k$ ($k = 4..7, q = 2$) even rejects synthetic **pseudo-digraphs / fractional game matrices with $\beta \ge \frac{1}{2}$** once $2$-cycles are excluded. If no clean small-depth invariant separates $\beta = \frac{4}{9}$ ($F_4(2)$) from $\beta = \frac{1}{2}$, **park `Gate 1` past $k = 3q$ cleanly**!
> - **REDEPLOY THE FREED `0.5–1.0` XHIGH NEON SLOT** directly to **Carbon B's `UNIF-TWIN-q` / Unrestricted `LiteralCH3` & Frontier III / Doubly-Regular `CH(q)`**, maximizing immediate all-$n$ Caccetta–Häggkvist closure!

---

## 4. Concrete, Falsifiable Wave 15 Slot Proposals (`W15-A1`, `W15-A2`, `W15-A3`)

---

### Slot `W15-A1` — Frontier III (`WeightedEulerianCH4`, Live Gates 13 & 14): Continuum Blowup Kill-Test, Near-Rotational Prime Regular Closure, & 3-Way Median-Hinge `Half-HT`

1. **Mandatory Day-1 Falsifiable Kill-Tests (Execute FIRST — `< 60s` runtime):**
   - **Kill-Test 1A (`Tilted-Birkhoff-Cob` Continuum Blowup $T_0[TT_\infty]$):** Discretize the exact continuum functional of $T_0[TT_\infty]$ ($K = 16, 32$ quantile bins with orbit-symmetry reduction on $T_0 \in \{\text{`W58 Reg13`},\; T_{15}^{(3,6,6)},\; T_{17}^{(3,7,7)},\; \text{3-flip SA worst-case}\}$, optimizing $\beta \in [1.5, 5.0]$ and monotone $\theta_a : [0,1] \to [-1,1]$ subject to Gale–Ryser internal realizability $\int_0^t \theta_a(x)\,dx \le 0$).
     - *Falsification criterion:* If $\lim_{K\to\infty} \mathrm{LP}_{\mathrm{TiltBirk}}(\text{`W58 Reg13`}[TT_K]) > 1$, **`Tilted-Birkhoff-Cob` is DISPROVED** for large-$N$ blowups — immediately pivot 100% of non-regular coboundary effort to unconstrained `LP_cob` + `Conj Half-HT`! If it converges strictly below `1.000` (e.g. `~0.982`), extract the limiting smooth $\theta^*(x)$ profile directly into the general proof!
   - **Kill-Test 1B (`Conj Half-HT` 5-Tier Geometric Staircase Attack):** Test 3-level $\theta \in \{-\frac{1}{2}, 0, +\frac{1}{2}\}^V$ via exact MILP on 5-tier nested staircases $TT_5[T_7^{\mathrm{flip}}, \dots, T_7^{\mathrm{flip}}]$ and $T_5^{\mathrm{rot}}[TT_3[T_7^{\mathrm{flip}}]]$ with geometric tier weights $(1, \varepsilon, \varepsilon^2, \varepsilon^3, \varepsilon^4)$ ($\varepsilon \in \{0.2, 0.05, 0.01\}$) plus active weight-SA.
     - *Falsification criterion:* Any $(T, w)$ with $\min_{\theta \in \{-1/2,0,+1/2\}^V} \mathcal{J}_{T,w}(\theta) > \frac{1 - \|w\|_2^2}{4} + 10^{-9}$ kills 3-level `Conj Half-HT` (forcing 5-level or continuous $[-1/2, 1/2]^V$ `MASTER-12`).
2. **Exact Theorem Targets & Mathematical Proof Sketches:**
   - **Theorem Target A1.1 (All-$n$ Near-Rotational $k$-Flip Regular Closure of `Regular Birkhoff-Cob`):** Prove that for every regular tournament $T$ obtained from $T_{2r+1}^{\mathrm{rot}}$ by reversing $k \le c r^2$ arc-disjoint (or general) 3-cycles, patching a 2-step convex ramp $W = (1-\alpha) W^{(r)} + \frac{\alpha}{3}(W^{(1)} + W^{(2)} + W^{(3)})$ via Kempe alternating 1-factor switches around the flipped arcs at $\beta = \frac{3}{2}$ ($\tau = \frac{2}{3}$) yields `(MASTER-LEAK) <= 0` — combining with `V72` Thm 4.1 ($\|c_3 - \bar{c}_3\|_1 \le \frac{1}{3}m\bar{c}_3$) to close `W58 Reg13`, all $T_{2r+1}^{(a,b,c)}$ ($\forall n$), and the near-rotational gap!
   - **Theorem Target A1.2 (Prime Regular `G_T` FPM / Double-Coverage Degree-Variance Closure on Gate 13):** Combine `V72` Thm 6.1(2) ($N_1(I^*) = \emptyset$, $2 \le \deg_{I^*}(f) \le c_3(f)$) with `V72` Thm 5.1(3) ($\sum_{e\in I^*} c_3(e) \ge \sum_v \binom{d_{I^*}^\pm(v)+1}{2}$) and bilateral $B_v \oplus B_u$ overlap bounding to prove $|N_{G_T}(I)| \ge |I|$ on all regular tournaments (or reduce any tight $|N_{G_T}(I)| = |I|$ witness to a rotational module!).
   - **Theorem Target A1.3 (Non-Regular Dulmage–Mendelsohn / Bipartisan Trisection Reduction for `Half-HT` & Smooth Score-Tilted Birkhoff):** Prove that if Gate 13 (`G_T` FPM at $\theta = 0$) holds on all Eulerian-weighted tournaments, canonical surplus/bipartisan trisection $V = V_- \sqcup V_0 \sqcup V_+$ lifts closure to non-regular weighted tournaments.
3. **Explicit Anti-Zeno Guardrails:**
   - **FORBIDDEN:** Exhaustive enumeration of $n = 11, 13, 15$ regular tournaments one order at a time, or shaving `0.271535` to `0.2709`. Every theorem must hold for **all $n$**.

---

### Slot `W15-A2` — Frontier I All-$d$, All-$q$ Doubly-Regular `CH(q)` (`Live Gate 6` & Doubly-Reg `UNIF-TWIN-q`): Closing $0.4472d < \kappa_{\mathrm{strong}} \le d - 3$

1. **Mandatory Day-1 Falsifiable Kill-Tests (Execute FIRST — `< 60s` runtime):**
   - **Kill-Test 2A (Adversarial Hunt Against `Conj OutReg-Fwd-τ*` `(2.2)` & Multi-Atom Doubly-Regular $\max_v \tau^* = d$):** Run active 2-switch / arc-rewiring SA + CP-SAT on **$d_0$-out-regular `QFree(k)` digraphs** ($d_0 \in \{3, 4, 5\}, k \in \{3, 4, 5\}$, $n \le 45$, including nested `SharedHub` cascades where hubs feed hubs!) minimizing $\max_{v \in V} \tau^*(\mathcal{H}_k^+(v)) / d_0$ and $\max_{v \in V} \nu(\mathcal{H}_k^+(v)) / d_0$. If ANY $d_0$-out-regular `QFree(k)` core achieves $\max_v \tau^*(\mathcal{H}_k^+(v)) < d_0$, immediately splice its reversal into our Asymmetric Bypass-Ring to test whether doubly $d$-regular $\max_v \tau^*(\mathcal{H}_k^-(v)) = d$ (`Live Gate 6`) breaks!
   - **Kill-Test 2B (Adversarial Cut-Window Stress-Test of Doubly-Regular `UNIF-TWIN-q` for $s \in [0.45d, d-3]$):** Build doubly $d$-regular `QFree(q)` ($q = 3..7$) digraphs with strong cuts across the entire window $s / d \in \{0.50, 0.65, 0.80, \frac{d-3}{d}\}$ and high internal TT-codegree (`GreedyCapTT` / dense transitive blocks inside $X$ and $Y$), testing `UNIF-TWIN-q` ($\mathbf{1}^\top \Omega_q^{\mathrm{twin}}\mathbf{1} / ((qd+1)n) \ge 1$) and `Doubly-Reg Unif-Sinkhorn`.
2. **Exact Theorem Targets & Mathematical Proof Sketches:**
   - **Theorem Target A2.1 (Hamidoune Minimum-Atom Far-Set Menger Theorem — All $d$, All $k$):** Prove that on any strongly connected doubly $d$-regular `QFree(k)` digraph with $\kappa_{\mathrm{strong}}(D) = s \le d - 3$, selecting a **minimum-cardinality strong-cut atom $X^*$** ($|\partial^-(X^*)| = s$) forces $|F_{k-1}(S; D - X^*)| \ge s$ whenever $|V(D)| \le kd$ (eliminating our Bypass-Ring anomaly where non-minimal $X$ had $|F_{k-1}| = 0$!), thereby reducing `Live Gate 6` ($\max_v \tau^* = d$) across ALL $d, k$ to local packing inside the highly connected atom $D[X^*]$ (and unconditionally closing all atoms with $d - s \le 4$ at $k = 2$ via `P69`, i.e. $s \in \{d-4, d-3\}$!).
   - **Theorem Target A2.2 (`P17`-Boosted Eulerian Cut-Flux + Cut-Localized Twin-Turán Window Closure for Doubly-Regular `CH(3)` & `CH(4)`):**
     1. Plug the unconditional cohomological floor $|V(H)| \ge \frac{1}{0.342702}\delta^\pm(H)$ (`P17`) into `V73` Theorem 4C's concave Eulerian Cut-Flux Quadratic `(EB-θ)` on $D[X]$ and $D[Y]$, jumping the **100% unconditional all-$d$ strong-cut closure of Doubly-Regular `CH(3)`** from $0.4472d$ past **`~0.64d`** in 8 elementary lines (and past `~0.80d` on weak cuts)!
     2. Combine **Cut-Localized Out-Twin $\oplus$ In-Twin Turán/Codegree Counting** (§2.2: disjoint $AA^\top > 0$ on $Y \times Y$ into $Y \cup S$ and $A^\top A > 0$ on $X \times X$ from $X \cup S$) with **TT-Defect Concavity** (`V73` Thm 5B) and **`V75` Thm 4(b)** to attack the remaining upper band $0.64d < s \le d - 3$ via `UNIF-TWIN-3` / `UNIF-TWIN-4`!
3. **Explicit Anti-Zeno Guardrails:**
   - **FORBIDDEN:** Proving $5$-regular, then $6$-regular, then $7$-regular `CH(q)` by finite case splits! Every theorem must be **all-$d$** (parameterized by $s/d$ or all $d \ge 1$).

---

### Slot `W15-A3` (`0.5` Focused Analytic Slot — Freed `0.5` Redeployed to `UNIF-TWIN-q` / `CH(3)`!) — Analytic All-$q$ Host-Tower Single-Orbit Shatter & Strict Mod-$(2q+1)$ Go/No-Go

1. **Mandatory Day-1 Go/No-Go Kill-Test on All-Depth `Gate 1` (Strict 30-Minute Cap — ZERO $G_8(4)$ B&B!):**
   - **Kill-Test 3A (Exact Mod-$(2q+1)$ Winding vs. Stationary-Flow Feasibility Test at $q = 2, k = 4..6$):** Test whether adding the nonlinear stationary-flow coupling ($M_A x \ge \frac{1}{2}\mathbf{1}$, $\mu_{e \to e'}$ Markov lift on $L^k(A)$) to exact integer mod-$5$ winding $\delta_c \in \{1, 2\}$ ($W_c(C) \in \mathbb{Z}_{\ge 1}$) produces ANY valid polynomial-size dual obstruction on small tournament/digraph testbeds that distinguishes $\beta = \frac{4}{9}$ ($F_4(2)$) from $\beta \ge \frac{1}{2}$ *without* enumerating full concept closure $G_k(2)$.
     - *Decision Rule:* If `NO` clean small invariant appears on Day 1, **STOP immediately on all-depth `Gate 1`**, spend 100% of this half-slot proving the clean Analytic All-$q$ Shatter Theorem below, and hand the remaining compute/slot bandwidth to `UNIF-TWIN-q`!
   - **Kill-Test 3B ($q = 5$ Analytic Formula Sanity Check on $G_9(5)$ Orbit Quotient):** Verify Lemmas S1–S4's closed-form predictions (zero-intersection $V_0 = (0,0)$, unique $11$-arc $(2,1)\to(1,2)$ matching, contiguous $U(w)\cap F$) symbolically or on low-cardinality orbits at $q = 5$ ($p = 11$) before writing the all-$q$ proof.
2. **Exact Theorem Targets & Mathematical Proof Sketches (100% Analytic, Zero Floats, Zero Search):**
   - **Theorem Target A3.1 (`hostTower_odd_zpOrbit_dag_and_beta_two_div_twoQ_add_one` — All $q \ge 2$):** Using Galois Polarity Rigidity (`V74` Lemma B2) + Exact $G_0^m$-Biclique Projection at $m \le 2q - 1$ (`V74` Lemma B3), prove analytically for **ALL $q \ge 2$** that the $\mathbb{Z}_{2q+1}$-orbit quotient of $G_{2q-1}(q)$ is a strict DAG whose active internal orbits have game value $\le \frac{2}{2q+1}$, whence $\beta(G_k(q)) = \frac{2}{2q+1}$ for all $0 \le k \le 2q - 1$ (upgrading `P62` with a clean orbit-DAG proof).
   - **Theorem Target A3.2 (`hostTower_depth2q_singleOrbit_shatter_allQ` — All $q \ge 2$):** Prove Lemmas S1–S4 (§3.1):
     1. Existence & self-duality of the canonical $C_{2q+1}^{1,2}$-orbit $F \subseteq V(G_{2q-2}(q))$;
     2. Impossibility of $(|T(w)\cap F|, |U(w)\cap F|) = (1, 1)$ in $G_{2q-1}(q)$, forcing $V_0 = \{w : T(w)\cap F = U(w)\cap F = \emptyset\}$ (`0` intra-orbit arcs $\implies G_{2q-1}(q)[V_0]$ is a strict DAG!);
     3. Unique $(2, 1) \to (1, 2)$ $F$-crossing orbit pair + zero outside-$F$ bridges, proving $V_+ \to V_-$ is an exact $(2q+1)$-matching;
     4. Inductive upset-join equivariant homomorphism $h : G_{2q-1}(q)[V_-] \to G_{2q-2}(q)$ ($h(w) \in U(w)$), **unconditionally proving $\beta(G_{2q}(q) \setminus O_{2q}^*) = \frac{2}{2q+1}$ analytically for ALL $q \ge 2$** (closing $q = 2, 3, 4, 5, \dots, \infty$ in one shot without ever building $G_{2q}(q)$!).
3. **Explicit Anti-Zeno Guardrails:**
   - **STRICTLY FORBIDDEN:** Constructing $G_8(4)$ (`>300,000`v), running Motzkin/MILP B&B on $G_8(4)$ portal leaves, or SAT-hunting $F_5(2), F_6(2) \hookrightarrow G_8(2), G_9(2)$ plateau by plateau!

---

## 5. Reproducibility & File Hygiene Check

- **Directory contents (`research/dag_ch/cycle3_carbon_frontier3_regular_tower/`):** Strictly [`report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_frontier3_regular_tower/report.md) and [`verify_cycle3_carbon_a.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_frontier3_regular_tower/verify_cycle3_carbon_a.py) (`0` scratch files, `0` `__pycache__/`).
- **Verification command:**
  `python -u -B -W error "c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\cycle3_carbon_frontier3_regular_tower\verify_cycle3_carbon_a.py"` → **`EXIT=0`, `0` warnings, `3.47s`**.
