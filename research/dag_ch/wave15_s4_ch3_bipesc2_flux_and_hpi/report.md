# Wave 15 Slot 4 — Frontier II (`§5.29` Live Gate 7 `PrimeQFree3PB2`, Unrestricted `LiteralCH3` Beyond `TT-Free`): Stationary-Flux Refutation, 2-Level Submodular In-Atom Peeling ($\kappa \ge d - 2$), 3-Partite `3.0000` Lift, & Donsker–Varadhan $q=3,\beta=0$ $H(\pi)$

> **Slot:** Wave 15 Slot 4 (`Gemini Neon (XHigh)`) — Frontier II (`§5.29` Live Gate 7 `PrimeQFree3PB2`)  
> **Anchors:** [`cycle3_carbon_uniftwin_and_ch3/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_uniftwin_and_ch3/report.md) (Section 2 / Blueprint `W15-B2`, `Thms C3-B2.1–B2.2`) and [`wave14_s5_ch3_bipesc2_shannon_hpi/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s5_ch3_bipesc2_shannon_hpi/report.md) (`V76` Thms 1–5)  
> **Standalone Deterministic Verifier:** [`verify_s4_bipesc2_flux_hpi.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave15_s4_ch3_bipesc2_flux_and_hpi/verify_s4_bipesc2_flux_hpi.py) — zero external symbolic dependencies, `np.seterr(all="raise")`, verified via `python -u -B -W error` (**`EXIT=0`, `0` warnings, `2.94s` runtime**, zero `__pycache__/`).

---

## Executive Summary & Exact Pass/Fail Verdict Table

Wave 15 Slot 4 executed both mandatory Day-1 kill-tests (**Test 4A** & **Test 4B**) and delivered **three new unconditional, all-$n$, Lean-ready generic DATG closure theorems** alongside **two exact zero-float refutations of tempting global relaxations** (killing stationary-flux averaging on unweighted `QFree(3)` AND bare-$\Omega_3$ Donsker–Varadhan log-ratio on `QFree(3)` sawtooths before any proof effort was wasted on them):

| # | Test / Theorem | Verdict | Exact Certified Result | Strategic Impact on Unrestricted `LiteralCH3` |
| :--- | :--- | :---: | :--- | :--- |
| **Test 4A (Fork 1)** | **Stationary-Flux Average $\Phi_{\mathrm{flux}}^{\mathrm{bip}} \ge 2$ & $\Phi_{\mathrm{flux}}^{\mathrm{PB2}} \ge 2$ on `QFree(3)`** + **Thm 4.2A (All Power Laws $\alpha \in \mathbb{R}$)** | **`[DISPROVED — EXACT Q]`** | **Refuted on unweighted SC `QFree(3)`:** `C_4[TT_2]` (`8v`): $\Phi_{\mathrm{flux}}^{\mathrm{bip}} = \mathbf{12/7} < 2$; `C_4[TT_3]` (`12v`): $\Phi_{\mathrm{flux}}^{\mathrm{bip}} = \mathbf{65/37} < 2$, $\Phi_{\mathrm{flux}}^{\mathrm{PB2}} = \mathbf{73/37} < 2$; `C_4[TT_4]` (`16v`): $\mathbf{952/533}$ & $\mathbf{1042/533} < 2$; **verified PRIME `36v` `C_4[TT_9]`-halfdel:** $\Phi_{\mathrm{flux}}^{\mathrm{PB2}} = \mathbf{15662095/7873417} \approx 1.9892 < 2$, $\Phi_{\mathrm{flux}}^{\mathrm{bip}} = 1.9126 < 2$! **Thm 4.2A:** Every fixed power $\pi_v / (d^+(v))^\alpha$ ($\forall \alpha \in \mathbb{R}$) fails on $C_{3k+1}^{1..k}[TT_m]$ for $k \ge \max(1, \lceil\alpha\rceil + 2)$ (exact limit $\frac{2}{\log 2} - 1 \approx 1.8854 < 2$ at $k = 1, \alpha = 1$). | Decisively resolves Test 4A's fork: global stationary-flux averaging (even for `PB(2)`, and for ALL powers $\alpha \in \mathbb{R}$) **fails** on `QFree(3)` because the upper $\frac{2}{3}$ of any $TT_m$ drags the average below $2$. Proofs must target existential local-sink/atom/extremal vertices. |
| **Test 4A (Fork 2)** | **Existential Adaptive-$\theta$ `(BIP-ESC-2)` & Uniform-Time Shannon `(2.1)`** | **`[SURVIVES 100%]`** | **`0` violations** across `2,796` prime surgical opposing-$\theta^*$ `TwoEar × TT_m` / `C_4` hybrid evals (`n = 12..60`, $10^6:1$ weights), `D70` cyclic-$I_D$, sawtooth `S_3`, and `648` joint graph+weight `QFree(3)` SA evals (`min Adap-BIP = 1.000000`, `min Shannon(2.1) = 1.172490`). | Confirms Existential Adaptive-$\theta$ `(BIP-ESC-2)` and Uniform-Time Shannon `(2.1)` remain 100% unrefuted on prime non-`TT-free` `QFree(3)`. |
| **Test 4B** | **Non-Sawtooth High-Out-Degree Funnel-Into-Core Attack on $q = 3, \beta = 0$ $H(\pi) \ge \log(3\delta^+ + 1)$** | **`[SURVIVES 100%]`** | **`0` violations** across `1,106` deterministic Sink-TT / $2d$-funnel concentrators & targeted funnel-into-core SA evals ($d \in \{3..12\}$, $n = 3d+2..3d+15$, exact GTH on all records): **`min = +0.00739832 > 0`** (attained at $d = 12, k = 1$ leak). | Confirms $q = 3, \beta = 0$ $H(\pi) \ge \log(3\delta^+ + 1)$ withstands aggressive non-sawtooth core-skewing funnels. |
| **Target 4.1 (`Thms C3-B2.1` & `4.1A–D`)** | **Fixed-$\theta = \frac{1}{2}$ Certification + 2-Level Iterated Submodular In-Atom Peeling ($\kappa \ge d - 2$ & Weighted-Regular)** | **`[PROVED — LEAN-READY]`** | **(i)** Certifies exact `Fraction` `9135/9152 < 1` across `6v`/`12v`/`18v`/`1,154v` (`Thm C3-B2.1`). **(ii)** Upgrades `Thm C3-B2.2` ($\kappa = d - 1$) to **zero assumption on $n$** via $O_{D'}(v^*) \cap \partial^-(Y) = \emptyset$, and extends to **ALL weighted $d$-regular `QFree(3)`** ($\Delta_w(v^*) \le c_w^* - \kappa_w$). **(iii)** **NEW `Thm 4.1D` (10-line 2-level peeling $Z^* \subsetneq A^*$):** unconditionally closes **ALL strongly connected $d$-regular `QFree(3)` digraphs with $\kappa(D) \ge d - 2$** to exact zero-deficiency Rényi-$\infty$ `HallPred`, `(BIP-ESC-2)`, & $|V| \ge 3d + 1$! | Doubles the connectivity reach of submodular atom closure ($\kappa = d \to d - 1 \to d - 2$) with zero `TT-free`, acyclicity, vertex-transitivity, or $n$-floor hypotheses. |
| **Target 4.2 (`Thm 4.2B`)** | **3-Partite Triangle-Free Full `3.0000` `LiteralCH3` Lift (Beyond `V76` Thm 5C's `2.7500`!)** | **`[PROVED — ZERO-CALC]`** | **10-line zero-calculus, zero-induction proof:** For **EVERY** strongly connected weighted `QFree(3)` digraph $(D, w)$ whose $v^* \in \arg\max \psi_u$ has locally `TT`-free $D[I_D(v^*)]$ and $D[O_D(v^*)]$ ($\omega \le 2$ — **arbitrary $\ge 4$-cycles in BOTH $I_D(v^*)$ and $O_D(v^*)$, and arbitrary $\Theta(n^3)$ TTs everywhere else!**): **$\|V(D)\|_w \ge 3\delta_w^+(D) + \frac{1}{2} w_{v^*} > 3\delta_w^+(D)$** (unweighted **$|V| \ge 3\delta^+ + 1$** exact!). Certified by **54/54 strictly positive monomials** (`min coeff = 2`, `0` negative!). | Breaks straight past `V76` Thm 5C's `11/4 = 2.7500` wall to **full `3.0000` (`LiteralCH3`)** via a 2-line Shifted Bilinear Motzkin–Straus lemma + pointwise 3-partite triangle-free coupling. |
| **Target 4.3 (`Thms 4.3A–C`)** | **Donsker–Varadhan $\pi$-Invariant Kernel Closure of ALL $H[TT_{s_a}]$ + `91v` Bare-$\Omega_3$ vs. $\Omega_3^{\mathrm{twin}}$ Separation** | **`[PROVED + 91v KILL]`** | **(4.3A)** 1-line $\pi$-invariant kernel identity $H(\pi) \ge H(Q \mid \pi)$ (4-line proof of `TT-free` `QFree(3)` $H(\pi) \ge \log(3\delta^+ + 1)$). **(4.3B)** **NEW unconditional all-$n$, arbitrary-irregularity, $\Theta(n^3)$-`TT`-dense theorem:** closes **ALL** $D = H[TT_{s_0}, \dots, TT_{s_{m-1}}]$ over **ANY** `TT`-free `QFree(3)` base $H$ and **ANY** $s_a \in \mathbb{Z}_{>0}$ via lazy block-lifted kernel $Q_D$, exact telescoping harmonic $\pi$, Midpoint Chebyshev, & 4 exact `0`-negative-monomial polynomial certificates! **(4.3C)** **DISPROVES** bare-$\Omega_3$ DV log-ratio on explicit **full unlumped `91v`, $29$-out-reg SC `QFree(3)` $L=10$ sawtooth** (`-8.30e-6 < 0`), while **twin-completed $\Omega_3^{\mathrm{twin}}$** passes (`+0.032514 > 0`, `0` SA viols!). | Proves the first all-$n$ arbitrary-irregularity dense-`TT` $H(\pi) \ge \log(3\delta^+ + 1)$ closure theorem, AND mirrors `V75`'s `UNIF-TWIN-q` lesson: twin completion $\Omega_3^{\mathrm{twin}}$ is strictly load-bearing for $H(\pi)$ Donsker–Varadhan bounds too! |

---

## Section 1: Mandatory Day-1 Brutal Kill-Tests (`Test 4A` & `Test 4B`)

### 1.1 Test 4A (`Test B2-Day1-A`) — Exact Refutation of Stationary-Flux Averaging on Unweighted `QFree(3)` vs. 100% Survival of Existential Adaptive `(BIP-ESC-2)`

Let $(D = (V, A), w)$ be strongly connected with weighted random walk $P_{uv} = \frac{A_{uv} w_v}{d_w^+(u)}$, stationary distribution $\pi \in \Delta_V$, and stationary-flux average
$$\Phi_{\mathrm{flux}}^{\mathrm{bip}}(D, w) \;:=\; \sum_{v \in V} \frac{\pi_v}{d_w^+(v)}\,\mathcal{E}_{\mathrm{bip}}^{(2)}(v; D, w), \qquad \Phi_{\mathrm{flux}}^{\mathrm{PB2}}(D, w) \;:=\; \sum_{v \in V} \frac{\pi_v}{d_w^+(v)}\,\bigl|B_2^-(v)\bigr|_w.$$
*(First, a clean algebraic observation: while $\sum_v \frac{\pi_v}{d_w^+(v)} d_w^+(v) = 1$, in general $\sum_v \frac{\pi_v}{d_w^+(v)} d_w^-(v) \ne 1$; instead, by time-reversed KL telescoping $\sum_v \pi_v \log\frac{d_w^-(v)}{d_w^+(v)} = \sum_v \pi_v D_{\mathrm{KL}}(P^*(v,\cdot) \| U^-(v,\cdot)) \ge 0$, so $\sum_v \frac{\pi_v}{d_w^+(v)} d_w^-(v) \ge 1$ holds with nonnegative excess. Despite that favorable first-order excess, dense transitive tournaments shatter global averaging!)*

#### Theorem 4.2A `[PROVED — EXACT FRACTION + ANALYTIC]` (Refutation of Stationary-Flux & All Power-Law Flux Averages on Unweighted `QFree(3)`)

1. **Exact Zero-Float `Fraction` Refutations (Unweighted Strongly Connected `QFree(3)`, Suite 1A):**
   - On **`8`-vertex $C_4[TT_2]$**: $\Phi_{\mathrm{flux}}^{\mathrm{PB2}} = 2$ (tight), while **$\Phi_{\mathrm{flux}}^{\mathrm{bip}} = \frac{12}{7} \approx 1.714286 < 2$**.
   - On **`12`-vertex $C_4[TT_3]$**: **$\Phi_{\mathrm{flux}}^{\mathrm{PB2}} = \frac{73}{37} \approx 1.972973 < 2$** and **$\Phi_{\mathrm{flux}}^{\mathrm{bip}} = \frac{65}{37} \approx 1.756757 < 2$**.
   - On **`16`-vertex $C_4[TT_4]$**: **$\Phi_{\mathrm{flux}}^{\mathrm{PB2}} = \frac{1042}{533} \approx 1.954972 < 2$** and **$\Phi_{\mathrm{flux}}^{\mathrm{bip}} = \frac{952}{533} \approx 1.786116 < 2$**.
   - On **verified PRIME `36`-vertex $C_4[TT_9]$ minus half-matching** (deleting arcs $(9b + i) \to (9(b+1) + i)$ for $b \in \{0, 2\}$ and $i \in \{0, \dots, 7\}$, certified `is_prime_digraph == True`, `is_qfree(A, 3) == True`, `is_sc == True`):
     $$\Phi_{\mathrm{flux}}^{\mathrm{PB2}} \;=\; \mathbf{\frac{15662095}{7873417}} \;\approx\; 1.989237 \;<\; 2, \qquad \Phi_{\mathrm{flux}}^{\mathrm{bip}} \;\approx\; \mathbf{1.912572} \;<\; 2!$$
2. **Universal Anti-Averaging Theorem for ALL Power-Law Flux Exponents $\alpha \in \mathbb{R}$:**
   On the unweighted strongly connected `QFree(3)` family $D_{k, m} := C_{3k+1}^{1..k}[TT_m]$ ($k \ge 1, m \ge 2$), each block vertex $i \in \{0, \dots, m - 1\}$ has $d^+(i) = km + (m - 1 - i)$, $|B_2^-(i)| = 2km + i$, and **exact telescoping stationary probability** $\pi_{(r, i)} \propto \frac{(k + 1)m}{(k + 1)m - i}$. Setting $u = k + t$ ($t = 1 - i/m \in [0, 1]$), $|B_2^-(i)| - 2 d^+(i) = m(1 - 3t) + O(1)$, so for **EVERY** fixed real exponent $\alpha \in \mathbb{R}$:
   $$\lim_{m \to \infty} \frac{\sum_{v \in V} \frac{\pi_v}{(d^+(v))^\alpha}\bigl(|B_2^-(v)| - 2 d^+(v)\bigr)}{\sum_{v \in V} \frac{\pi_v}{(d^+(v))^\alpha}\, d^+(v)} \;=\; \frac{\int_0^1 (1 - 3t)(k + t)^{-(\alpha + 1)}\,dt}{\int_0^1 (k + t)^{-\alpha}\,dt} \;=\; \frac{1}{k}\left(-\frac{1}{2} + \frac{\alpha + 1}{2k} + O(k^{-2})\right) \;<\; 0$$
   for all sufficiently large $k$ (in particular $k = \max(1, \lceil\alpha\rceil + 2)$, certified in Suite 1A for $\alpha \in \{1, 2, 3, 5\}$; at $k = 1, \alpha = 1$, exact closed-form limit $\lim_{m \to \infty} \Phi_{\mathrm{flux}}^{\mathrm{PB2}}(C_4[TT_m]) = \frac{2}{\log 2} - 1 \approx 1.885390 < 2$!). $\blacksquare$

*Structural Cause:* Inside $TT_m$, only the bottom one-third of vertices ($i \ge \frac{2}{3}m$, near the local sink) satisfy $|B_2^-| \ge 2 d^+$; the upper two-thirds have deficit $\approx -\frac{1}{2} m$, overpowering any global Markov power-law weight.

#### Existential Adaptive-$\theta$ `(BIP-ESC-2)` & Uniform-Time Shannon `(2.1)` Stress-Test (Suite 1B — `0` Violations)

While global averaging dies cleanly on `QFree(3)`, **existential** $\max_v \mathcal{E}_{\mathrm{bip}}^{(2)}(v; D, w) / (2 d_w^+(v)) \ge 1$ and Uniform-Time Shannon `(2.1)` survived **100%** across `2,796` prime surgical opposing-$\theta^*$ hybrid evaluations (`n = 12..60`, initialized from Carbon B's `9135/9152` weights crossed with opposing $250:1$ block gradients and evolved under $10^6:1$ weights), `D70` cyclic-$I_D$ $C_4[C_7^{1,2}]$, sawtooth `S_3`, and `648` active joint graph+weight `QFree(3)` SA evaluations:

| Prime Opposing-$\theta^*$ Hybrid (`QFree(3)`, $10^6:1$ wts) | Vertices $n$ | Min Adaptive `(BIP-ESC-2)` | Min Shannon `(2.1)` | Verdict |
| :--- | :---: | :---: | :---: | :---: |
| $\widetilde{H}_{12}$ base (prime girth-6 `TwoEar` cover) | `12` | `1.288696` | `1.172490` | **PASS** |
| $\widetilde{H}_{12}[TT_2\text{-mix}]$ prime surgical | `16` | `1.817612` | `2.384827` | **PASS** |
| $\widetilde{H}_{12}[TT_3\text{-mix}]$ prime surgical | `20` | `1.818748` | `1.748500` | **PASS** |
| $\widetilde{H}_{12}[TT_2\text{-all}]$ prime surgical | `24` | `1.683161` | `1.922393` | **PASS** |
| $\widetilde{H}_{12}[TT_3\text{-all}]$ prime surgical | `36` | `1.984518` | `2.077921` | **PASS** |
| $\widetilde{H}_{12}[C_4\text{-all}]$ prime surgical | `48` | `1.973083` | `1.972384` | **PASS** |
| $\widetilde{H}_{12}[TT_5\text{-all}]$ prime surgical | `60` | `2.126708` | `2.215131` | **PASS** |
| Joint Graph+Weight `QFree(3)` SA (`648` evals, $n \in \{10, 12, 16\}$) + `D70`/`S_3` | `10..30` | **`1.000000`** | `>= 1.000000` | **PASS (`0` viols)** |

---

### 1.2 Test 4B (`Test B2-Day1-B`) — High-Out-Degree Funnel-Into-Core Attack on $q = 3, \beta = 0$ $H(\pi) \ge \log(3\delta^+ + 1)$

We attacked $H(\pi) \ge \log(3\delta^+ + 1)$ across `1,106` non-sawtooth irregular strongly connected `QFree(3)` digraphs ($d \in \{3..12\}$, $n = 3d + 2..3d + 15$) built from a tight $(3d+1)$-core $C_{3d+1}^{1..d}$ plus $k \in \{1..14\}$ high-out-degree ($d^+ \le 2d + k - 1$) funnel vertices (both independent $2d$-funnels, single-feeder Sink-$TT_k$ funnels, all-$(d+1)$-feeder $A \Rightarrow TT_k \Rightarrow B$ concentrators, and targeted funnel-focused SA with exact subtraction-free GTH stationary solves on every record):
- **Verdict: `[SURVIVES 100%]`** — `0` violations! Global minimum exact-GTH gap: **`+0.00739832 > 0`** (attained at $d = 12, k = 1$: a single tiny-mass funnel vertex of stationary mass $\pi_f = O(d^{-2})$ contributes $+\pi_f \log(1/\pi_f) = \Theta(\frac{\log d}{d^2})$ entropy while skewing the core by only $O(d^{-4})$ KL divergence; larger multi-feeder concentrators dump more probability mass onto the extra vertices and widen the gap!).

---

## Section 2: Target 4.1 — `Thm C3-B2.1` Certification & 2-Level Iterated Submodular Hamidoune In-Atom Peeling (`Theorems 4.1A–D`)

### 2.1 Exact Certification of `Thm C3-B2.1` (Suite 3A)

In Suite 3A of [`verify_s4_bipesc2_flux_hpi.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave15_s4_ch3_bipesc2_flux_and_hpi/verify_s4_bipesc2_flux_hpi.py), we independently certified Carbon B's exact zero-float `Fraction` all-girth refutation of fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)`: on `6v` `TwoEar(3, 4)` (`QFree(2)`), `12v` girth-6 $\widetilde{H}_{12}$ (`QFree(5)`), `18v` girth-9 $\widetilde{H}_{18}$ (`QFree(8)`), and the `1,154`-vertex unweighted blowup of $\widetilde{H}_{12}$ ($w = (63, 202, 88, 42, 125, 57)$ lifted across sheets), fixed-$\theta = \frac{1}{2}$ `(BIP-ESC-2)` hits exact **$\frac{9135}{9152} \approx 0.99814248 < 1$**, while Adaptive-$\theta$ `(BIP-ESC-2)` scores $\ge \frac{2000}{1509} \approx 1.325381 > 1$ and Uniform-Time Shannon `(2.1)` scores $1.150109 > 1$.

### 2.2 Submodular Hamidoune In-Atom Peeling (`Theorems 4.1A–D` — Closing ALL $\kappa(D) \ge d - 2$ & Weighted-Regular Atoms!)

Recall for any weighted oriented (`QFree(2)`) digraph $(D = (V, A), w)$, the 1-line Boundary–Hall Identity (`V76` Thm 2): for every $v \in V$ and $X \subseteq I_D(v)$, setting $Y := \{v\} \cup X$,
$$w\bigl(N_{S_D^-(v)}^-(X)\bigr) - w(X) \;=\; w\bigl(\partial^-(Y)\bigr) - d_w^-(v), \tag{BHI}$$
and unconditional pointwise cut submodularity `(CUT-SUBMOD)`: $w(\partial^-(A \cap B)) + w(\partial^-(A \cup B)) \le w(\partial^-(A)) + w(\partial^-(B))$ ($\forall A, B \subseteq V$). A subset $U \subseteq V$ is a **strict in-fragment** if $U \ne \emptyset$ and $U \cup \partial^-(U) \subsetneq V$.

#### Key Elimination Lemma (`No-n-Floor Lemma` — Eliminating `Thm C3-B2.2`'s $n \ge 3d - 1$ Hypothesis!)
> **Lemma 4.1 (`QFree(3)` Disjointness of $O_{D'}(v)$ from $\partial^-(Y)$):** Let $(D', w)$ be a weighted $d$-regular (`d_w^+ = d_w^- = d`) `QFree(3)` digraph, let $A \subseteq V$ be a strict in-fragment with $c := w(\partial^-(A)) < d$ and $w(A) \le w(B)$ (where $B := V \setminus (A \cup \partial^-(A))$), let $v \in A$, $X \subseteq I_{D'}(v)$, $Y := \{v\} \cup X$, and let $W \subseteq A \cup Y$ be ANY subset satisfying $w(\partial^-(W)) \le c$. Then **$W \cup \partial^-(W) \subsetneq V$ STRICTLY** (i.e., $W$ is automatically a strict in-fragment, with **ZERO lower bound on $w(V)$ or $n$**!).

*Proof (4 lines):* Suppose for contradiction that $W \cup \partial^-(W) = V$. Since $v \in A$ and every $x \in X$ has $x \to v \in A$, we have $W \subseteq A \cup Y \subseteq A \cup \partial^-(A)$, so $B \cap W = \emptyset$, forcing $B \subseteq \partial^-(W)$. Because $B$ has zero arcs into $A$, every $b \in B$ must have an arc into $W \setminus A \subseteq Y$, so $B \subseteq \partial^-(Y)$. On the other hand, by `QFree(3)` (no 2-cycle $v \to z \to v$ and no 3-cycle $v \to z \to x \to v$ for $x \in X \subseteq I_{D'}(v)$), **$O_{D'}(v) \cap (Y \cup \partial^-(Y)) = \emptyset$**, hence $O_{D'}(v) \cap B = \emptyset$, i.e. $O_{D'}(v) \subseteq A \cup \partial^-(A)$. Since $\{v\}, I_{D'}(v), O_{D'}(v)$ are pairwise disjoint subsets of $A \cup \partial^-(A)$ (`QFree(2)`),
$$w_{v} + 2d \;\le\; w(A) + c \quad\Longrightarrow\quad 2d + w_v - c \;\le\; w(A) \;\le\; w(B) \;\le\; w(\partial^-(W)) \;\le\; c \quad\Longrightarrow\quad 2c \;\ge\; 2d + w_v \;>\; 2d,$$
contradicting $c < d$! $\blacksquare$

#### Theorems 4.1A–C `[PROVED — LEAN-READY]` (Global Minimum-Fragment & Weighted-Regular Submodular Deficiency Ceiling)
Let $(D, w)$ be **ANY** finite weighted $d$-regular (`d_w^+ = d_w^- = d`) `QFree(3)` digraph with weighted connectivity $\kappa_w(D) := \min\{w(\partial^-(U)) : U \text{ strict in-fragment}\}$.
1. If $\kappa_w(D) = d$, then `HallPred` ($\Delta_w = 0$) and Rényi-$\infty$ `(BIP-ESC-2)` hold at **every** $v \in V$.
2. If $\kappa_w(D) < d$, let $\mathcal{G}_{< d}$ be all strict in-fragments of $D$ or $D^{\mathrm{rev}}$ with $w(\partial^-(U)) < d$, and choose a global minimum-$w$-weight $U^* \in \mathcal{G}_{< d}$ (in $D' \in \{D, D^{\mathrm{rev}}\}$), which automatically satisfies $w(U^*) \le w(B^*)$ ($B^* := V \setminus (U^* \cup \partial^-(U^*))$). Set $c_w^* := w(\partial^-(U^*)) \in [\kappa_w, d)$. By weighted `QFree(2)` averaging inside $U^*$ (where $\delta_w^-(D'[U^*]) \ge d - c_w^* > 0$), pick $v^* \in U^*$ with $w(I_{D'}(v^*) \cap U^*) \le \frac{w(U^*) - w_{v^*}}{2} < w(U^*) - w_{v^*}$. Then for **every** $X \subseteq I_{D'}(v^*)$, its weighted Hall deficiency $\Delta_w(X) := w(X) - w(N_{S_{D'}^-(v^*)}^-(X))$ satisfies:
   $$\Delta_w(X) \;\le\; c_w^* - \kappa_w(D)!$$
   *(Proof in 4 lines: If $\Delta_w(X) > 0$, then $Y := \{v^*\} \cup X$ satisfies $w(\partial^-(Y)) = d - \Delta_w$ by `(BHI)`. Since $\emptyset \ne U^* \cap Y \subsetneq U^*$ is a strict in-fragment strictly lighter than $U^*$, strict minimality of $U^*$ in $\mathcal{G}_{< d}$ gives $w(\partial^-(U^* \cap Y)) \ge d$. By `(CUT-SUBMOD)`, $w(\partial^-(U^* \cup Y)) \le c_w^* + (d - \Delta_w) - d = c_w^* - \Delta_w < c_w^*$. By Lemma 4.1, $U^* \cup Y$ is a strict in-fragment, so $c_w^* - \Delta_w \ge \kappa_w(D)$, i.e. $\Delta_w \le c_w^* - \kappa_w(D)$! $\blacksquare$)*
3. **Unconditional Corollaries (Zero Discreteness & Zero $n$-Floor):**
   - **Weighted-Regular Closure:** Whenever $c_w^* = \kappa_w(D)$ (e.g. minimum-weight $(< d)$-fragment is a $\kappa_w$-atom, arbitrary real weights $w \in \mathbb{R}_{>0}^V$!), exact weighted `HallPred` ($\Delta_w = 0$), Rényi-$\infty$ `(BIP-ESC-2)`, and $|V|_w \ge w_{v^*} + 3d$ hold at $v^*$!
   - **Unweighted $\kappa(D) = d - 1$ (`Thm C3-B2.2` Upgraded):** Every unweighted $d$-regular `QFree(3)` digraph with $\kappa(D) = d - 1$ automatically has $c^* = d - 1 = \kappa$, closing `HallPred`, Rényi-$\infty$ `(BIP-ESC-2)`, and $|V| \ge 3d + 1$ with **ZERO assumption on $n$**!
   - **General Unweighted $\kappa(D) < d$:** Taking a minimum-size $\kappa$-atom $A^*$ instead of $U^*$ yields $|\partial^-(A^* \cap Y)| \ge \kappa + 1$, giving $\Delta(v^*) \le d - \kappa - 1$ unconditionally for **all** $\kappa \in \{1, \dots, d - 1\}$!

#### Theorem 4.1D `[PROVED — LEAN-READY]` (2-Level Iterated Submodular In-Atom Peeling: Unconditional Rényi-$\infty$ Closure of ALL $\kappa(D) \ge d - 2$ $d$-Regular `QFree(3)` Digraphs!)

> **Theorem 4.1D (`all_kappa_ge_d_minus_2_regular_QFree3_HallPred`):** Let $D = (V, A)$ be **ANY** finite strongly connected unweighted $d$-regular `QFree(3)` digraph ($d \ge 1$) with strong vertex-connectivity $\kappa(D) \ge d - 2$ (**ZERO `TT-free`, ZERO acyclicity, ZERO vertex-transitivity, and ZERO assumption on $n$!**). Then there exists $D' \in \{D, D^{\mathrm{rev}}\}$ and a vertex $v^* \in V$ satisfying exact zero-deficiency Hall matching (`HallPred`) on $E_{\mathrm{esc}, D'}(v^*)$, closing Rényi-$\infty$ `(BIP-ESC-2)` ($V_{\mathrm{esc}}^{(\infty)}(v^*; \frac{1}{2}) = 2d$), `PB(2)`, and **`LiteralCH3` ($|V| \ge 3d + 1$)** unconditionally!

*Complete 10-Line Proof:*
If $\kappa(D) \ge d - 1$ (which holds automatically for $d \in \{1, 2\}$ since $D$ is strongly connected $\implies \kappa \ge 1$), `V76` Thm 2 and Theorem 4.1B close it. Assume $d \ge 3$ and $\kappa(D) = d - 2 \ge 1$.
1. Pick $D' \in \{D, D^{\mathrm{rev}}\}$ having a minimum-cardinality strict $(d - 2)$-in-fragment $A^*$ with $|A^*| \le |B^*|$ ($B^* := V \setminus (A^* \cup \partial^-(A^*))$). Every nonempty proper subset $Z \subsetneq A^*$ is a strict in-fragment strictly smaller than $A^*$, hence $|\partial^-(Z)| \ge d - 1$.
2. Define the level-2 sub-fragment family $\mathcal{F}(A^*) := \{Z \subsetneq A^* : Z \ne \emptyset,\; |\partial^-(Z)| = d - 1\}$.
   - **Case 1 ($\mathcal{F}(A^*) = \emptyset$):** Every nonempty proper $Z \subsetneq A^*$ has $|\partial^-(Z)| \ge d$. Since $\delta^-(D'[A^*]) \ge 2$ and `QFree(3)`, $|A^*| \ge 7$; pick $v^* \in A^*$ with $|I_{D'}(v^*) \cap A^*| \le |A^*| - 2$. If Hall fails for $X \subseteq I_{D'}(v^*)$, $Y := \{v^*\} \cup X$ has $|\partial^-(Y)| \le d - 1$ (`(BHI)`), $\emptyset \ne A^* \cap Y \subsetneq A^*$ has $|\partial^-(A^* \cap Y)| \ge d$, so `(CUT-SUBMOD)` yields $|\partial^-(A^* \cup Y)| \le (d - 2) + (d - 1) - d = d - 3 < \kappa$, contradicting Lemma 4.1 (which guarantees $A^* \cup Y$ is a strict in-fragment!).
   - **Case 2 ($\mathcal{F}(A^*) \ne \emptyset$):** Let $Z^* \in \mathcal{F}(A^*)$ have **minimum cardinality** ($|\partial^-(Z^*)| = d - 1$). Every $u \in Z^*$ has $d_{Z^*}^-(u) \ge 1$, so by `QFree(3)`, $|Z^*| \ge 4$.
3. Define $Z_0 := \{v \in Z^* : |I_{D'}(v) \cap Z^*| \le |Z^*| - 2\}$. Because $D'[Z^*]$ is oriented (`QFree(2)`), at most one vertex $v_{\mathrm{sink}} \in Z^*$ can have in-degree $|Z^*| - 1$ inside $Z^*$; thus $|Z_0| \ge |Z^*| - 1 \ge 3$ ($Z_0 \ne \emptyset$), and if $v_{\mathrm{sink}}$ exists then $c \to v_{\mathrm{sink}}$ for every $c \in Z_0$.
4. Suppose for contradiction that Hall fails at **every** $v \in Z_0$: for each $v \in Z_0$, choose $X_v \subseteq I_{D'}(v)$ with $|N_{S_{D'}^-(v)}^-(X_v)| < |X_v|$, and set $Y_v := \{v\} \cup X_v$ ($|\partial^-(Y_v)| \le d - 1$ by `(BHI)`).
5. Because $v \in Z^* \cap Y_v$ and $|Z^* \cap Y_v| \le 1 + |I_{D'}(v) \cap Z^*| \le |Z^*| - 1$, we have $\emptyset \ne Z^* \cap Y_v \subsetneq Z^* \subsetneq A^*$. By strict minimality of $A^*$ and $Z^*$, **$|\partial^-(Z^* \cap Y_v)| \ge d$**.
6. Setting $W_v := Z^* \cup Y_v \subseteq A^* \cup Y_v$, `(CUT-SUBMOD)` yields $|\partial^-(W_v)| \le (d - 1) + (d - 1) - d = d - 2 = \kappa$. By **Lemma 4.1** (with $A = A^*$, $c = d - 2$), $W_v$ is a strict in-fragment, so $|\partial^-(W_v)| = d - 2$.
7. Apply `(CUT-SUBMOD)` a second time to $A^*$ and $W_v$: note $Z^* \subseteq A^* \cap W_v \subseteq A^*$. If $A^* \cap W_v \subsetneq A^*$ strictly, then $|\partial^-(A^* \cap W_v)| \ge d - 1$ gives $|\partial^-(A^* \cup W_v)| \le (d - 2) + (d - 2) - (d - 1) = d - 3 < \kappa$, contradicting Lemma 4.1 (since $A^* \cup W_v = A^* \cup Y_v$). Hence **$A^* \subseteq W_v = Z^* \cup Y_v$**, i.e., **$A^* \setminus Z^* \subseteq X_v \subseteq I_{D'}(v)$**!
8. Since $v \in Z_0$ was arbitrary, **every** $u \in R^* := A^* \setminus Z^*$ ($R^* \ne \emptyset$) satisfies $u \to v$ for **all** $v \in Z_0$. By `QFree(2)`, zero arcs go from $Z_0$ to $R^*$. If $v_{\mathrm{sink}} \in Z^* \setminus Z_0$ exists, pick any $c \in Z_0$: then $u \to c \to v_{\mathrm{sink}}$, so by `QFree(3)`, $v_{\mathrm{sink}} \not\to u$! Thus **zero arcs go from all of $Z^*$ to $R^*$**.
9. Consequently, $\partial^-(R^*) \subseteq \partial^-(A^*)$, so $|\partial^-(R^*)| \le d - 2$ and $R^* \cup \partial^-(R^*) \subseteq A^* \cup \partial^-(A^*) \subsetneq V$. Because $\emptyset \ne R^* \subsetneq A^*$, this contradicts the strict minimality of $|A^*|$! $\blacksquare$

*(Verified in Suite 3B across `C_4[C_4]` (`16v, d=5, \kappa=d-1`), `C_4[C_7^{1,2}]` (`28v, d=9, \kappa=d-2`), `C4-alt(C7^12, I5)` (`24v, d=7, \kappa=d-2`, where cut vertices in $I_5$ have Hall deficiency `2` while every atom vertex has exact deficiency `0`!), and irregular-atom `IrregAtom-38v` (`38v, d=10, \kappa=d-2`, cut vertices deficiency `1`, atom vertices exact `0`!).)*

---

## Section 3: Target 4.2 — Exact Full `3.0000` (`LiteralCH3`) Lift Beyond `V76` Thm 5C (`2.7500`) via 3-Partite Triangle-Freeness

`V76` Theorem 5C stalled at $\frac{11}{4} = 2.7500$ for cyclic locally-`TT`-free $I_D(v^*)$ because it ignored the **3-partite directed-triangle-free constraint** across $I_D(v^*) \times O_D(v^*) \times S_D^-(v^*)$ ($y \to z \to x \to y$ forbidden by `QFree(3)`!). Enforcing that constraint pointwise for every $y \in I_D(v^*)$ together with a 2-line Shifted Bilinear Motzkin–Straus lemma lifts `2.7500` straight to **full `3.0000` (`LiteralCH3`)** with **ZERO calculus and ZERO induction**!

### Lemma 4.2 (2-Line Shifted Bilinear Motzkin–Straus on $K_3$-Free Oriented Graphs)
Let $H = (I, A_I)$ be any oriented graph whose underlying undirected graph is $K_3$-free ($\omega(H) \le 2$), let $u, \delta \in \mathbb{R}_{\ge 0}^I$ with $\sum_{y \in I} u_y = x$ and $\sum_{y \in I} \delta_y = e \ge 0$, and let $c_1 > 0, c_2 \ge 0$. Then:
$$c_1 \sum_{y' \to y \text{ in } H} u_{y'} u_y \;+\; c_2 \sum_{y' \to y \text{ in } H} u_{y'} \delta_y \;\le\; \frac{(c_1 x + c_2 e)^2}{4 c_1}.$$

*Proof (2 lines):* Set $z_y := c_1 u_y + c_2 \delta_y \ge 0$ ($\sum_{y \in I} z_y = c_1 x + c_2 e$). On every directed arc $y' \to y$ of $H$, expanding $z_{y'} z_y = (c_1 u_{y'} + c_2 \delta_{y'})(c_1 u_y + c_2 \delta_y) \ge c_1(c_1 u_{y'} u_y + c_2 u_{y'} \delta_y)$ and applying standard Motzkin–Straus ($\sum_{y' \to y} z_{y'} z_y \le \frac{1}{4}(\sum z_y)^2$ on $K_3$-free $H$) yields the inequality immediately! $\blacksquare$

### Theorem 4.2B `[PROVED — ZERO-CALCULUS, 54-MONOMIAL CERTIFICATE]` (Full `3.0000` `LiteralCH3` Closure for Locally-`TT`-Free $D[I_D(v^*)]$ & $D[O_D(v^*)]$)

Let $(D = (V, A), w)$ be **ANY** finite strongly connected weighted `QFree(3)` digraph ($w \in \mathbb{R}_{>0}^V$, $d := \delta_w^+(D) > 0$), and let $v^* \in \arg\max_{u \in V} \psi_u$ ($\psi_u := \frac{\pi_u}{w_u d_w^+(u)}$). Assume both $D[I_D(v^*)]$ and $D[O_D(v^*)]$ are locally `TT`-free (i.e. $\omega(D[I_D(v^*)]) \le 2$ and $\omega(D[O_D(v^*)]) \le 2$ — **allowing arbitrary directed cycles $C_4, C_5, C_6, \dots$ in BOTH $I_D(v^*)$ and $O_D(v^*)$, and arbitrary $\Theta(n^3)$ transitive tournaments everywhere else: across $I_D \to O_D$, $O_D \to S_D^-$, $S_D^- \to I_D$, and inside $S_D^- \cup R$!**). Then:
$$\bigl|V(D)\bigr|_w \;\ge\; 3\,\delta_w^+(D) + \frac{1}{2}\, w_{v^*} \;>\; 3\,\delta_w^+(D),$$
and in particular for every unweighted `QFree(3)` digraph satisfying the same hypothesis, **$|V(D)| \ge 3\,\delta^+(D) + 1$** (`LiteralCH3` exact!).

*Complete 10-Line Proof:*
Partition $V = \{v^*\} \sqcup I \sqcup O \sqcup S \sqcup R$ (all five pairwise disjoint by `QFree(3)`), where $I := I_D(v^*)$, $O := O_D(v^*)$, $S := S_D^-(v^*) = B_2^-(v^*) \setminus I$. Normalize by $d$: $w_0 := w_{v^*} / d > 0$, $x := w(O)/d \ge 1$, $a := w(I)/d$, $g := w(S)/d \ge 0$, $r := w(R)/d \ge 0$, $S_{\mathrm{tot}} := |V|_w / d = w_0 + a + x + g + r$. Set $q_u := \psi_u / \psi_{v^*} \in (0, 1]$, $\tilde{w}_y := w_y / d$, $u_y := \tilde{w}_y q_y$, $\delta_y := \tilde{w}_y - u_y \ge 0$ for $y \in I$ (note $\sum_{y \in I} u_y = x$, $\sum_{y \in I} \tilde{w}_y = a \ge x$, so $e := a - x = \sum_{y \in I} \delta_y \ge 0$).
1. **Degenerate & immediate cases:** If $g = 0$, `V76` Thm 5C gives $a \ge \frac{x}{0 + x/4} = 4$, so $S_{\mathrm{tot}} > 5 > 3 + \frac{1}{2} w_0$. If $a + x + g > 3$, immediately $S_{\mathrm{tot}} = w_0 + (a + x + g) + r > 3 + w_0 > 3 + \frac{1}{2} w_0$. Hence assume **$g > 0$** and **$a + x + g \le 3$** (write $u := x - 1 \ge 0$, $t := 3 - a - x - g = 1 - 2u - e - g \ge 0$, so $2u + e + g + t = 1$).
2. **Density $p_{OS}$ from $O$'s out-degrees:** Every $z \in O$ has $O_D(z) \subseteq O \sqcup S \sqcup R$ (`QFree(3)`) and $d_w^+(z) \ge d$. Multiplying by $w_z / d^2$ and summing over $z \in O$, Motzkin–Straus on $K_3$-free $D[O]$ ($E_{OO}/d^2 \le \frac{1}{4} x^2$) gives:
   $$p_{OS} \;:=\; \frac{E_{OS}}{x g d^2} \;\ge\; \frac{x(1 - r) - \frac{1}{4} x^2}{x g} \;=\; \frac{1 - r - \frac{1}{4} x}{g}.$$
3. **Pointwise 3-partite triangle-free bound:** Fix any $y \in I$, and let $o_y := w(O_D(y) \cap O)/d$, $s_y := w(I_D(y) \cap S)/d$. Because `QFree(3)` forbids every 3-cycle $y \to z \to x' \to y$ ($(z, x') \in O \times S$), $A_{yz} + A_{zx'} + A_{x'y} \le 2$ holds everywhere; averaging over $O \times S$ against $(w_z / w(O)) \cdot (w_{x'} / w(S))$ gives **pointwise for every $y \in I$**:
   $$\frac{o_y}{x} \;+\; p_{OS} \;+\; \frac{s_y}{g} \;\le\; 2. \tag{PT-3}$$
4. **Substituting out-degree & stationarity at $y \in I$:** By `QFree(2)`, $w(O_D(y) \cap S)/d \le g - s_y$, so $o_y \ge 1 - w_0 - d_I^+(y) - (g - s_y) - r$ (where $d_I^+(y) := \sum_{y'' \in O_D(y) \cap I} \tilde{w}_{y''}$). Meanwhile, stationarity $d_w^+(y) q_y = \sum_{x' \to y} w_{x'} q_{x'}$ gives $s_y \ge q_y - d_{I, u}^-(y)$ (where $d_{I, u}^-(y) := \sum_{y' \in I_D(y) \cap I} u_{y'}$). Plugging $p_{OS}$, $o_y$, and $s_y$ into $x g \times (\text{PT-3})$ yields, pointwise for every $y \in I$:
   $$(x + g)\, q_y \;\le\; (x + g)\, d_{I, u}^-(y) \;+\; g\, d_I^+(y) \;+\; C(x, g, r, w_0),$$
   where $C(x, g, r, w_0) := g(g + r + w_0 - 1) + 2 x g - x(1 - r - \frac{x}{4})$.
5. **Multiplying by $u_y$, summing over $I$, Cauchy–Schwarz, & Lemma 4.2:**
   - LHS: $(x + g) \sum_{y \in I} u_y q_y = (x + g)\sum_{y \in I} \frac{u_y^2}{\tilde{w}_y} \ge (x + g)\frac{x^2}{x + e}$ (Cauchy–Schwarz).
   - Graph terms on RHS: summing $u_y\bigl((x + g) d_{I, u}^-(y) + g d_I^+(y)\bigr)$ over $y \in I$ gives
     $$(x + g)\sum_{y' \to y} u_{y'} u_y + g \sum_{y' \to y} u_{y'}(u_y + \delta_y) \;=\; (x + 2g)\sum_{y' \to y} u_{y'} u_y + g \sum_{y' \to y} u_{y'} \delta_y \;\le\; \frac{\bigl((x + 2g) x + g e\bigr)^2}{4(x + 2g)}$$
     by **Lemma 4.2** ($c_1 = x + 2g, c_2 = g$)!
   - Hence $\Delta := \frac{((x + 2g) x + g e)^2}{4(x + 2g)} + x \cdot C(x, g, r, w_0) - \frac{(x + g) x^2}{x + e} \ge 0$.
6. **Exact 54-monomial positive polynomial identity (Suite 4A):** Writing $r + w_0 = (S_{\mathrm{tot}} - 3) + t$ gives the exact algebraic identity $\Delta = \Delta_0(x, e, g) + x(x + g)(S_{\mathrm{tot}} - 3) - x^2 w_0$, where $\Delta_0 := \Delta|_{r = t,\, w_0 = 0}$. Substituting $S_1 := 2u + e + g + t = 1$ and $x = S_1 + u$, exact zero-float `Fraction` expansion (Suite 4A) verifies that
   $$-4(x + 2g)(x + e)\,\Delta_0 \;=\; P(u, e, g, t)$$
   is a homogeneous degree-5 polynomial in $(u, e, g, t) \ge 0$ with **54 out of 54 strictly positive integer coefficients** (`min coeff = 2`, `max coeff = 2700`, `0` negative monomials!). Hence $\Delta_0 \le 0$, forcing
   $$x(x + g)(S_{\mathrm{tot}} - 3) \;\ge\; x^2 w_0 \quad\Longrightarrow\quad S_{\mathrm{tot}} \;\ge\; 3 + \frac{x}{x + g}\, w_0 \;\ge\; 3 + \frac{1}{2}\, w_0$$
   (since $g \le 3 - 2x \le 1 \le x \implies \frac{x}{x + g} \ge \frac{1}{2}$)! For unweighted $D$ ($w \equiv 1$), $|V| \ge 3\delta^+ + \frac{1}{2} \implies |V| \ge 3\delta^+ + 1$. $\blacksquare$

---

## Section 4: Target 4.3 — Donsker–Varadhan $\pi$-Invariant Kernel Theory for $q = 3, \beta = 0$ $H(\pi)$ (`Theorems 4.3A–C`)

### 4.1 Theorem 4.3A `[PROVED — LEAN-READY]` (1-Line $\pi$-Invariant Kernel Decomposition `INV-ENT`)
For **ANY** finite strongly connected digraph $D$ with simple random walk $(P, \pi)$ and **ANY** Markov kernel $Q$ satisfying $\pi^\top Q = \pi^\top$:
$$H(\pi) \;=\; \sum_{v \in V} \pi_v H\bigl(Q(v, \cdot)\bigr) \;+\; \sum_{v \in V} \pi_v D_{\mathrm{KL}}\!\bigl(Q(v, \cdot) \,\|\, \pi\bigr) \;\ge\; \sum_{v \in V} \pi_v H\bigl(Q(v, \cdot)\bigr). \tag{INV-ENT}$$
*4-Line Corollary (`TT-Free` `QFree(3)` Closure):* Taking $Q_{\mathrm{BHG}} := \frac{1}{3\delta^+ + 1} I + \frac{\delta^+}{3\delta^+ + 1}(P^* + P + P^2)$ ($\pi^\top Q_{\mathrm{BHG}} = \pi^\top$ identically), on any `TT`-free `QFree(3)` digraph the four supports $\{v\}, I(v), O(v), S^+(v)$ are pairwise disjoint; time-reversal conservation $\mathbb{E}_\pi[H(P^*)] = \mathbb{E}_\pi[H(P)] = \mathbb{E}_\pi[\log d^+] \ge \log\delta^+$ and entropy concavity $\mathbb{E}_\pi[H(P^2)] \ge \mathbb{E}_\pi[\log d^+] \ge \log\delta^+$ yield $H(\pi) \ge \log(3\delta^+ + 1)$ immediately! $\blacksquare$

### 4.2 Theorem 4.3B `[PROVED — ALL n, ALL IRREGULARITY, DENSE TTs]` (Unconditional $H(\pi) \ge \log(3\delta^+ + 1)$ on ALL Transitive-Tournament Blowups $H[TT_{s_0}, \dots, TT_{s_{m-1}}]$)

> **Theorem 4.3B (`q3_beta0_hpi_TT_blowups_of_TTfree`):** Let $H = ([m], A_H)$ be **ANY** finite strongly connected `TT`-free `QFree(3)` digraph, and let $s_0, \dots, s_{m-1} \in \mathbb{Z}_{>0}$ be **ARBITRARY** positive integers (allowing arbitrary $10^6:1$ irregularity and $\Theta(n^3)$ transitive triangles!). Then the strongly connected `QFree(3)` digraph $D := H[TT_{s_0}, \dots, TT_{s_{m-1}}]$ satisfies
> $$H\bigl(\pi(D)\bigr) \;\ge\; \log\bigl(3\,\delta^+(D) + 1\bigr)$$
> unconditionally for **ALL** $H$ and **ALL** $(s_0, \dots, s_{m-1}) \in \mathbb{Z}_{>0}^m$!

*Complete Proof (Zero Gaps):*
Let $D_a := \sum_{b \in O_H(a)} s_b$ ($\delta := \delta^+(D) = \min_{a \in [m]} D_a \ge 1$), let $P_H(a, b) := A_{ab} s_b / D_a$ with stationary distribution $f \in \Delta_m$, and set $\phi_a := f_a / s_a$, $H_{\mathrm{diff}}(a) := \sum_{k = D_a + 1}^{D_a + s_a} \frac{1}{k}$, and $\lambda_a := \frac{D_a + s_a}{s_a} H_{\mathrm{diff}}(a) \ge 1$.
1. **Exact Finite-$s_a$ Telescoping Stationary Distribution:** Within block $a$ ($i \in \{0, \dots, s_a - 1\}$, $d^+(a, i) = D_a + s_a - 1 - i$), the unique stationary distribution is
   $$\pi(a, i) \;=\; M_a\, p_a(i), \qquad M_a \;=\; \frac{f_a \lambda_a}{Z}, \qquad p_a(i) \;=\; \frac{1}{(D_a + s_a - i)\, H_{\mathrm{diff}}(a)}$$
   (verified directly: external flux leaving block $c$ is $\frac{\phi_c (D_c + s_c)}{Z}\sum_{j=0}^{s_c - 1}\frac{1}{(D_c + s_c - j)(D_c + s_c - 1 - j)} = \frac{\phi_c s_c}{Z D_c} = \frac{f_c}{Z D_c}$ by exact telescoping, giving external influx $\frac{\phi_a}{Z}$ into every $(a, i)$, and internal recurrence $\pi(a, i + 1) = \pi(a, i)(1 + \frac{1}{D_a + s_a - 1 - i})$!).
2. **Lazy Block-Lifted $\pi$-Invariant Kernel $Q_D$:** Set $\theta := \frac{\delta}{3\delta + 1} \in [\frac{1}{4}, \frac{1}{3})$ and define
   $$Q_H(a, b) \;:=\; \left(1 - \frac{3\theta}{\lambda_a}\right)\mathbf{1}_{a = b} \;+\; \frac{\theta}{\lambda_a}\Bigl(P_H^*(a, b) + P_H(a, b) + P_H^2(a, b)\Bigr), \qquad Q_D\bigl((a, i), (b, j)\bigr) \;:=\; Q_H(a, b)\, p_b(j).$$
   Since $M_a \cdot \frac{\theta}{\lambda_a} = \frac{\theta}{Z} f_a$ cancels $\lambda_a$ identically, $M^\top Q_H = M^\top$ and $\pi^\top Q_D = \pi^\top$! Because $H$ is `TT`-free `QFree(3)`, the four supports $\{a\}, I_H(a), O_H(a), S_H^+(a)$ are pairwise disjoint. Applying `(INV-ENT)` with $\sum_a f_a H(P_H^*) = \sum_a f_a H(P_H) \le \sum_a f_a H(P_H^2)$ and $\sum_a f_a H(P_H) = \sum_a f_a \log(D_a / s_a)$ yields $H(\pi) \ge \sum_{a \in [m]} M_a\, F_\theta(\delta, D_a, s_a)$, where (writing $p := \frac{3\theta}{\lambda_a}$):
   $$F_\theta(\delta, D, s) \;:=\; -(1 - p)\log(1 - p) - p\log\frac{\theta}{\lambda} + p\log\frac{D}{s} + H(p_a).$$
3. **2-Line Reduction to $\delta = D$:** Dropping $p\log(D/\delta) \ge 0$ gives $F_\theta(\delta, D, s) - \log(3\delta + 1) \ge \Phi(\delta, D, s) := -(1 - p)\log\bigl((1 - p)(3\delta + 1)\bigr) + p\log(\lambda / s) + H(p_a)$. Writing $c := \frac{3\delta}{3\delta + 1} \in [\frac{3}{4}, \frac{3D}{3D + 1}]$ and $u := \frac{\lambda - c}{1 - c} \ge 1$, exact differentiation gives
   $$\frac{\partial \Phi}{\partial c} \;=\; \frac{1}{\lambda}\Bigl(\log u - (u - 1) - \log s\Bigr) \;\le\; 0,$$
   hence $\Phi(\delta, D, s) \ge \Phi(D, D, s)$ unconditionally! At $s = 1$, $\lambda = 1, H(p_a) = 0 \implies \Phi(D, D, 1) = 0$.
4. **4-Line Midpoint Chebyshev & 1-Line Hermite–Hadamard ($s \ge 2$):**
   - For $k \in \{D + 1, \dots, D + s\}$, set $w_k := \frac{1}{k}$, $u_k := \log(k + \frac{1}{2}) - \log(k - \frac{1}{2})$, and $a_k := \frac{1}{2}(\log(k + \frac{1}{2}) + \log(k - \frac{1}{2}))$. Both $a_k$ and $\frac{w_k}{u_k} = \frac{1/k}{\log((k+1/2)/(k-1/2))}$ are strictly increasing in $k$, while $\log k > a_k$ (concavity of $\log$); Chebyshev's sum inequality gives $\mathbb{E}_{p_a}[\log K] > \frac{\sum u_k a_k}{\sum u_k} = \frac{1}{2}\log\bigl((D + \frac{1}{2})(D + s + \frac{1}{2})\bigr)$, whence $H(p_a) > \log(\lambda s) - \frac{1}{2}\log T$ with $T := \frac{(D + s)^2}{(D + \frac{1}{2})(D + s + \frac{1}{2})}$.
   - Pairing $k = D + 1 + j$ with $k' = D + s - j$ ($j(s - 1 - j) \ge 0$) gives $H_{\mathrm{diff}} \le \frac{s}{2}(\frac{1}{D+1} + \frac{1}{D+s}) \implies \lambda \le \lambda_{\mathrm{ub}} := 1 + \frac{s - 1}{2D + 2}$, hence $v := \frac{1 + 3D(1 - 1/\lambda)}{s} \le v_{\mathrm{ub}} := \frac{3Ds - D + s + 1}{s(2D + s + 1)} \le \frac{3D + 1}{2D + s + 1}$.
   - Cauchy–Schwarz and right-Riemann comparison give $\lambda \ge \lambda_{\mathrm{lb}} := \max(\lambda_{\mathrm{cs}}, \lambda_{\mathrm{int}})$, where $\lambda_{\mathrm{cs}} := \frac{2(D + s)}{2D + s + 1}$ and $\lambda_{\mathrm{int}} := \frac{D + s}{s}\log\frac{D + s + 1}{D + 1}$.
   - Thus $\Phi(D, D, s) > -(1 - p)\log v_{\mathrm{ub}} + (1 + \frac{c}{\lambda_{\mathrm{lb}}})\log \lambda_{\mathrm{lb}} - \frac{1}{2}\log T$.
5. **Exact Zero-Negative-Monomial Closure Across All 4 Regimes (Certified in Suite 5A):**
   - **Regime 1 ($2 \le s \le D - 2$):** Using $\log v_{\mathrm{ub}} \le v_{\mathrm{ub}} - 1$, $\log \lambda_{\mathrm{cs}} \ge \frac{2(\lambda_{\mathrm{cs}} - 1)}{\lambda_{\mathrm{cs}} + 1}$, and $\frac{1}{2}\log T \le \frac{1}{2}(T - 1)$, substituting $s = 2 + a, D = 4 + a + b$ ($a, b \ge 0$) yields a **41-monomial strictly positive polynomial** (`0` negative terms!).
   - **Regime 2 ($D - 1 \le s \le 3D$, $s \ge 2$):** Here $v_{\mathrm{ub}} \le 1$ (drop $-\log v_{\mathrm{ub}} \ge 0$) and $1 + \frac{c}{\lambda_{\mathrm{cs}}} \ge \frac{3}{2}$ (as $6D^2 + 4D \ge 2s$); reduces to the pure cubic $\lambda_{\mathrm{cs}}^3 > T \iff 2(D + s)(2D + 1)(2D + 2s + 1) > (2D + s + 1)^3$, certified strictly positive (`0` negative monomials!).
   - **Regime 3A1 ($3D + 1 \le s \le 6D$) & 3A2 ($6D + 1 \le s \le 14D$):** Using $v_{\mathrm{ub}} \le \frac{3D + 1}{2D + s + 1}$, $1 + \frac{c}{\lambda_{\mathrm{cs}}} > \frac{11}{8}$, and $1 - \frac{1}{\lambda_{\mathrm{cs}}} \ge \frac{2}{8}$ (on $[3D+1, 6D]$) / $\frac{3}{8}$ (on $[6D+1, 14D]$), barycentric substitution $D = 1 + x$, $s = \frac{y s_{\min} + z s_{\max}}{y + z}$ ($x, y, z \ge 0$) produces **120/120** and **108/108 strictly positive monomials** (`0` negative terms!).
   - **Regime 3B ($s \ge 14D$):** Here $R = \frac{D + s + 1}{D + 1} \ge 8 > e^2 \implies \lambda_{\mathrm{int}} > \log 8 > 2 \implies 1 - \frac{1}{\lambda_{\mathrm{int}}} > \frac{1}{2}$, so $\Phi(D, D, s) > \frac{1}{2}\log\frac{2D + s + 1}{3D + 1} + \log 2 - \frac{1}{2}\log\frac{D + s}{D + \frac{1}{2}} = \frac{1}{2}\log\!\left(4 \cdot \frac{2D + s + 1}{D + s}\cdot \frac{2D + 1}{6D + 2}\right) > \frac{1}{2}\log\frac{4}{3} > 0$! $\blacksquare$

### 4.3 Theorem 4.3C `[PROVED + 91v FULL-MATRIX KILL]` (Donsker–Varadhan Separation: Bare $\Omega_3$ vs. Twin-Completed $\Omega_3^{\mathrm{twin}}$)

For any $0\text{-}1$ matrix $M \in \{0, 1\}^{n \times n}$, choosing the variational reference distribution $s_v^{(M)} := \frac{(M \pi)_v}{\sum_u (M \pi)_u}$ inside $H(\pi) = -\sum_v \pi_v \log s_v^{(M)} - D_{\mathrm{KL}}(\pi \| s^{(M)})$ yields the exact identity (since $(M\pi)_v \le 1$ pointwise):
$$H(\pi) \;=\; \sum_{v \in V} \pi_v \log\frac{(M \pi)_v}{\pi_v} \;+\; \sum_{v \in V} \pi_v \log\frac{1}{(M \pi)_v} \;\ge\; \sum_{v \in V} \pi_v \log\frac{(M \pi)_v}{\pi_v}. \tag{BHG-DV}$$
Suite 5B of [`verify_s4_bipesc2_flux_hpi.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave15_s4_ch3_bipesc2_flux_and_hpi/verify_s4_bipesc2_flux_hpi.py) establishes a sharp separation between $M = \Omega_3 := \mathbf{1}[I + A + A^\top + N_2^+ > 0]$ and $M = \Omega_3^{\mathrm{twin}} := \mathbf{1}[I + A + A^\top + N_2^+ + AA^\top + A^\top A > 0]$:
- **Exact `91v` Refutation of Bare $\Omega_3$ Log-Ratio:** On the explicit **$91$-vertex, $29$-out-regular strongly connected `QFree(3)` $L = 10$ sawtooth** $C_{10}^{1,2,3}[C_{s_r}^{1..a_r}]$ with $s = (11, 12, 5, 10, 12, 7, 7, 12, 10, 5)$ and $a = (2, 2, 0, 3, 3, 0, 2, 3, 1, 1)$, verified directly on the full unlumped $91 \times 91$ matrix via exact GTH:
  $$\sum_{v \in V} \pi_v \log\frac{(\Omega_3 \pi)_v}{\pi_v} - \log(3\cdot 29 + 1) \;=\; \mathbf{-0.00000830 \;<\; 0} \qquad\text{(REFUTED!)},$$
  whereas twin-completed $\Omega_3^{\mathrm{twin}} = J_{91}$ achieves **`+0.03251431 > 0`**!
- **100% Survival of Twin-Completed $\Omega_3^{\mathrm{twin}}$ Log-Ratio:** Across all benchmarks, all sawtooths, all funnels, and `538` targeted `QFree(3)` SA evaluations ($n \in \{10, 14, 18, 22\}$) minimizing $\sum_v \pi_v \log\frac{(\Omega_3^{\mathrm{twin}} \pi)_v}{\pi_v} - \log(3\delta^+ + 1)$ directly, `0` violations occurred (`min exact-GTH = -4.44e-16 >= 0`).

---

## Section 5: Lean 4 Formalization Blueprint & Verification Replay

### Ready-to-Formalize Generic DATG Theorems (Zero Spectral Imports, 100% Elementary Algebra)
1. **`LeanCH/DATG/SubmodularAtomPeeling.lean`** (`Thms 4.1A–D`):
   - `qfree3_out_disjoint_bdry_Y` (4-line Lemma 4.1 eliminating Carbon B's $n \ge 3d - 1$ hypothesis),
   - `weighted_regular_min_fragment_hall_deficiency` (4-line $\Delta_w(v^*) \le c_w^* - \kappa_w(D)$),
   - `all_kappa_ge_d_minus_2_regular_QFree3_HallPred` (10-line 2-level iterated peeling $Z^* \subsetneq A^*$ closing ALL $\kappa(D) \ge d - 2$ $d$-regular `QFree(3)` digraphs at Rényi-$\infty$).
2. **`LeanCH/DATG/ThreePartiteFullCH3.lean`** (`Thm 4.2B`):
   - `shifted_bilinear_motzkin_straus_k3free` (2-line Lemma 4.2),
   - `weighted_qfree3_local_ttfree_IO_full_3_0` (10-line proof + 54-monomial `ring; positivity` certificate proving $|V|_w \ge 3\delta_w^+ + \frac{1}{2} w_{v^*} > 3\delta_w^+$ and unweighted $|V| \ge 3\delta^+ + 1$).
3. **`LeanCH/DATG/DonskerVaradhanHpiTTBlowups.lean`** (`Thms 4.3A–B`):
   - `pi_invariant_kernel_entropy_lb` (1-line `INV-ENT` + 4-line `TT`-free `QFree(3)` closure),
   - `q3_beta0_hpi_TT_blowups_of_TTfree` (exact telescoping harmonic $\pi$, lazy block-lifted $Q_D$, 2-line $c$-monotonicity, Midpoint Chebyshev, Hermite–Hadamard, and the 4 `ring; positivity` certificates).

### Deterministic Verification Replay
```powershell
python -u -B -W error c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\wave15_s4_ch3_bipesc2_flux_and_hpi\verify_s4_bipesc2_flux_hpi.py
```
Expected result: `ALL WAVE 15 SLOT 4 VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS, ~3s).`
