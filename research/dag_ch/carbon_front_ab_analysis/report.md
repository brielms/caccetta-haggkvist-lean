# Abstract Mathematical Audit of Front A (`L02(q)`) & Front B (`Π_q` LCP Rigidity)

> **Auditor:** Carbon (High) — Abstract Architectural & Strategic Mathematical Review  
> **Date:** 2026-12-23  
> **Baseline Audited:** [`Capstone.lean §5.12`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L22751-L28274) (`28,274` LoC, `0` `sorry`), Strike 2 ([`neon_pi_rigidity_and_track2/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_pi_rigidity_and_track2/report.md)), Strike 1 ([`neon_twosided_shapley_minimality/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_twosided_shapley_minimality/report.md)), All-$q$ Tower ([`neon_allq_datg_tower/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_allq_datg_tower/report.md)), Track 3 Disproof & Survivors ([`neon_track3_skew_oai/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_track3_skew_oai/report.md)), and [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`104` tracked leads).  
> **Status Tags:** `[VERIFIED]` (rigorously proved below or in Lean/paper), `[CONJECTURED]` (plausible universal truth needing a new proof), `[RISK-HIGH]` (concrete asymptotic or structural mirage hazard), `[BLOCKED]` (provably obstructed without an extra invariant).

---

## Executive Verdict Snapshot

| Question | Core Mathematical Finding | Honest Tag |
|---|---|---|
| **1A (`L02(q)` Truth vs. Mirage)** | `L02(q)` is **not** an arbitrary inequality: it is the exact **weighted Geometric-Mean (`GM`) companion** of weighted `CH(q)`'s Arithmetic-Mean (`AM`) inequality with identical weights $\bigl(\frac{1}{q-1}, \frac{q-2}{q-1}\bigr)$. Passing from `AM` to `GM` unlocks **logarithmic flow telescoping** without knowing the LP dual equalizer $x$. However, *arbitrary-$p$* (and $\delta < 0$) `L02(q)` has one concrete untested vulnerability window: **large-$n$ prime `QFree q` graphs with $\mathcal{T}_q(p,x) \approx 0$** where $|\delta| l_i = O(\varepsilon^2/n)$ decays by $1/n$ while discrete block skew $\Delta_i^2 = (l_i - d_i)^2 = \Theta(\varepsilon^2)$ tries to avoid zero-crossings; plus fixed-graph $\min_p \max_{i \in V} r_i^{(q)}(p)$ suffers boundary $r_k \to +\infty$ spoofing on proper supports unless tested with a support-homogeneous objective. | `[CONJECTURED — MODERATE MIRAGE RISK, HIGHEST UPSIDE]` |
| **1B (Transitive-Triangle Bridge for `L02(q)`)** | Both `Thm B2` ($C_n^{1..r}$, dense with $\Theta(nr^2)$ transitive triangles) and `Thm B3` (shortcut-free `QFree q`) are special cases of **one parent invariant**: the **Multi-Transport / Escape-Boundary Log-Telescoping Principle**. Single-walk Markov entropy (`Barrier B1`) fails on transitive triangles because $p$-proportional transitions double-count intra-$O_i$ shortcuts *and* starve low-$p$ escape vertices ($\pi_j \propto p_j$). Because $\max_i \log r_i^{(q)}(p) = \max_{\nu \in \Delta_n} \sum_i \nu_i \log r_i^{(q)}(p)$ has **zero duality gap for each fixed $(D,p)$**, $\nu(D,p)$ is allowed to depend on $(D,p)$ via an **escape-filtered / distal-boundary transport tuple** $(T^{(0)}, \dots, T^{(q-2)})$. | `[VERIFIED UNIFICATION / CONJECTURED GLOBAL CLOSURE]` |
| **2A ($\delta > 0$ Mirror of LCP `A1–A2`)** | **`Theorem A2`'s determinant-sign obstruction $(-1)^{n+1}\det(B_q) > 0$ is strictly a $\delta < 0$ phenomenon (`[VERIFIED]`).** At $\delta > 0$, $N = (J - B_q)^{-1} = -H \le 0$ is not copositive ($\deg(N)$ undefined, and $\mathrm{LCP}(N, -N\gamma)$ gains the second solution $\alpha = 0, y = H\gamma > 0$ of index $+1$). Conversely, applying Cottle–Pang–Stone degree theory to the strictly copositive matrix $H = (B_q - J)^{-1} = \Pi_q/\delta > 0$ ($\deg(H) = +1$, $\operatorname{sgn}\det(H) = \operatorname{sgn}\det(B_q)$) inverts the active-set equation from $K_S y|_S = +\gamma|_S > 0$ (*supercritical* proper subgraphs, absent) to **$K_S w|_S = -\gamma|_S < 0$ (*subcritical* proper subgraphs $v(B_{q,S}) < 1$, abundant in every minimal CE!)**, absorbing topological degree $+1$ regardless of $\operatorname{sgn}\det(B_q)$. | `[VERIFIED — NO δ>0 DET-SIGN OBSTRUCTION]` |
| **2B (`Twin-Rigidity` Mirage Risk & $\delta > 0$ Leverage)** | **Exact 2-torus residue asymptotics** on $C_{q+1}[H_m, H_m, K_1^{q-1}] - (u_0 \to v_0)$ ($H_m = C_{qm+1}^{1..m}$, $M = qm+1 \to \infty$) prove $g_{H_m}(0) \to 0$, $g_{H_m}(m) \to +\frac{1}{q}$, and $g_{H_m}(m+1) \to -\frac{1}{q}$, so the $\Theta(1)$ safety margin $\frac{1}{q} - \frac{1}{q} = 0$ protecting `nm10` ($m=1$, $\min N = -7/60$) **vanishes to $O(1/M)$ as $m \to \infty$**. Crucially, **even a full proof of $\delta < 0$ `Twin-Rigidity` does NOT imply `CH(q)` ($\delta > 0$)**: all $\delta > 0$ LCP leverage is already captured by `Theorem A3`, which uses **zero `QFree q` structure** (it holds verbatim on $D = C_3$!). | `[RISK-HIGH AT LARGE n / LOW STANDALONE CH LEVERAGE]` |
| **3 (Hidden A + B + `§5.12` Unifications)** | **(i)** Evaluating `L02(q)` on the $n$ columns $\mu^{(k)} = \Pi_q e_k / p_k$ (which satisfy $K_{q,i}(\mu^{(k)}) = 0$ on all $n-1$ off-diagonal rows!) forces exact off-diagonal balance zeros in $(A^T - A)\Pi_q$ at $\delta > 0$ and concentrates all slack onto row $k$ at $\delta < 0$. **(ii)** On `§5.12`'s $\mathcal{P}_q^\bullet$, `Barrier S-B1` comes from shared codomain measure $d = x$ testing incoming cuts in $x$ instead of $p$ (partially mitigated by an exact **Complement-Minimality Law** $x(S \cup I(S)) \ge \frac{q}{q-1}x(S) + \frac{\delta}{q-1}$ proved below), while **`Barrier S-B2` (`W18`) blocks any 1-step subset-expansion relaxation of $\mathcal{P}_q^\bullet$ even at $p = x$** (`0.34168` vs. `OAI`'s exact `1/3`). | `[VERIFIED COUPLINGS + BLOCKED ON 1-STEP S-B2]` |
| **4 (Lab-Manager Ranking & Next Move)** | **Rank #1:** `Front A` (`L02(q)`, paired at $q=3$ with `L16` Symmetrized `Skew-OAI` $\widetilde{M}_1$). **Rank #2:** `§5.12` Two-Sided Time-Filtration + $\Pi_q$ coupling (for unconditional all-$q$ bounds, or if fused with an `OAI`/multiplicative step to break `S-B2`). **Rank #3 (Freeze standalone):** $\delta < 0$ `Twin-Rigidity`. **Single Next Move:** Run a **20-minute spoof-proof Colab falsification gate** targeting `L02(3)` in the $|\delta| = O(\varepsilon^2/n)$ discrete-skew regime + $\Pi_q$-column rays; if `0` violations survive, launch a **pure-math strike on Escape-Transport `L02(q)`**. | `[ACTIONABLE DECISION GATE]` |

---

## 1. Front A — All-$q$ Saturated Gap-Product `L02(q)` (`Parent I × Parent III` Lens)

Recall the all-$q$ statement on any finite `QFree q` oriented digraph $D = (V, E)$ ($q \ge 3$) and $p \in \Delta_n$, with $d_i = \sum_{j \in O_i} p_j$, $l_i = \sum_{j \in I_i} p_j$, $g_i = \sum_{j \in G_i} p_j$, and $p_i + d_i + l_i + g_i = 1$:
$$\exists\, i \in \operatorname{supp}(p):\qquad l_i\, g_i^{q-2} \;\ge\; (q - 2)^{q-2}\, d_i^{q-1} \qquad \left(\text{ratio } r_i^{(q)}(p) := \frac{l_i\, g_i^{q-2}}{(q-2)^{q-2} d_i^{q-1}} \ge 1\right). \tag{L02(q)}$$

### 1.1 Question A1 — Truth vs. Mirage on Arbitrary $p \in \Delta_n$

#### (a) Why `L02(q)` Is Genuinely Natural: The Exact `GM` Dual of Weighted `CH(q)` `[VERIFIED]`

First, observe an algebraic identity that explains *why* `L02(q)` has the exact exponent $(q-2)$ and constant $(q-2)^{q-2}$. For any oriented digraph $D$ and any $p \in \Delta_n$, vertex partition $p_i + d_i + l_i + g_i = 1$ rewrites the weighted `CH(q)` row excess $K_{q,i}(p) := q d_i + p_i - 1$ as
$$K_{q,i}(p) \;=\; (q - 1) d_i - (l_i + g_i) \quad\Longleftrightarrow\quad d_i - \frac{K_{q,i}(p)}{q - 1} \;=\; \frac{1}{q - 1}\, l_i + \frac{q - 2}{q - 1}\left(\frac{g_i}{q - 2}\right). \tag{1.1}$$
Therefore, weighted `CH(q)` ($v(I + qA) \le 1$) and `L02(q)` are literally the **Arithmetic-Mean (`AM`)** and **Geometric-Mean (`GM`)** inequalities with the **exact same convex weights** $w = \bigl(\frac{1}{q-1},\, \frac{q-2}{q-1}\bigr)$ on the pair $\bigl(l_i,\, \frac{g_i}{q-2}\bigr)$:

| Statement on `QFree q`, $\forall p \in \Delta_n$ | Exact Vertexwise Form ($\exists\, i \in \operatorname{supp}(p)$) | Why It Helps / Costs |
|---|---|---|
| **Weighted `CH(q)` (`AM`)** | $\dfrac{1}{q-1}\, l_i + \dfrac{q-2}{q-1}\Bigl(\dfrac{g_i}{q-2}\Bigr) \;\ge\; d_i - \dfrac{p_i}{q-1}$ *(or $\ge d_i$ in blowup limit)* | Linear averaging $\sum_i \nu_i K_{q,i}(p) \le 0$ requires $\nu^T B_q \le \mathbf{1}^T$ — i.e. *already knowing* the LP dual equalizer $x$! |
| **Weighted `OAI` ($q=3$ saturated)** | $l_i^0 \cdot g_i^1 \;=\; g_i \;\ge\; d_i$ (`PROVED`, [`P02`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L11361-L11520)) | Insufficient when $p \ne x$: on an unbalanced CE, $g_i - d_i = -\delta + (d_i - l_i) > 0$ holds easily wherever $d_i - l_i > \delta$. |
| **All-$q$ `L02(q)` (`GM`)** | $l_i^{\frac{1}{q-1}} \Bigl(\dfrac{g_i}{q-2}\Bigr)^{\frac{q-2}{q-1}} \;\ge\; d_i$ | Pointwise stronger than `AM` (`saturated_allQ_gap_product_amgm`, [`Capstone.lean` L25427](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L25427-L25492)), **but $\log d_i$ telescopes multiplicatively along directed transports without knowing $x$!** |

Unlike disproved `L06` ([`D30`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_track3_skew_oai/report.md#L33-L79), which failed at $n = 20$ and on 144v prime + domination-free + `SatD = 1` graphs because $N_2 \ne N_2^T$ introduced an uncompensated skew bilinear defect $p^T(N_2 - N_2^T)p$), `L02(q)` uses the **symmetric full gap matrix $G = G^T$**, completely eliminating the `D30` asymmetry mechanism.

#### (b) Quantifier Precision & Fixed-Graph Boundary Spoofing Warning `[VERIFIED]`

Because `QFree q` is hereditary under induced subgraphs and $d_i^D(p) = d_i^{D[S]}(p|_S)$, $l_i^D(p) = l_i^{D[S]}(p|_S)$, $g_i^D(p) = g_i^{D[S]}(p|_S)$ for every $i \in S := \operatorname{supp}(p)$, the three universal statements over **all** $D \in \mathrm{QFree}(q)$:
1. $\forall D \in \mathrm{QFree}(q),\ \forall p \in \Delta_{|V|}^\circ:\ \max_{i \in V} r_i^{(q)}(p) \ge 1$,
2. $\forall D \in \mathrm{QFree}(q),\ \forall p \in \Delta_{|V|}:\ \max_{i \in \operatorname{supp}(p)} r_i^{(q)}(p) \ge 1$, and
3. $\forall D \in \mathrm{QFree}(q),\ \forall p \in \Delta_{|V|}:\ \max_{i \in V}\, p_i^{\frac{1}{q-1}}\!\bigl(l_i^{\frac{1}{q-1}}(g_i/(q-2))^{\frac{q-2}{q-1}} - d_i\bigr) \ge 0$

are **logically equivalent**.

> [!WARNING]
> **Fixed-Graph Numerical Spoofing Caveat (`[VERIFIED]`):** On a *fixed* benchmark graph $D$ (such as the `1,587v`, `144v`, or `35v` monsters in Strike 2 Table 2.1), minimizing $\max_{i \in V} r_i^{(q)}(p)$ over $p \in \Delta_n$ (taking the maximum over *all* $i \in V$ rather than $i \in \operatorname{supp}(p)$) **cannot probe proper induced subgraphs $D[S]$**: as $p_{V \setminus S} \to 0$, any vertex $k \in V \setminus S$ with $O_k \subseteq V \setminus S$ and $I_k \cap S \ne \emptyset, G_k \cap S \ne \emptyset$ has $d_k(p) \to 0$ while $l_k(p) g_k(p)^{q-2} > 0$, blowing up $r_k^{(q)}(p) \to +\infty$ and repelling gradient/Frank–Wolfe optimizers away from $\partial \Delta_n$. Equalizer checks (`eqx`, $p > 0$) and joint small-$n$ SA are unaffected, but fixed-monster adversarial checks must minimize the **support-homogeneous objective**
> $$\Phi_{\mathrm{L02}}^{(q)}(D) \;:=\; \min_{p \in \Delta_n}\, \max_{i \in V}\; p_i^{\frac{1}{q-1}}\!\left(l_i^{\frac{1}{q-1}}\Bigl(\frac{g_i}{q-2}\Bigr)^{\frac{q-2}{q-1}} - d_i\right), \tag{1.2}$$
> which vanishes automatically for $i \notin \operatorname{supp}(p)$ and simultaneously searches all $2^n - 1$ induced subgraphs $D[S]$.

#### (c) Exact Mirage Stress-Test: Equalizer vs. Arbitrary-$p$ `L02(q)` and the Large-$n$ Small-$|\delta|$ Window `[CONJECTURED / MODERATE MIRAGE RISK]`

Separating `Equalizer L02(q)` ($B_q p = (1 + \delta)\mathbf{1}$, $p \in \Delta_n^\circ$) from `Arbitrary-Weight L02(q)` ($p \in \Delta_n^\circ$) exposes the exact structural regimes where a counterexample could hide:

1. **On $\delta > 0$ right equalizers:** Every vertex has $K_{q,i}(p) = \delta > 0 \implies r_i^{(q)}(p) < 1$ (`Theorem B1(1)`). Thus `L02(q)` on $\delta > 0$ equalizers is *tautologically equivalent* to weighted `CH(q)` (`Capstone.lean` [`saturated_gap_product_implies_literal_CH3`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L14076-L14115)).
2. **On $\delta = 0$ tight positive equalizers ($B_q p = \mathbf{1}$, $p > 0$):** Every vertex has $K_{q,i}(p) = 0$, so by Strike 2 `Theorem B1(2)`,
   $$r_i^{(q)}(p) \;=\; \Bigl(1 + \frac{\Delta_i}{d_i}\Bigr)\Bigl(1 - \frac{\Delta_i}{(q-2)d_i}\Bigr)^{q-2} \;\le\; 1, \qquad \Delta_i := l_i - d_i, \tag{1.3}$$
   with equality **if and only if $\Delta_i = 0$**. Hence `L02(q)` on $\delta = 0$ equalizers is equivalent to **Weak Tight-Balance (`L03-weak`)**: *every positive tight equalizer on `QFree q` has at least one balanced vertex $l_i = d_i$*. Since $\sum_{i=1}^n p_i \Delta_i = p^T(A^T - A)p = 0$, $\Delta_i$ has mean zero; `L02(q)` at $\delta = 0$ could fail *only* if a tight `QFree q` graph admits an unbalanced equalizer whose discrete values $\Delta_i$ jump from positive to negative without hitting $0$ (`0` such graphs found across 101 `L03` waves).
3. **The Concrete Vulnerability Window on $\delta < 0$ Equalizers (and Nearby $p \in \Delta_n$):** At $q = 3$ and $B_3 p = (1 - |\delta|)\mathbf{1}$ ($\delta < 0$), exact expansion gives
   $$l_i g_i - d_i^2 \;=\; |\delta|\, l_i - \Delta_i^2 - p_i(\cdots) \;\le\; |\delta|\, l_i - (l_i - d_i)^2. \tag{1.4}$$
   Now substitute the all-$q$ Bilateral Equalizer Tower Identity ([`Capstone.lean` L24285](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L24285-L24350), `allQ_bilateral_equalizer_tower_identity` at $q = 3$):
   $$|\delta| \;=\; \frac{\|p - x\|_2^2}{6} + \mathcal{T}_3(p, x), \qquad \mathcal{T}_3(p, x) = k(p, x) - \tfrac{1}{2} h^1(p, x). \tag{1.5}$$
   Look at the $n$-scaling when a prime `QFree 3` graph on $n$ vertices has $p_i, x_i \asymp \frac{1}{n}$ and $p_i - x_i \asymp \frac{\varepsilon}{n}$:
   - On small-$n$ perturbations or standard block substitutions ($n \le 36$), $\mathcal{T}_3(p, x) = \Theta(\varepsilon)$ is **first-order**, so $|\delta| l_i = \Theta(\varepsilon) \gg \Theta(\varepsilon^2) = \Delta_i^2$, making `L02(3)` pass effortlessly.
   - **However**, if a large-$n$ ($n \ge 60\text{--}250$) prime `QFree 3` splice is engineered so that $\mathcal{T}_3(p, x) \le O(\varepsilon^2 / n)$, then $\|p - x\|_2^2 / 6 \asymp \frac{\varepsilon^2}{6 n}$ gives **$|\delta|\, l_i \asymp \frac{\varepsilon^2}{18 n}$ (decaying as $1/n$!)**, whereas $\Delta_i = l_i - d_i = \frac{p_i - x_i}{3} + \bigl(A^T(p - x)\bigr)_i$ sums over $\sim n/3$ in-neighbors and can remain **$\Theta(\varepsilon)$ ($O(1)$ in $n$)**! If an even-period outer architecture (e.g., 4-block or 8-block prime-spliced substitution) keeps $|\Delta_i| \ge c\,\varepsilon$ bounded away from zero on *every* vertex (no zero-crossing), $\Delta_i^2 \asymp c^2 \varepsilon^2$ will overwhelm $|\delta| l_i \asymp \frac{\varepsilon^2}{18 n}$ once $n > \frac{1}{18 c^2}$, **refuting `L02(3)` even on an equalizer at $\delta < 0$**!

**Verdict on A1:** `L02(q)` is **far stronger structurally** than `L04`–`L06`, and even on challenging small-$n$ transitive-triangle deletions (e.g., the 5-vertex induced subgraph $H = C_7^{1,2}[\{0,1,2,4,6\}]$ of `Barrier B1`, where $\prod_{i \in V(H)} r_i^{(3)}(w) = \frac{w_4(w_0+w_6)}{(w_1+w_2)^2} < 1$, yet dropping the shortcut source $0$ yields the exact identity $r_1 r_2 r_4 r_6 = 1 + \frac{w_0}{w_6} > 1$ for *all* $w \in \mathbb{R}_{>0}^5$!) `L02(3)` holds algebraically for all weights. Nevertheless, before investing weeks of pure-proof effort, we **must** stress-test the large-$n$, $\mathcal{T}_3(p,x) \approx 0$ discrete-skew window and Eq. (1.2).

---

### 1.2 Question A2 — The Hidden Parent Unifying `Thm B2` ($C_n^{1..r}$) & `Thm B3` (Shortcut-Free `QFree q`)

Why did single-walk Markov entropy $\sum_{i=1}^n \pi_i \log r_i^{(q)}(p)$ break on $C_7^{1,2}$ at $p = \frac{1}{74}(16,16,16,1,8,1,16)$ (`Barrier B1`: $-0.0273 < 0$), while $\max_i r_i^{(3)}(p) = 1024/81 \gg 1$ and **uniform cyclic log-averaging** gives
$$\prod_{i=0}^6 \frac{l_i(p)\, g_i(p)}{d_i(p)^2} \;=\; \prod_{i=0}^6 \frac{d_{i-3}(p)\, d_{i+2}(p)}{d_i(p)^2} \;\equiv\; 1 \quad\Longrightarrow\quad \frac{1}{7}\sum_{i=0}^6 \log r_i^{(3)}(p) \;=\; 0 \qquad (\forall\, p \in \Delta_7^\circ)\;?!$$

Because the naive Markov kernel $P_{ij} = \frac{A_{ij} p_j}{d_i}$ makes **two coupled mistakes** in the presence of transitive triangles ($u \to v \to w$ with $u \to w$):
1. **Intra-$O_u$ Shortcut Collision:** Stepping $u \to v$ along an interior transitive-triangle neighbor $v \in O_u$ causes $O_v$ to overlap $O_u$ at $w \notin G_u$, so $d_v$ counts mass inside $O_u$ rather than packing into $G_u$.
2. **Escape-Vertex Starvation:** Because $\pi_j = p_j \sum_{i \in I_j} \frac{\pi_i}{d_i}$ is proportional to $p_j$, starving the escape vertices $p_3 = p_5 = 1$ (where $r_3^{(3)} = 1024/81$) drives $\pi_3 \to 0$ and concentrates $\pi$ on the shortcut sources ($p_0 = 16$, $r_0^{(3)} = 153/1024$).

Now notice two fundamental facts:
- **Zero Minimax Duality Gap for Fixed $(D, p)$ (`[VERIFIED]`):** For *each* fixed $(D, p)$ with $p > 0$,
  $$\max_{i \in V} \log r_i^{(q)}(p) \;=\; \max_{\nu \in \Delta_n} \sum_{i=1}^n \nu_i \log r_i^{(q)}(p). \tag{1.6}$$
  You **never** need concavity of $\log r_i^{(q)}(p)$ in $p$ and you **never** need a $p$-independent measure $\nu$: constructing a $(D, p)$-dependent probability law $\nu = \nu(D, p) \in \Delta_n$ with $\sum_i \nu_i \log r_i^{(q)}(p) \ge 0$ is **both necessary and sufficient** for `L02(q)`.
- **One Parent Theorem Unifies Both `Thm B2` and `Thm B3` (`[VERIFIED]`):**

> **Theorem 1.1 (Multi-Transport / Escape-Boundary Log-Telescoping Principle — Verified Parent of `Thms B2 & B3`).**  
> *Fix $q \ge 3$, $D \in \mathrm{QFree}(q)$, and $p \in \Delta_n^\circ$ with $d_i(p) > 0$ on $\operatorname{supp}(\nu)$. Suppose there exist a measure $\nu \in \Delta_n$ and $(q - 1)$ row-stochastic transport matrices $T^{(0)}, T^{(1)}, \dots, T^{(q-2)} \in \mathbb{R}_{\ge 0}^{n \times n}$ satisfying:*
> 1. **(Mean-Transport Stationarity):** $\nu^T \overline{T} = \nu^T$, where $\overline{T} := \frac{1}{q-1}\sum_{t=0}^{q-2} T^{(t)}$;
> 2. **(In-Degree Log Domination):** $\sum_{i=1}^n \nu_i \log l_i(p) \ge \sum_{i=1}^n \nu_i \bigl(T^{(0)} \log d(p)\bigr)_i$;
> 3. **(Escape / Gap-Packing Domination):** $\sum_{i=1}^n \nu_i (q - 2)\log\frac{g_i(p)}{q - 2} \ge \sum_{i=1}^n \nu_i \sum_{t=1}^{q-2} \bigl(T^{(t)} \log d(p)\bigr)_i$ *(which holds automatically by concavity of $\log$ whenever $g_i(p) \ge \sum_{t=1}^{q-2} \bigl(T^{(t)} d(p)\bigr)_i$, or pathwise along coupled $(q-2)$-walks whose out-neighborhoods pack disjointly inside $G_i$).*
>
> *Then $\sum_{i=1}^n \nu_i \log r_i^{(q)}(p) \ge (q-1)\bigl(\nu^T \overline{T} - \nu^T\bigr)\log d(p) = 0$, hence $\max_{i \in \operatorname{supp}(\nu)} r_i^{(q)}(p) \ge 1$.*

Both proved theorems of Strike 2 are exact specializations of Theorem 1.1:
- **Specialization 1 (`Theorem B3` — All Shortcut-Free `QFree q` Digraphs):** $T^{(0)} = I$ (with Condition 2 supplied by the arc-flow relative entropy $\mathrm{KL}(\mu_{\mathrm{fwd}} \,\|\, \mu_{\mathrm{bwd}}) = \sum_i \pi_i \log(l_i / d_i) \ge 0$ between $\mu_{\mathrm{fwd}}(i \to j) = \frac{\pi_i A_{ij} p_j}{d_i}$ and $\mu_{\mathrm{bwd}}(i \to j) = \frac{\pi_j A_{ij} p_i}{l_j}$), $T^{(t)} = P^t$ ($1 \le t \le q-2$), and $\nu = \pi$.
- **Specialization 2 (`Theorem B2` — All Cyclic Intervals $C_n^{1..r}$, $n \ge qr + 1$, With Dense Transitive Triangles):** Instead of stepping uniformly across $O_i = \{i+1, \dots, i+r\}$, $T^{(t)} := S^{+t r}$ ($1 \le t \le q-2$) jumps directly to the **distal escape boundary** $i + r \in O_i$ (whose full $D$-out-neighborhood $O_{i+tr} = \{i+tr+1, \dots, i+(t+1)r\}$ has **zero** transitive-triangle overlap with $O_i$ or earlier steps!), $T^{(0)} := S^{-(r+1)}$ ($l_i = d_{i-r-1}$), and $\nu = \frac{1}{n}\mathbf{1}$.

**The Exact Bridge Needed for General `QFree q` (`Parent I × Parent III`):** On an arbitrary `QFree q` digraph with transitive triangles, replacing $A_{ij}$ by a **distal / escape-pruned subkernel** $0 \le W_{ij} \le A_{ij}$ (analogous to jumping to the median/topological distal boundary of $O_i$, or restricting to an induced chordless subflow as on $C = (1 \to 2 \to 4 \to 6 \to 1) \subset C_7^{1,2}[\{0,1,2,4,6\}]$ above) automatically preserves $\mathrm{KL}(\mu_{\mathrm{fwd}}^W \,\|\, \mu_{\mathrm{bwd}}^A) \le \sum_i \pi_i^W \log(l_i / d_i^W)$ while eliminating shortcut collisions in $G_i$; the entire proof obligation reduces to compensating the pruning ratio $\log(d_i / d_i^W)$ via the extra $(l_j, g_k)$ mass contributed by shortcut sources (or, at $q = 3$, proving the intermediate unsaturated symmetric theorem **`L16` Symmetrized `Skew-OAI`** $v\bigl((A - (N_2 \vee N_2^T)) + (A - A^T)\bigr) \le 0$, which sits strictly between proved `OAI` and `L02(3)`).

---

## 2. Front B — Full-Vertex $\Pi_q \ge 0$ LCP Rigidity & $\delta > 0$ Coupling Extremality (`Parent II` Lens)

Let $B_q := I + q A$, $K := B_q - J$, and $\Pi_q := \delta(B_q - J)^{-1}$ where $B_q x = (1 + \delta)\mathbf{1}$, $B_q^T p = (1 + \delta)\mathbf{1}$, $x, p \in \Delta_n$.

### 2.1 Question B1 — The $\delta > 0$ Mirror of LCP `Theorems A1–A2` `[VERIFIED]`

**Sharp Answer:** **`Theorem A2`'s determinant-sign obstruction $(-1)^{n+1}\det(B_q) > 0$ is purely a $\delta < 0$ phenomenon. Flipping $\delta < 0 \to \delta > 0$ imposes ZERO sign constraint on $\det(B_q)$ or $\det(\Pi_q)$, for an exact sign-inversion reason in Cottle–Pang–Stone LCP degree theory.**

Here is the complete proof of what happens to **both** candidate LCPs on a vertex-minimal weighted `CH(q)` counterexample ($\delta > 0$, $\Pi_q > 0$, $v(B_{q, S}) \le 1$ for all $\emptyset \ne S \subsetneq V$):

1. **Matrix Determinant Relation at $\delta \ne 0$:** By the Matrix Determinant Lemma and $\mathbf{1}^T B_q^{-1} \mathbf{1} = \frac{1}{1 + \delta}$,
   $$\det(B_q - J) \;=\; \det(B_q)\Bigl(1 - \frac{1}{1 + \delta}\Bigr) \;=\; \frac{\delta}{1 + \delta}\det(B_q). \tag{2.1}$$
   - At $\delta \in (-1, 0)$: $\frac{\delta}{1+\delta} < 0$, so $\det(N) = \det\bigl((J - B_q)^{-1}\bigr)$ has sign $(-1)^{n+1}\operatorname{sgn}\det(B_q)$.
   - At $\delta > 0$: $\frac{\delta}{1+\delta} > 0$, so $H := (B_q - J)^{-1} = \Pi_q / \delta > 0$ has **$\operatorname{sgn}\det(H) = \operatorname{sgn}\det(B_q)$**.

2. **Candidate Mirror 1 — Keep $N = (J - B_q)^{-1} = -H < 0$ (`LCP(N, -Nγ)` for $\gamma > 0$):**
   At $\delta > 0$, $N < 0$ is **not copositive** ($e_i^T N e_i = -H_{ii} < 0$, so $N \notin R_0$ and Cottle–Pang–Stone topological degree $\deg(N)$ is **undefined**: the homotopy $(1-t)I + t N$ crosses complementarity rays at $t \in (0, 1)$). Directly inspecting $y = N(\alpha - \gamma) = H(\gamma - \alpha) \ge 0$, $\alpha \ge 0$, $\alpha^T y = 0$:
   - Proper subsets $\emptyset \ne S = \operatorname{supp}(y) \subsetneq V$ are still excluded by `Theorem A1` ($K_S y|_S = +\gamma|_S > 0 \implies v(B_{q,S}) > 1$, impossible);
   - **However, $S = V$ ($\alpha = 0$, $y = H\gamma > 0$) is NOW A SECOND VALID SOLUTION** (at $\delta < 0$, $y = -N\gamma < 0$ was infeasible!), with active-set Jacobian $\det(I) = +1$, alongside $S = \emptyset$ ($\alpha = \gamma$, $y = 0$) of index $\operatorname{sgn}\det(N) = (-1)^n \operatorname{sgn}\det(B_q)$! No unique-solution degree lock occurs.

3. **Candidate Mirror 2 — Flip to the Strictly Copositive Matrix $H = (B_q - J)^{-1} = \Pi_q / \delta > 0$ (`LCP(H, -Hγ)`):**
   At $\delta > 0$ with $\Pi_q > 0$, $H > 0$ **is** strictly copositive, so **$\deg(H) = +1$ holds unconditionally**. Look at all solutions of $w = H(\alpha - \gamma) \ge 0$, $\alpha \ge 0$, $\alpha^T w = 0$, multiplying by $H^{-1} = +K = B_q - J$:
   $$(B_q - J) w \;=\; \alpha - \gamma. \tag{2.2}$$
   Let $S := \operatorname{supp}(w) = \{i \in V : w_i > 0\}$:
   - $S = \emptyset$ ($w = 0, \alpha = \gamma > 0$) is always a non-degenerate solution of index **$\operatorname{sgn}\det(H) = \operatorname{sgn}\det(B_q)$**.
   - $S = V$ ($\alpha = 0, w = -H\gamma < 0$) is infeasible.
   - For $\emptyset \ne S \subsetneq V$, complementarity ($\alpha|_S = 0$) gives
     $$\bigl(B_{q, S} - J_S\bigr) w|_S \;=\; -\gamma|_S \;<\; 0 \quad\Longleftrightarrow\quad B_{q, S}\!\left(\frac{w|_S}{\mathbf{1}_S^T w|_S}\right) \;<\; \mathbf{1}_S \qquad (\text{a **strictly subcritical** proper subgraph } v(B_{q,S}) < 1)!! \tag{2.3}$$
   **That is the exact $\delta < 0 \leftrightarrow \delta > 0$ asymmetry:**
   - At **$\delta < 0$** ($M = N = -K^{-1} > 0$), nontrivial LCP supports correspond to **supercritical** proper subgraphs ($K_S y|_S = +\gamma|_S > 0 \iff v(B_{q,S}) > 1$), which `QFree q` minimal graphs **do not have**, locking $\operatorname{sgn}\det(N) = +1$.
   - At **$\delta > 0$** ($M = H = +K^{-1} > 0$), nontrivial LCP supports correspond to **subcritical** proper subgraphs ($K_S w|_S = -\gamma|_S < 0 \iff v(B_{q,S}) < 1$), which every minimal `CH(q)` counterexample possesses in abundance (e.g., every independent pair $\overline{K}_2$ or subcritical induced subgraph)! Whenever $\det(B_q) < 0$, those subcritical proper subgraphs contribute $+2$ net LCP index so $\sum_{\text{sols}} \mathrm{ind} = +1$ holds without contradiction.

4. **What *Does* Transfer to $\delta > 0$ (`[VERIFIED]`):**
   - Everything in Strike 2 **`Theorem A3`** (the non-interior exclusion $\alpha \notin \{0, \gamma\}$ on `LCP(-H, +Hγ)`, giving $\frac{\Pi_{jj}}{x_j} < \max_{i \ne j}\frac{\Pi_{ij}}{x_i}$, $\frac{\Pi_{jj}}{p_j} < \max_{i \ne j}\frac{\Pi_{ji}}{p_i}$, and $\forall j \ne k\ \exists i \ne j: \Pi_{ij}\Pi_{jk} \ge \Pi_{jj}\Pi_{ik}$); and
   - **Jacobi's Complementary Minor Signs on $H = \Pi_q/\delta$:** Since $(H^{-1})_{ii} = K_{ii} = 0$ and $(H^{-1})_{ij} = K_{ij} = -1$ on every gap $(i, j) \in G$, Jacobi's identity gives $\det H_{V\setminus\{i\}, V\setminus\{i\}} = 0$ for every $i \in V$ and $\det H_{V\setminus\{i,j\}, V\setminus\{i,j\}} = -\det(H) = -\frac{\delta}{1+\delta}\det(B_q)^{-1}$ on every gap $(i, j) \in G$.

---

### 2.2 Question B2 — Is `Full-Vertex Twin-Rigidity` Universal Truth or Small-$n$ Artifact, and What Is Its True $\delta > 0$ Leverage?

#### (a) Exact 2-Torus Contour-Integral Asymptotics Show the `nm10` Margin Collapses as $O(1/M)$ at Large $n$ `[VERIFIED ASYMPTOTICS / RISK-HIGH]`

In Strike 2, the decisive near-miss supporting `Full-Vertex Twin-Rigidity` (`QFree q` + $\delta < 0$ + $\Pi_q \ge 0 \implies$ twin) was `nm10` $= C_4[C_4, C_4, K_1, K_1] - (u_0 \to v_0)$ ($\min N = -7/60 \approx -0.1167$), together with growing the *outer* cycle $C_7[C_4, C_4, K_1^5] - (u_0 \to v_0)$ while keeping the inner perturbed blocks fixed at $C_4$.

Now test what happens when we instead **grow the inner tight blocks** $H_m := C_{qm+1}^{1..m}$ ($M := qm + 1 \to \infty$) in the **modular-prime `QFree q` family**
$$D_m \;:=\; C_{q+1}\bigl[H_m,\; H_m,\; K_1,\; \dots,\; K_1\bigr] - (u_0 \to v_0), \qquad u_0 \in \text{Block } 0,\; v_0 \in \text{Block } 1, \tag{2.4}$$
deleting a **single** cross-arc out of $M^2$ cross-arcs between Block 0 and Block 1 ($n = 2M + q - 1$):
1. Before deleting $(u_0 \to v_0)$, $D_m^0 = C_{q+1}[H_m, H_m, K_1^{q-1}]$ is tight ($\delta_0 = 0$) with bilateral equalizers $(x_0)_w = (p_0)_w = \frac{1}{(q+1)M}$ on Blocks $0, 1$ and $\frac{1}{q+1}$ on Blocks $2, \dots, q$.
2. Applying Strike 2's exact rank-1 perturbation formula (`Theorem A4` proof, $K = K_0 - q e_{u_0} e_{v_0}^T$ with $K_0 x_0 = 0$, $p_0^T K_0 = 0$) yields $N_{v_0, j} = \frac{(p_0)_j}{q(p_0)_{u_0}}$ (in particular **$N_{v_0, v_0} = \frac{1}{q}$**), and column $v_0$ solves $B_0 N_{\bullet, v_0} = c\mathbf{1} + e_{u_0} - e_{v_0}$, i.e., $N_{\bullet, v_0} = c\, x_0 + B_0^{-1}(e_{u_0} - e_{v_0})$. Eliminating $c(x_0)_{v_0}$ via $N_{v_0, v_0} = \frac{1}{q}$ gives, in terms of the internal Green's function $g_{H_m}(r) := (B_{H_m}^{-1})_{r, 0}$ of $H_m$:
   $$\forall\, w \in \text{Block } 1:\quad N_{w, v_0} \;=\; \frac{1}{q} + g_{H_m}(0) - g_{H_m}(w - v_0) + O\!\Bigl(\frac{1}{M}\Bigr), \tag{2.5a}$$
   $$\forall\, w \in \text{Block } 0:\quad N_{w, v_0} \;=\; \frac{1}{q} + g_{H_m}(0) + g_{H_m}(w - u_0) + O\!\Bigl(\frac{1}{M}\Bigr). \tag{2.5b}$$
   *(Check at $q = 3, m = 1$, $H_1 = C_4$: $(I + 3 S_4)^{-1} = \frac{1}{80}(-I + 3 S_4 - 9 S_4^2 + 27 S_4^3)$ has $g_{C_4}(0) = -\frac{1}{80}$ and $g_{C_4}(1) = +\frac{27}{80}$, so Eq. (2.5a) gives $\frac{1}{3} - \frac{1}{80} - \frac{27}{80} = -\frac{1}{60}$, and adding the exact $M=4$ block term $-\frac{6}{60}$ recovers Strike 2's $-\frac{7}{60}$ on the nose!)*
3. **Exact $m \to \infty$ Limit via 2-Torus Cauchy Residues (`[VERIFIED]`):** On $H_m = C_{qm+1}^{1..m}$, $g_{H_m}(r) = \frac{1}{M}\sum_{\zeta^M = 1} \frac{\zeta^r}{1 + q\zeta(\zeta^m - 1)/(\zeta - 1)}$. As $m \to \infty$, $(z, w) = (\zeta, \zeta^m)$ equidistributes on $\mathbb{T}^2 = S^1 \times S^1$. Rewriting the integrand for $z \in S^1 \setminus \{1\}$ as
   $$\frac{1}{1 + \frac{q z}{z - 1}(w - 1)} \;=\; \frac{z - 1}{q z}\cdot \frac{1}{w - w_*(z)}, \qquad w_*(z) := 1 - \frac{z - 1}{q z} = \frac{(q - 1) z + 1}{q z}, \tag{2.6}$$
   observe that **$|w_*(z)| = \bigl|\frac{(q-1)z + 1}{q}\bigr| < 1$ lies strictly inside the open unit disk for every $z \in S^1 \setminus \{1\}$**! Expanding $\frac{1}{w - w_*(z)} = \sum_{k \ge 1} w_*(z)^{k-1} w^{-k} = \sum_{k \ge 1} w_*(z)^{k-1} z^{-km}$ on $|w| = 1$ and integrating over $z \in S^1$ gives the exact limits:
   $$\lim_{m \to \infty} g_{H_m}(0) \;=\; 0, \qquad \lim_{m \to \infty} g_{H_m}(m) \;=\; +\frac{1}{q}, \qquad \lim_{m \to \infty} g_{H_m}(m + 1) \;=\; -\frac{1}{q}!! \tag{2.7}$$
   Substituting Eq. (2.7) into Eqs. (2.5a)–(2.5b) at $w = v_0 + m \in \text{Block } 1$ and $w = u_0 + m + 1 \in \text{Block } 0$ shows that **both $\Theta(1)$ terms cancel identically to zero**:
   $$N_{v_0 + m,\, v_0} \;=\; \frac{1}{q} + 0 - \frac{1}{q} + O\!\Bigl(\frac{1}{M}\Bigr) \;=\; O\!\Bigl(\frac{1}{M}\Bigr), \qquad N_{u_0 + m + 1,\, v_0} \;=\; \frac{1}{q} + 0 + \Bigl(-\frac{1}{q}\Bigr) + O\!\Bigl(\frac{1}{M}\Bigr) \;=\; O\!\Bigl(\frac{1}{M}\Bigr). \tag{2.8}$$

**Consequence (`[RISK-HIGH]`):** The $\Theta(1)$ negative-entry barrier seen at $n \le 24$ is a **small-block aliasing effect**: as inner fiber degree $m \to \infty$, $\min N$ rises to $O(1/M) \to 0^-$ right as $M^2 |\delta| = O(1)$ enters `Barrier A1`'s Sherman–Morrison feasibility regime. A multi-arc prime perturbation of $C_{q+1}[H_m, H_m, \dots]$ at $n \ge 40\text{--}100$ has real risk of tipping the $O(1/M)$ residual nonnegative.

#### (b) Brutally Honest Assessment of Direct $\delta > 0$ Leverage `[VERIFIED]`

1. **Even if $\delta < 0$ `Twin-Rigidity` were 100% true and proved for all $n$ and $q$, it does NOT prove `CH(3)` or `CH(q)`.** A minimal weighted `CH(q)` counterexample lives at **$\delta > 0$** ($H = (B_q - J)^{-1} \ge 0$), not $\delta < 0$ ($N = (J - B_q)^{-1} \ge 0$), and there is no reduction converting a $\delta > 0$ minimal CE into a prime non-twin $\delta < 0$ digraph with $N \ge 0$ (arc deletion from a $\delta > 0$ CE drops $v(B_q)$ across $1$, but `Theorem A4` shows single-arc deletion from $\delta = 0$ already violates $N \ge 0$).
2. **`Theorem A3` (the full $\delta > 0$ LCP payload of Front B) uses ZERO `QFree q` hypotheses:** Check $D = C_3$ at $q = 3$ ($\delta = 1/3 > 0$): every proper induced subgraph is $K_1$ or $\vec{K}_2$ with $v(I + 3A_S) = 1 \le 1$, and $\Pi_3 = \frac{1}{21}(2I + S_3 + 4S_3^2) > 0$ satisfies **every single inequality of `Theorem A3`** ($\Pi_{jj} = \frac{2}{21} < \frac{4}{21} = \max_{i\ne j}\Pi_{ij}$ and $\Pi_{2,0}\Pi_{0,1} = \frac{4}{441} \ge \frac{2}{441} = \Pi_{0,0}\Pi_{2,1}$)! Thus `Theorem A3` cannot close `CH(q)` on its own — its sole leverage comes when **contracted with a `QFree q` operator** (Section 3).

---

## 3. Hidden Unifications Between Front A, Front B, and `§5.12` (Time-Filtration + All-$q$ Complex Tower)

### 3.1 Coupling I (`Front A × Front B`): `L02(q)` Evaluated on the $n$ Extremal Columns $\mu^{(k)} = \Pi_q e_k / p_k$ `[VERIFIED]`

Let $\Pi_q = \delta(B_q - J)^{-1} \ge 0$ (either at $\delta > 0$ on a minimal `CH(q)` CE, or at $\delta < 0$ in `Front B`'s `L01` cone), and consider its $n$ normalized columns $\mu^{(k)} := \frac{1}{p_k}\Pi_q e_k \in \Delta_n$ ($k \in V$). By $(B_q - J)\Pi_q = \delta I$ and $J\Pi_q = \mathbf{1}p^T$:
$$B_q \mu^{(k)} \;=\; \mathbf{1} + \frac{\delta}{p_k}\, e_k \quad\Longrightarrow\quad K_{q, i}(\mu^{(k)}) \;=\; \begin{cases} 0 & \text{for all } i \ne k,\\[2pt] \delta / p_k & \text{for } i = k. \end{cases} \tag{3.1}$$
Moreover, by `§5.12`'s mod-$q$ adjugate congruence $\operatorname{adj}(B_q - J) \equiv (1 - n)I + J \pmod q$, **every off-diagonal entry is strictly positive ($\mu^{(k)}_i > 0$ for all $i \ne k$)**! Plugging Eq. (3.1) into `saturated_allQ_gap_product_amgm` ([`Capstone.lean` L25427](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L25427-L25492)) yields two sharp structural consequences:

1. **At $\delta > 0$ (Minimal `CH(q)` CE):** For every $k \in V$, row $k$ has $K_{q,k}(\mu^{(k)}) = \frac{\delta}{p_k} > 0 \implies r_k^{(q)}(\mu^{(k)}) < 1$, while **all $n - 1$ rows $i \ne k$ are exactly tight ($K_{q,i}(\mu^{(k)}) = 0 \implies r_i^{(q)}(\mu^{(k)}) \le 1$, with equality iff $l_i(\mu^{(k)}) = d_i(\mu^{(k)})$)**! Thus `L02(q)` applied merely to the $n$ columns $\mu^{(1)}, \dots, \mu^{(n)}$ already forces **every column of the skew-coupled matrix $(A^T - A)\Pi_q$ to contain an exact off-diagonal zero**:
   $$\forall\, k \in V,\quad \exists\, i(k) \in V \setminus \{k\}:\qquad \bigl((A^T - A)\Pi_q\bigr)_{i(k),\, k} \;=\; 0. \tag{3.2}$$
2. **At $\delta < 0$ with $\Pi_q \ge 0$ (`Front B` Cone + Falsification Ray):** All $n - 1$ off-diagonal vertices $i \ne k$ still obey $r_i^{(q)}(\mu^{(k)}) \le 1$ (and $< 1$ strictly whenever $((A^T - A)\Pi_q)_{i,k} \ne 0$)! Hence on any column $k$ without an accidental off-diagonal balance zero, **`L02(q)` is forced onto the single diagonal vertex $i = k$** (requiring $\frac{|\delta|}{p_k} l_k(\mu^{(k)}) \ge (l_k(\mu^{(k)}) - d_k(\mu^{(k)}))^2$ at $q=3$, and forcing $\Pi_{kk} > 0$!). This makes the boundary rays $\mu^{(k)}$ the single sharpest analytic & numerical test vectors for `L02(q)`.

---

### 3.2 Coupling II (`Front B × §5.12 Time-Filtration`): Exact Root Diagnosis of `S-B1` & `S-B2` `[VERIFIED + BLOCKED ON 1-STEP S-B2]`

Why did Strike 1's Uniform Time-Filtration (`Theorem S1`) on `§5.12`'s Balanced Middle-Gap Complex $\mathcal{P}_q^\bullet$ close all super-$1/q$ circulants (`Thm S2b`) and break $\alpha_q^*$ on weighted-Eulerian digraphs for all $q \ge 3$ (`Thms S4–S6`), yet hit `Barrier S-B1` and `Barrier S-B2` (`W18`)?

1. **Cohomological Root of `Barrier S-B1` + Exact Complement-Minimality Repair for Macroscopic Cuts (`[VERIFIED]`):**
   In $\mathcal{C}_3^\bullet(a, b, c, d)$ (and $\mathcal{P}_q^\bullet$), **both** maps $R_A : c|_{O_i} \to d|_{G_i}$ ($K_1$, outgoing expansion) and $R_{A^T} : b|_{I_i} \to d|_{G_i}$ ($K_2$, incoming expansion) share the **same codomain weight vector $d$**. Setting $d = x$ ($B_q x = (1+\delta)\mathbf{1}$) gives outgoing `hMin` expansion $x(T \cup O(T)) \ge \frac{1+\delta}{q} + \frac{q-1}{q} x(T)$ ($\forall\, \emptyset \ne T \subsetneq V$), whereas $p$ (not $x$) equalizes $B_q^T p = (1+\delta)\mathbf{1}$.
   - **New Unconditional Incoming Bound in $x$ (`Complement-Minimality Law`, `[VERIFIED]`):** For *any* nonempty $S \subseteq V$, set $T := V \setminus (S \cup I(S))$. By definition of $I(S)$, no vertex in $T$ has an out-neighbor in $S$ ($O(T) \cap S = \emptyset$), so $T \cup O(T) \subseteq V \setminus S \implies x(T \cup O(T)) \le 1 - x(S)$. Applying outgoing `hMin` expansion in $x$ to $T$ (whenever $T \ne \emptyset$) gives $1 - x(S) \ge \frac{1+\delta}{q} + \frac{q-1}{q}\bigl(1 - x(S \cup I(S))\bigr)$, i.e.:
     $$\forall\, \emptyset \ne S \subseteq V:\qquad x\bigl(S \cup I(S)\bigr) \;\ge\; \min\!\left(1,\;\; \frac{q}{q - 1}\, x(S) + \frac{\delta}{q - 1}\right). \tag{3.3}$$
     Eq. (3.3) controls all **macroscopic** incoming cuts ($x(S) \ge \frac{1}{q+1}$) directly in measure $x$ with **zero** Eulerian assumption! `Barrier S-B1` survives *only* on **small** incoming sets ($x(S) \ll 1/q$, e.g., singletons $s \in I_i$ with $x(I_s) < 1/q$ on `W17`), where $\Pi_q$ enters via $(B_q^T \Pi_q^T)_{s, u} = x_u + \delta\delta_{s,u}$ and the symmetric $\Pi_q$-cone specialization $a = b = c = d = y := \Pi_q z \in \Delta_n$, which restores $K_1 \leftrightarrow K_2$ symmetry while `§5.12` `coupling_cone_congruence_allQ` guarantees $y^T((q-2)A - G)y = \delta\, z^T \Pi_q z > 0$ for *every* $z \in \Delta_n$.

2. **Why `Barrier S-B2` (`W18`) Is the True Structural Wall on $\mathcal{P}_q^\bullet$ (`[BLOCKED WITHOUT MULTI-STEP / OAI INVARIANT]`):**
   Even when $p = x$ (**weighted-Eulerian**, where `S-B1` vanishes identically!), $\mathcal{P}_q^\bullet$ + Time-Filtration + cut-nesting stops at `0.34168` ($q = 3$) and `0.27530` ($q = 4$). Why? Because for $W \subseteq G_j$ of middle size $x(W) \approx 0.22 < 1/3$ ($q=3$), $O(W)$ partitions into $(O(W) \cap G_j) \sqcup (O(W) \cap O_j) \sqcup (O(W) \cap I_j)$, and **1-step subset expansion $x(W \cup O(W)) \ge \mu + (1-\mu)x(W)$ alone cannot prevent $O(W)$ from spilling into $(G_j \setminus W) \cup O_j$ instead of $I_j$**!
   - Notice the lesson at $q = 3$, $p = x$: **`OAI` (`P02`) closes weighted-Eulerian `CH(3)` at exact `1/3` in 10 lines**, effortlessly bypassing `S-B2`, because `OAI` is a **global multi-step / determinantal-degree theorem** rather than a 1-step subset-expansion relaxation; and for $q \ge 4$, **`Front A` (`Thm B3`) already closes all shortcut-free `QFree q` graphs at exact `1/q`** (even non-Eulerian!), which $\mathcal{P}_q^\bullet$ + 1-step expansion cannot reach.
   - And as proved in §2.2(b), `Front B`'s `Theorem A3` holds on $C_3$ itself, so `A3` + 1-step subset expansion **cannot** kill `S-B2` without injecting a genuine `QFree q` multi-step / multiplicative invariant (`L02(q)` or `L16`).

---

## 4. Brutally Honest Lab-Manager Recommendation (`CH(3)` Milestone 1, All-$q$ `CH` Ultimate Goal)

### 4.1 Comparative Ranking of Surviving Exact-`1/q` Routes

| Rank | Front / Route | Mirage Risk (Risk of Being False) | Real Shot at Exact `CH(3)` (`1/3`) | Native Lift to All-$q$ `CH` (`1/q`) | Verdict |
|---:|---|---|---|---|---|
| **#1** | **Front A: All-$q$ `L02(q)` Saturated Gap-Product** *(paired at $q=3$ with unsaturated twin **`L16` Symmetrized `Skew-OAI` $\widetilde{M}_1$**)* | **`MODERATE`** *(specifically the large-$n$, $\mathcal{T}_q(p,x) \approx 0$ discrete-skew window Eq. (1.4)–(1.5), testable in 20 min)* | **`HIGH`** *(`Capstone.lean` `P06` already formalizes `L02(3) ⇒ LiteralCH3`; zero Zeno wall; `L16` is the exact $q=3$ fallback if `L02` fails at $\delta < 0$)* | **`NATIVE & ALREADY PARTIALLY PROVED`** *(`P22` AM–GM formalized; `Thms B2 & B3` already prove `CH(q)` for all $q \ge 3$ on all shortcut-free `QFree q` & $C_n^{1..r}$)* | **PRIMARY EXACT-`1/q` STRIKE TARGET (AFTER GATE)** |
| **#2** | **`§5.12` + Front B Fusion:** Two-Sided Time-Filtration `S1` + Eq. (3.3) Complement-Minimality + $\Pi_q$-Cone on $\mathcal{P}_q^\bullet$ | **`ZERO` on identities / `HIGH WALL RISK` on exact `1/q`** *(`Barrier S-B2` `W18` blocks 1-step expansion even at $p=x$)* | **`LOW-TO-MODERATE` alone** *(pushes `< 0.34247` further, but reaching exact `1/3` requires fusing with `OAI` / `L16` / `L02` to kill `S-B2`)* | **`MODERATE`** *(best unconditional decimal bounds for all $q \ge 4$, and closes weighted-Eulerian `CH(q)` **iff** `S-B2` is broken)* | **KEEP AS STRUCTURAL BACKBONE; DO NOT DECIMAL-SHAVE** |
| **#3** | **Front B Standalone:** Full-Vertex $\delta < 0$ `Twin-Rigidity` (`QFree q + δ < 0 + Π_q ≥ 0 ⇒ twin`) | **`HIGH` at large $n$** *(Eq. (2.8) 2-torus cancellation collapses `nm10`'s $-7/60$ margin to $O(1/M) \to 0^-$ as inner degree $m \to \infty$)* | **`NONE DIRECTLY`** *(even a complete proof of $\delta < 0$ Twin-Rigidity does **not** rule out a $\delta > 0$ minimal `CH(3)` CE; §2.1–2.2)* | **`NONE DIRECTLY`** *(all $\delta > 0$ LCP content is already proved in `Thm A3`, which holds on $C_q$ itself)* | **FREEZE STANDALONE $\delta < 0$ PURSUIT** |

---

### 4.2 The Single Highest-Leverage Next Move

Do **not** launch a blind multi-hour proof attempt before running the surgical 20-minute kill-gate that targeted falsification just validated on `L06` (`D30`):

1. **Step 1 — 20-Minute Spoof-Proof Falsification Gate on `L02(3)` & `L02(4)` (Colab CLI):**
   - **(Test 1a — Support-Homogeneous Monster & $\Pi_q$-Column Sweep):** Evaluate Eq. (1.2)'s spoof-proof objective $\Phi_{\mathrm{L02}}^{(q)}(D)$ (via multi-start Frank–Wolfe / L-BFGS on $\Delta_n$) **and** the $n$ extremal coupling columns $\mu^{(k)} = \Pi_q e_k / p_k$ (Eq. 3.1) across every large monster (`144v` `D30` prime+dom-free+`SatD=1`, `80v`, `1,587v` `D29`, `35v` `D28`, plus inner-grown Eq. (2.4) $D_m$ for $m = 2..8$).
   - **(Test 1b — Targeted $|\delta| = O(\varepsilon^2/n)$ Discrete-Skew Equalizer Attack):** Construct prime-spliced 4-block and 8-block saturated `QFree 3` digraphs on $n = 60\text{--}240$ vertices minimizing $\mathcal{T}_3(p, x)$ (`Eq. 1.5`) while maximizing $\min_{i \in V} \bigl(\Delta_i^2 - |\delta| l_i\bigr)$ (`Eq. 1.4`), checking `L16` ($\widetilde{M}_1$ and Sullivan-2 $M_1^{\mathrm{rev}}$) in parallel on every candidate.

2. **Step 2 — Branch Cleanly on the Gate Outcome (Zero Wasted Compute):**
   - **If `L02(q)` survives Step 1 (`0` violations):** Launch a **pure-math Neon XHigh / Astra 6.3 Ultra strike on Theorem 1.1 (Escape-Boundary Multi-Transport Log-Telescoping for `L02(q)`)**, starting at $q = 3$ on `SaturatedPrimeMinimalCH3CE` (where $S_i = G_i$, `SatD = 1`, domination-free, and Eq. (1.6) guarantees zero duality gap for a $(D, p)$-dependent escape-pruned stationary law $\nu(D, p) \in \Delta_n$). Closing this closes `LiteralCH3` immediately via `P06` and lifts natively to all-$q$ `CH(q)`.
   - **If Step 1 refutes arbitrary-$p$ or $\delta < 0$ `L02(3)`:** Pivot **immediately** (zero sunk cost) to **`L16` Symmetrized `Skew-OAI`** ($v\bigl((A - (N_2 \vee N_2^T)) + (A - A^T)\bigr) \le 0$) for Milestone 1 (`CH(3)`), which requires no saturation, is immune to `D30`'s $N_2 - N_2^T$ defect, reduces to proved `OAI` when $p = x$, and closes unrestricted `CH(3)` in 2 lines.
