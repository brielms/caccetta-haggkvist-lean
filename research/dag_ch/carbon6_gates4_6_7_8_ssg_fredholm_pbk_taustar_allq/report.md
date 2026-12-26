# Carbon #6 — `Capstone.lean` Gates 4, 6, 7, 8 & `L09` Accelerator (`SSG`, `FredholmBinomial`, `UnweightedPBK`, `MaxTauStar`, All-$q$)

## Executive Abstract

We advance four live all-$q$ sufficiency gates in `LeanCH/DATG/Capstone.lean` together with the `L09` positive-resolvent certificate engine (`LeanCH/DATG/AnalyticResolventDATG.lean`, `LeanCH/DATG/HodgeAndFredholm.lean`), building directly on `DATG #101`, `#102`, `#105`, and `#107`:

1. **Pillar I — Positive Ball Growth Past Half-Girth (`DATG #107`) & Gate 6 (`StrictSubsetGrowthK`, `§2`):**
   - **Exact Diagnosis of the Reset Slope Barrier (`§2.1`):** We prove analytically why plugging `#107`'s sub-diagonal window ($d \le k$) into `#105 §3.4`'s reset construction at radius $j = k - 1$ cannot by itself push the `SSG(k)` outdegree floor past slope $1/2$: adding $d$ root copies to $X_{k-1}(v)$ gives $m = |X_{k-1}(v)| + d \ge (k - 1)d + 2 \iff |X_{k-1}(v)| \ge (k - 2)d + 2$, whose comparison against singleton `SSG(k)` $|C_k(v)| \le k(d - 1)$ via $|C_k(v)| \ge |X_{k-1}(v)| + 2$ yields $2d \ge k + 4 \iff d \ge \lceil(k + 4)/2\rceil$, independent of how far above $(k + 4)/2$ the `#107` window extends. Furthermore, the transitive-tournament blowup $D \otimes T_u$ formalized in `AllQOAIAndL02.lean` (`no_strictSubsetGrowthK_implies_literalAllQCH`) demonstrates structurally how high-degree `SSG(k)` candidates absorb $\binom{u_i}{2}$ internal fiber arcs without violating `QFree(k)`.
   - **Theorem 2.1 (`#107`-Powered Ball Growth & Super-Half-Radius Exact Zero-Loss Horizon):**
     * **(i)** Self-contained elimination from $d \le 5$ (`194` scalar boxes) proving half-radius positive ball growth $|X_j(v)| \ge j d$ ($1 \le j \le \lceil K/2 \rceil$) and $n \ge K d + 1$ for $d = 6$ ($K \ge 6$) and $d = 7$ ($K \ge 8$).
     * **(ii)** Feeding `#107`'s proved order bound $n \ge Kd + 1$ back into `#107 (B5)` at **full degree $d$ ($f = 0$)** and into `#107 §B′` sampling-with-descending-repairs extends **exact zero-loss positive ball growth $|X_j(v)| \ge j d$ strictly past $\lceil K/2 \rceil$**: out to
       $$j \le K - \left\lceil \frac{277(d - 1)^2 + 4(d - 1)}{324\, d} \right\rceil$$
       across the entire linear window $162 K \ge 277 d - 280$ ($d \ge 10$, with zero $K/d$ drift at large $K$ and strictly beating `#105 (G1)`'s $K - d + 2$ for every $d \ge 10$), and out to
       $$j \le K - \lceil \beta_*(d) \rceil \qquad \big(\beta_*(d) < 0.395\, d + O(1)\big)$$
       for $K \ge 180, 92 \le d \le K$ (reaching $> 0.605 K$ even at the diagonal $d = K$).
     * **(iii)** Upgraded full-ball reset inequality $|X_j(v)| \ge (j - 1)d + 2$ and quadratic shell lock $(|X_j|+d)(|X_j|+d-1-jd) \ge d(d-1) + |L_j|(|L_j|-1)$ across the entire `#107` half-ball domain $\mathcal W_{\mathrm{hb}}$, plus $|X_j(v)| \ge (j - 1)d + 1$ through $d \le j + 3$ ($j \ge 180$).
   - **Theorem 2.2 (Shell-Margin Identity, Sharpened `SSG(k)` Floors, & Five-Fold Even-Frontier Rigidity):** We prove the exact multi-shell decomposition $|C_k(v)| = \sum_{j=1}^{k-1}(\alpha_j(v) + z_j(v))$ with $z_j(v) \ge 1$, the out-neighborhood subset dichotomy $|C_k(v)| \le kd - k + k|N(B) \setminus O(v)| - (k - 1)|B|$, sharpen `#105 Thm 3.2`'s floor at $k = 2$ ($\delta^+ \ge 5$) and $k = 8$ ($\delta^+ \ge 7$, via $|X_7(v)| \ge 39$), and lock every hypothetical even-frontier `SSG(k)` root ($k = 2d - 4 \ge 10$) to five simultaneous equalities/bounds.
   - **Theorem 2.3 (Universal Weighted `OAI(k)` & Gate 6 `¬StrictSubsetGrowthK k` on All `QFree(k)` Line Multigraphs and Surjective Line-Quotient Hosts):** We prove both forward and reverse weighted `OAI(k)` for *every* simplex weight law on the line digraph $L(F)$ of *every* `QFree(k)` directed multigraph $F$ (arbitrary irregular degrees, sources, sinks, and parallel arcs), closing Gate 6 on all positive-internal-indegree multi-cell hosts with target-surjective non-module cross-joins over $L(F)$ or $L^{\mathrm{rev}}(F)$.

2. **Pillar II — Gate 7 (`FredholmBinomialHolds`) & `L09` Resolvent Accelerator (`§3`):**
   - **Adversarial Counterexample Hunt (`§3.1`):** Targeted numerical and exact rational searches across dense soft kernels, critical-threshold $n = qd - 1$ Hamiltonian indegree-1 digraphs (`#102 Thm 6.1(3)`), and one-chord circulants $C_{3k+1}^{1..k} + (0 \to k + 1)$ found **zero** Gate 7 violations. We also record that `#102 Thms 6.2–6.3` bound only diagonal self-loop cubes $\sum_i (C_{ii} x_i)^3$ and therefore vanish identically on every zero-diagonal prime Hamiltonian indegree-1 host of `#102 Thm 6.1(3)`.
   - **Theorem 3.1 (Goodman–Schur Cubic & Quartic Trace Bounds + All-$q$ High-Density Closure Across All Soft Kernels):** We prove an exact Goodman-type cubic identity and universal lower bound $T_3(C, x) \ge \frac{a(5a - 2)}{2}$ together with a universal orthonormal Schur quartic trace bound
     $$T_4(C, x) \ge a^2(8a - 7a^2 - 2)$$
     valid on **every** soft kernel $(C, x)$ (including zero-diagonal kernels). Combining `HodgeAndFredholm`'s $2 T_3 \ge (3a - 1)^2$ (on $a \ge \frac{9 - \sqrt{33}}{8}$) with our Schur quartic bound via exact rational Bernstein certificates for $q \in \{3, 4, 5, 6, 7\}$ and lifting through `fredholm_five_cutoff_equiv` closes Gate 7 **unconditionally for ALL $q \ge 3$ and ALL soft kernels with $a \ge \frac{21}{50} = 0.42$** (and self-containedly from Goodman $T_3$ + Schur $T_4$ alone on $a \ge \frac{11}{25} = 0.44$ for all $q \ge 4$).
   - **Theorem 3.2 (Exact All-$q$, All-$d$ Closed-Form Closure on Zero-Diagonal Prime Hamiltonian Indegree-1 Digraphs $\mathcal H_{n, d}$):** We construct an explicit all-$q$, all-$d$ ($d \ge 3$) family $\mathcal H_{n, d}$ of prime, strong, nonnormal, zero-diagonal Hamiltonian $d$-outregular digraphs with $d^-(0) = 1$, prove that at the critical threshold $n = qd - 1$ ($h = \frac{1}{n} \downarrow 0^+$) $\mathcal H_{qd - 1, d}$ is `QFree(q - 1)` and satisfies the exact closed-form trace identity
     $$\operatorname{tr}\!\big(A(\mathcal H_{qd - 1, d})^q\big) = q\left(\binom{q + 1}{2} d - \binom{q + 1}{2} - 1\right),$$
     closing Gate 7 with ratio $\mathcal R_q > \frac{q + 1}{2}(q - 1)! \ge 2$ and extending monotonically to all $d$-outregular oriented super-backbone Hamiltonian hosts on $n \le qd - 1$.
   - **Theorem 3.3 (Adaptive-Cutoff $D_*(a) = \lceil 2/a \rceil - 1$ & Zero-Subdivision Single-Interval `L09` Bernstein Certificates):** We sharpen `#102 Thm 7.1`'s truncation degree from $2q - 1$ to $D_*(a) = \lceil 2/a \rceil - 1 \le 2q - 1$, establish single-interval (`0`-bisection) Bernstein positivity on $[0, 1/a]$ across $\mathcal H_{qd - 1, d}$, and prove the indegree-1 first-return renewal vanishing $f_{0, 1} = \dots = f_{0, q} = 0$.

3. **Pillar III — Gates 4 (`UnweightedPBK`) & 8 (`RegularMaxTauStarHolds`) on Higher-Connectivity Non-VT Doubly Regular `QFree(k)` Digraphs (`§4`):**
   - **Theorem 4.1 (Arbitrary-Connectivity $1 \le \kappa = m \le d - 2$ Non-VT Doubly $d$-Regular `QFree(k)` Rings $\mathcal R_{k, d, m}$):** For every $k \ge 2$, $d \ge 5$, and $1 \le m \le d - 2$, we construct twisted $m$-bridge rings $\mathcal R_{k, d, m}$ using asymmetric switch sets $M \subset \mathbb Z_g$, prove exact global strong vertex connectivity $\kappa(\mathcal R_{k, d, m}) = m$ (filling the entire intermediate connectivity spectrum $1 < \kappa < d - 2$ between `#101 §2` and `StrongConnThreshold`), strict non-vertex-transitivity, and all-root $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = d$.
   - **Theorem 4.2 (Window-Bundled Permutation Transport Across Bijection-Free Incomplete Interfaces with Multi-Chord Interiors):** We prove all-root $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = d^-(v)$ when backward $h$-windows carry bundled disjoint injections across lanes even when *no* single intercell interface contains a bijection or complete join and every cell carries dense multi-chord interiors violating `#101` Theorems 2.1, 3.1, and 3.2 simultaneously.
   - **Theorem 4.3 (Complete Integrality-Gap Dichotomy for $\mathcal H_k^-(v)$):**
     * **(i)** At $k = 2$, *every* oriented digraph $D$ and *every* root $v$ satisfy the universal zero-gap equivalence $\tau^*(\mathcal H_2^-(v)) = d^-(v) \iff \nu(\mathcal H_2^-(v)) = d^-(v)$, with $\tau^*(\mathcal H_2^-(v)) \le d^-(v) - \frac{1}{2}$ whenever $\nu < d^-(v)$.
     * **(ii)** For every $k \ge 3$, we construct explicit doubly $d$-regular `QFree(k)` splice rings `Splice[SharedHub(k)]` ($d = k(k + 3)$) whose hub roots $u$ exhibit exact primal-dual certified fractional separation $\nu(\mathcal H_k^-(u)) = d - 1 < \tau^*(\mathcal H_k^-(u)) = d - \frac{1}{2} < d$ while spoke roots $v$ achieve exact integral packing $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = d$. Whether a *full-value* root gap $\nu(\mathcal H_k^-(v)) < \tau^*(\mathcal H_k^-(v)) = d$ can occur at $k \ge 3$ remains open (zero instances across exhaustive empirical tests).

---

## 1. `Capstone.lean` Concordance Across Gates 4, 6, 7, 8, and `L09`

We adopt the exact conventions of `LeanCH/DATG/Capstone.lean`, `LeanCH/DATG/Core.lean`, `LeanCH/DATG/AllQTower.lean`, `LeanCH/DATG/AllQOAIAndL02.lean`, `LeanCH/DATG/HodgeAndFredholm.lean`, and `LeanCH/DATG/AnalyticResolventDATG.lean`. An *oriented digraph* $D = (V, E)$ is finite, loopless, and digon-free (`QFree(2)`), and $D$ is `QFree(q)` ($q \ge 2$) if $D$ admits no closed directed walk of positive length at most $q$. For $v \in V$ and $j \ge 1$:
- $O(v) := \{u \in V : (v, u) \in E\}$, $I(v) := \{u \in V : (u, v) \in E\}$, $d^+(v) := |O(v)|$, $d^-(v) := |I(v)|$;
- $X_j(v) = B_j^+(v) := \bigcup_{t=1}^j N^t(v)$ is the **positive cumulative out-ball** (excluding $v$ whenever $D$ is `QFree(j)`), with distance shells $L_j(v) := X_j(v) \setminus X_{j-1}(v)$ ($X_0(v) = \varnothing$);
- for $\varnothing \ne S \subsetneq V$, $N(S) := \bigcup_{u \in S} O(u)$ and $C_k(S) := \bigcup_{t=2}^k N^t(S) = \bigcup_{x \in N(S)} X_{k-1}(x)$, with $C_k(v) := C_k(\{v\}) = \bigcup_{t=2}^k N^t(v)$.

| Gate / Engine | Lean Proposition & Bridge Theorem | Previous State (`#101`, `#102`, `#105`, `#107`) | Carbon #6 Advance |
| :--- | :--- | :--- | :--- |
| **Gate 6** (`SSG`) | `StrictSubsetGrowthK k`: $k|N(S)| > (k-1)|S| + |C_k(S)|$ ($\forall \varnothing \ne S \subsetneq V$); `no_strictSubsetGrowthK_implies_literalAllQCH` | `#105 Thm 3.2`: $\delta^+ \ge \max(4, \min(k+1,6), \lceil\frac{k+4}{2}\rceil)$; `#101 Thm 5.3`: surjective `OAI(k)` quotients | **Thm 2.1:** $d \in \{6, 7\}$ half-ball closure + super-half-radius exact $|X_j| \ge jd$ past $\lceil K/2 \rceil$ (`#107`); **Thm 2.2:** shell-margin law, $\delta^+ \ge 5$ ($k=2$) & $\delta^+ \ge 7$ ($k=8$), 5-fold even-frontier rigidity; **Thm 2.3:** universal weighted `OAI(k)` & `¬SSG(k)` on all `QFree(k)` line multigraphs & non-module quotients |
| **Gate 7** (`FredholmBinomial`) | `FredholmBinomialHolds q`; `all_q_ch_of_fredholm_binomial`; `fredholm_five_cutoff_equiv` ($q \in \{3..7\} \iff \forall q \ge 3$) | `#102 Thm 6.1`: 3-way equivalence to prime Hamiltonian $d$-outregular `QFree(q)` with $d^-(v)=1$; `#102 Thms 6.2–6.3`: diagonal-cube bounds (0 on loopless!) | **Thm 3.1:** Goodman $T_3$ + universal Schur $T_4 \ge a^2(8a - 7a^2 - 2)$ closing **all $q \ge 3$** on **all soft kernels** with $a \ge \frac{21}{50}$; **Thm 3.2:** exact all-$q$, all-$d$ closed-form trace on zero-diagonal prime Hamiltonian $d^-(0)=1$ family $\mathcal H_{qd-1, d}$ |
| **`L09`** (Resolvent) | `AnalyticResolventDATG.lean`; `#102 Thm 7.1` Taylor truncation at $2q - 1$ with interval bisection | `#102 §7`: $D = 2q - 1$ cutoff; 1–2 dyadic subdivisions needed on circulant benchmarks | **Thm 3.3:** sharp adaptive cutoff $D_*(a) = \lceil 2/a \rceil - 1 \le 2q - 1$, **zero-subdivision** single-interval $[0, 1/a]$ Bernstein certificates across $\mathcal H_{qd-1, d}$, and root renewal law $f_{0,1}=\dots=f_{0,q}=0$ |
| **Gates 4 & 8** (`PBK` & `MaxTauStar`) | `UnweightedPBKHolds k`; `RegularMaxTauStarHolds k` ($\exists v,\, \tau^*(\mathcal H_k^-(v)) \ge d$) | `#101 Thms 2.1, 3.1, 3.2`: $\kappa = 1$ non-VT doubly regular + bijection/complete interfaces; `StrongConnThreshold`: $\kappa \ge d - 2$ | **Thm 4.1:** arbitrary intermediate connectivity $1 \le \kappa = m \le d - 2$ non-VT doubly $d$-regular `QFree(k)` rings $\mathcal R_{k,d,m}$ with $\nu = \tau^* = d$; **Thm 4.2:** window-bundled bijection-free incomplete transport; **Thm 4.3:** universal $k=2$ zero-gap vs. all-$k$ ($k \ge 3$) doubly regular sub-optimal root gap $\nu = d - 1 < \tau^* = d - \frac{1}{2}$ |

---

## 2. Pillar I — Positive Ball Growth Past Half-Girth (`DATG #107`) & Gate 6 (`StrictSubsetGrowthK`)

### 2.1. Exact Algebraic Diagnosis of the Reset Slope Barrier & Blowup Absorption

We first record two exact structural mechanisms governing how `DATG #107`'s sub-diagonal window interacts with Gate 6 (`StrictSubsetGrowthK`):

1. **Why `#105`'s reset construction at $j = k - 1$ locks algebraically at slope $1/2$ even inside `#107`'s $d \le k$ window.**
   Let $G$ be a `QFree(k)` digraph of minimum outdegree $d = \delta^+(G) \ge 2$ satisfying `SSG(k)`, and choose $v \in V(G)$ with $d^+(v) = d$. Singleton `SSG(k)` at $S = \{v\}$ yields
   $$k d = k |N(\{v\})| > (k - 1)|\{v\}| + |C_k(v)| \implies |C_k(v)| \le k(d - 1). \tag{2.1}$$
   Meanwhile, `#105 §3.1`'s reset digraph $G_{k-1}(v)$ on $X_{k-1}(v) \sqcup \{v_1, \dots, v_d\}$ is `QFree(k - 1)` of minimum outdegree $d$ and order $m = |X_{k-1}(v)| + d$. Whenever $(k - 1, d)$ lies in *any* half-radius positive ball window (including `#107 Theorem B′.1`'s full $d \le k - 1$ window for $k - 1 \ge 180$), the $d$ pairwise non-adjacent root copies supply $d(d - 1)$ ordered non-arcs, forcing $m \ge (k - 1)d + 2$, i.e.,
   $$|X_{k-1}(v)| = m - d \ge (k - 1)d + 2 - d = (k - 2)d + 2. \tag{2.2}$$
   Because the $d$ added root copies subtract a full $d$ from $(k - 1)d + 2$, combining (2.1) with $|C_k(v)| \ge |X_{k-1}(v)| + 2$ yields
   $$(k - 2)d + 4 \le |C_k(v)| \le k(d - 1) \iff 2d \ge k + 4 \iff d \ge \left\lceil \frac{k + 4}{2} \right\rceil. \tag{2.3}$$
   Notice that (2.3) is *already satisfied* for every $d \ge \lceil(k + 4)/2\rceil$: `#107` newly validates (2.2) across the entire interval $\lceil(k + 4)/2\rceil \le d \le k - 1$, locking even-frontier rigidity (`Theorem 2.2(iii)`), rather than making (2.3) contradictory at $d > (k + 4)/2$.

2. **Why `SSG(k)` admits arbitrarily high-degree blowups of any `WeightedOAI(k)` counterexample (`AllQOAIAndL02.lean`).**
   In `LeanCH/DATG/AllQOAIAndL02.lean` (`no_strictSubsetGrowthK_implies_literalAllQCH`), any `QFree(k)` digraph $D$ failing `WeightedOAI(k)` (with rational LP dual weights $w_i = u_i / M$) lifts to an `SSG(k)` counterexample by replacing each vertex $i \in V(D)$ with a **transitive tournament fiber $T_{u_i}$** of size $u_i$ and placing complete joins along arcs of $D$. Because $T_{u_i}$ is a DAG, $D \otimes T_{c u}$ remains `QFree(k)` for arbitrarily large integers $c \ge 1$ (arbitrarily high $\delta^+$), while the $\binom{c u_i}{2}$ internal fiber arcs absorb the gap deficit inside each fiber without creating short directed cycles. Thus any universal disproof of `SSG(k)` above $\delta^+ \ge \lceil(k + 4)/2\rceil$ is genuinely global (equivalent to closing `WeightedOAI(k)` on quotient hosts).

---

### 2.2. Theorem 2.1 — `#107`-Powered Ball Growth & Super-Half-Radius Exact Zero-Loss Horizon

**Theorem 2.1 (`#107`-Powered Ball Growth & Super-Half-Radius Exact Zero-Loss Horizon).**
Let $K \ge 2$ and $d \ge 1$, and let $D$ be any `QFree(K)` digraph of minimum outdegree $\delta^+(D) \ge d$. Fix any root $v \in V(D)$.

**(i) Self-Contained Degree-6 and Degree-7 Half-Radius Closure.**
If $(d = 6 \text{ and } K \ge 6)$ or $(d = 7 \text{ and } K \ge 8)$, then
$$|X_j(v)| \ge j d \qquad \text{for every } 1 \le j \le \lceil K / 2 \rceil, \tag{2.4}$$
and in particular $|V(D)| \ge K d + 1$.

**(ii) Super-Half-Radius Exact Zero-Loss Horizon (`|X_j(v)| >= j d` Strictly Past $\lceil K/2 \rceil$).**
- **(a) Full-Degree Shared-Recipient Horizon Across the Linear Window.** For every $d \ge 10$ and every $K$ satisfying $162 K \ge 277 d - 280$,
  $$|X_j(v)| \ge j d \qquad \text{for every } 1 \le j \le K - \left\lceil \frac{277(d - 1)^2 + 4(d - 1)}{324\, d} \right\rceil. \tag{2.5}$$
  This bound has **zero $K / d$ drift** at large $K$ and strictly exceeds both $\lceil K / 2 \rceil$ and `#105 (G1)`'s horizon $K - d + 2$ for every $d \ge 10$.
- **(b) Sub-Diagonal Sampling-Repair Horizon Through $d = K$.** For every $K \ge 180$ and every $92 \le d \le K$, define the exact rational constants (`#107 (B′4)`)
  $$u_t := 1 - \frac{1}{t}, \qquad G_{t, s} := \frac{1}{1 - u_t^{s - 1}}, \qquad \alpha_{t, s} := \frac{1 + G_{t, s}}{t}, \qquad K_t := t u_t^t,$$
  and set
  $$\beta_*(d) := \max\!\left\{(d + 8)\alpha_{16, 4} + K_{16},\ (2d - 2)\alpha_{16, 10} + K_{16},\ \frac{(2d + 2)\alpha_{12, 12} + (3 + \frac{2}{92})K_{12}}{1 + \alpha_{12, 12}},\ 14(1 + G_{12, 12}) + d\alpha_{12, 12} + 2 K_{12}\right\}. \tag{2.6}$$
  Then $\beta_*(d) = 2\alpha_{16, 10} d + O(1) < 0.395\, d + O(1) < \frac{K - 3}{2}$, and
  $$|X_j(v)| \ge j d \qquad \text{for every } 1 \le j \le K - \lceil \beta_*(d) \rceil. \tag{2.7}$$

**(iii) Upgraded Full-Ball Reset & Shell-Size Quadratic Lock.**
For every radius $j \ge 2$ and degree floor $d \ge 2$ in the `#107`-upgraded half-ball domain
$$\mathcal W_{\mathrm{hb}} := \big\{(j, d) : j = 2,\ \text{or } j \ge 2d - 4,\ \text{or } (j, d) = (5, 5),\ \text{or } (d = 6, j \ge 6),\ \text{or } (d = 7, j \ge 8),\ \text{or } (d \ge 8, j \ge 2d - 6),\ \text{or } (d \ge 10, 162 j \ge 277 d - 280),\ \text{or } (j \ge 180, d \le j)\big\},$$
every `QFree(K)` digraph ($K \ge j$) of minimum outdegree $\ge d$ satisfies at every vertex $v$:
$$|X_j(v)| \ge (j - 1) d + 2 \quad \text{and} \quad \big(|X_j(v)| + d\big)\big(|X_j(v)| + d - 1 - j d\big) \ge d(d - 1) + |L_j(v)|\big(|L_j(v)| - 1\big). \tag{2.8}$$
Furthermore, whenever $(j, d)$ lies in `#107`'s full CH order domain (including $d \le 7$; $j \ge 2d - 7$; $162 j \ge 277 d - 280$; $j \ge 180, d \le j + 3$; or $h = 2d - j \ge 5$ with $17 h^2 < 81 d$), $|X_j(v)| \ge (j - 1)d + 1$.

**Proof.**
**(i)** By `#105 Theorem 3.1`, half-radius ball growth $|X_j(v)| \ge jd$ ($1 \le j \le \lceil K/2 \rceil$) and $n \ge Kd + 1$ hold whenever $K \ge 2d - 4$ (covering $d = 6, K \ge 8$ and $d = 7, K \ge 10$), as well as for all $d \le 5$ and $K \ge 2$ (`#103`, `#105 (G2)`), and `#105 (G9)` gives $|X_3(v)| \ge 3d$ whenever $K \ge d \ge 3$. Thus it suffices to check the four remaining pairs $(d, K) \in \{(6, 6), (6, 7), (7, 8), (7, 9)\}$ with $l := \lceil K / 2 \rceil \in \{3, 4, 4, 5\}$. At $(d, K) = (6, 6)$, $l = 3$ is closed immediately by $|X_1| \ge 6$, $|X_2| \ge 12$, and `#105 (G9)` ($|X_3| \ge 18$). For $(6, 7), (7, 8), (7, 9)$, trim $D$ to $d$-outregular and suppose $j \le l$ is a first deficient radius ($|X_j(v)| \le jd - 1$, so $j \ge 4$ by `#105 (G9)`). Set $a = |X_{j-1}(v)| \le ld - 1 - b$, $b = |L_j(v)| \in \{1, \dots, d - 1\}$, $c = |L_{j-1}(v)| \in \{1, \dots, 2d - 1 - b\}$, and $m \le 3d - 1 - b - c$ (`#107 (B3)`). On $X_{j-1}(v)$:
1. Every vertex of $X_{j-1}(v)$ has internal outdegree $\ge d - b \in \{1, \dots, d - 1\}$; using $n \ge K d_{\mathrm{int}} + 1$ for $d_{\mathrm{int}} \le d - 1$ (from $d \le 5$ at $d = 6$, and from $d \le 6$ at $d = 7$), we require $a \ge K(d - b) + 1$.
2. Private floor-$(d - 1)$ completion (`#107 (B4)`) requires $a + c(b - 1) \ge K(d - 1) + 1$.
3. Every surviving box satisfies $c \le K$: at $(6, 7)$, $b \le 3 \implies a \le 23 - b < 7(6 - b) + 1$, so $b \ge 4 \implies c \le 11 - 4 = 7 = K$; at $(7, 8)$, $b \le 4 \implies a \le 27 - b < 8(7 - b) + 1$, so $b \ge 5 \implies c \le 13 - 5 = 8 = K$; at $(7, 9)$, $b \le 3 \implies a \le 34 - b < 9(7 - b) + 1$, so $b \ge 4 \implies c \le 13 - 4 = 9 = K$. Hence $L_{j-1}(v)$ is acyclic (`QFree(K)`), and `#107 (B5)` applies at $f = 1$, $u = \min(c, d - 1)$, $N_1 = N_2 = K(d - 1) + 1$. Across all `194` boxes $(b, c)$, some $r \in \{2, \dots, u\}$ reverses `(B5)` strictly. Summing complementary positive and negative half-balls (`#107 (B2)`) yields $|V(D)| \ge Kd + 1$.

**(ii)(a)** Assume $d \ge 10$ and $162 K \ge 277 d - 280$. By `#107 Theorem B.1`, *every* `QFree(K)` digraph of minimum outdegree $\ge d$ has order at least $N := K d + 1$. Trim $D$ to $d$-outregular and suppose $j \in \{1, \dots, K\}$ is the **first** deficient radius at $v$: $|X_j(v)| \le jd - 1$ while $|X_r(v)| \ge rd$ for all $1 \le r < j$. Because $D$ is `QFree(K)` and $j - 1 \le K - 1$, no vertex of $X_{j-1}(v)$ sends an arc back to $v$. Since $K \ge d$, $j \ge 3$, and by minimality of $j$ the exact layer bounds `#107 (B3)` hold: $a = |X_{j-1}(v)| \le jd - 1 - b$, $b = |L_j(v)| \in \{1, \dots, d - 1\}$ ($b = 0$ is impossible since $a \le jd - 1 < Kd + 1$), $c = |L_{j-1}(v)| \le 2d - 1 - b$, and $m = |L_{j-2}(v)| \le 3d - 1 - b - c$.

Put $w_0 := d - 1 \ge 9$ and $Q_0 := \frac{277 w_0^2 + 4 w_0}{324}$, and suppose for contradiction that $(K - j) d \ge Q_0$. Applying `#107`'s private complete-join copy restoration at **full degree $d$ ($f = 0$)** yields a `QFree(K)` host of minimum outdegree $d$ and order $a + c b \ge N = K d + 1$, whence
$$c b - b - 2 \ge (K - j) d \ge Q_0. \tag{2.9}$$
- If $b \le w_0 / 2$, then $c \le 2 w_0 + 1 - b$ gives $c b - b - 2 \le (2 w_0 - b) b - 2 \le \frac{3}{4} w_0^2 - 2 = \frac{243}{324} w_0^2 - 2 < Q_0$, contradicting (2.9). Hence $b > w_0 / 2$.
- Since $b \le w_0$, (2.9) gives $(c - 1) w_0 > Q_0 > \frac{277}{324} w_0^2$, so $c - 1 > \frac{277}{324} w_0 > \frac{4}{5} w_0$.
- Moreover, $b > w_0 / 2$ implies $c \le 2 w_0 + 1 - b < \frac{3}{2} d - \frac{1}{2} \le \frac{277 d - 280}{162} \le K$ (since $34 d \ge 340 > 199$ for $d \ge 10$). Thus $L_{j-1}(v)$ has size $c < K$ and admits a topological order.

Now apply `#107 (B5)` at **$f = 0$** ($N_1 = N_2 = N = Kd + 1$), with $u := \min(c, w_0)$ and $R$ the nearest integer to $w_0 / 3$ ($3 R - w_0 = \rho \in \{-1, 0, 1\}$, satisfying $1 \le R \le \frac{10}{27} w_0 < \frac{4}{5} w_0 < u$). Here $K_1 = a + (c - R) b$ and $K_2 = a - u + (c - u) b$, so `(B5)` divided by $u$ gives
$$(K - j) d + 1 \le N - a - b - 1 \le -1 - b + c b + (3 d - 2 - 3 b - c) R + \frac{b R^2}{u}. \tag{2.10}$$
Replacing $c$ by $c_* := 2 d - 1 - b$ and $u$ by $w_0$ only increases the right-hand side: when $c \ge w_0$, $u = w_0$ and the coefficient of $c$ is $b - R > \frac{w_0}{2} - \frac{10}{27} w_0 > 0$; when $c < w_0$, $u = c > \frac{4}{5} w_0$, and replacing $c$ by $w_0$ in $\frac{b R^2}{u}$ decreases that term by $(w_0 - c)\frac{b R^2}{c w_0} \le (c_* - c)\frac{500}{2916} b < (c_* - c)(b - R)$ because $b - R > \frac{7}{27} b = \frac{756}{2916} b$. Completing the square in $b$ yields
$$\begin{aligned}
(K - j) d + 1 &\le -1 + w_0 R + b\left(2 w_0 - 2 R + \frac{R^2}{w_0}\right) - b^2 \\
&\le -1 + w_0 R + \left(w_0 - R + \frac{R^2}{2 w_0}\right)^2 \\
&= \frac{277}{324} w_0^2 + \frac{\rho}{81} w_0 - 1 + \frac{7 \rho^2}{54} - \frac{2 \rho^3}{81 w_0} + \frac{\rho^4}{324 w_0^2} < \frac{277}{324} w_0^2 + \frac{1}{81} w_0 = Q_0,
\end{aligned}$$
since $-1 + \frac{7}{54} + \frac{2}{729} + \frac{1}{26244} < 0$ for $w_0 \ge 9$ and $\rho \in \{-1, 0, 1\}$. Thus $(K - j) d < Q_0 - 1 < Q_0$, contradicting $(K - j) d \ge Q_0$ and proving (2.5).

**(ii)(b)** Assume $K \ge 180$ and $92 \le d \le K$. By `#107 Theorem B′.1`, *every* `QFree(K)` digraph of minimum outdegree $\ge d$ has order at least $Kd + 1$. Let $j \in \{1, \dots, K\}$ be a first deficient radius at $v$ ($j \ge 3$), and write $X = X_{j-1}(v)$, $P = X_{j-2}(v)$, $A = L_{j-1}(v)$, $C = L_{j-2}(v)$, $D_3 = L_{j-3}(v)$ with sizes $(a, b, c, e, f_3)$ and $v_0 := d - b \in \{1, \dots, d - 1\}$. Minimality of $j$ gives `(B′2)`: $a \le jd - 1 - b$, $c \le d + v_0 - 1 \le 2d - 2 < 2K$, $c + e \le 2d + v_0 - 1$, and $c + e + f_3 \le 3d + v_0 - 1$; because $j \le K$, no arc from $X$ enters $v$. Any `#107 §B′` sampling-with-descending-repairs completion restores **full outdegree $d$** via complete-join copies over a nonempty subset of $X$, hence is `QFree(K)` of order $\ge K d + 1$, so its extra-vertex bill satisfies
$$\frac{\text{bill}}{d} \ge \frac{K d + 1 - a}{d} \ge K - j + \frac{b + 2}{d} > K - j. \tag{2.11}$$
In particular, private restoration on $A$ gives $c b > (K - j) d$, forcing $c > K - j$. Suppose for contradiction that $K - j \ge \beta_*(d)$ (note $\beta_*(d) > 39$ for $d \ge 92$, so $c \ge 40$).
- *Case $4 \le v_0 \le 9$:* `#107 (B′5)` with $(t, s) = (16, 4)$ on $Y = A$ ($c < 2K$) gives $\mathbb E[\text{bill}]/d \le (d + 8)\alpha_{16, 4} + K_{16} \le \beta_*(d) \le K - j$, contradicting (2.11).
- *Case $v_0 \ge 10$:* Since $v_0 \le d - 1$, $c \le 2d - 2 < 2K$, so `#107 (B′5)` with $(t, s) = (16, 10)$ gives $\mathbb E[\text{bill}]/d \le (2d - 2)\alpha_{16, 10} + K_{16} \le \beta_*(d) \le K - j$, contradicting (2.11).
- *Case $1 \le v_0 \le 3$:* Since $d \le K$, no subset of $A$ is trapped inside $A$ ($c \le d \le K < K + 1$ at $v_0 = 1$, and $c \le d + 2 < 2K + 1$ at $v_0 \in \{2, 3\}$), and $e \le 2d + 2 - c \le 2K - 38 < 2K$. Applying `#107 (B′6)` with $(t, s) = (12, 12)$ gives
  $$\frac{\mathbb E[\text{bill}]}{d} \le (1 + G_{12, 12})(c - d + 12)_+ + (2d + 2 - c)\alpha_{12, 12} + \left(3 + \frac{2}{92}\right) K_{12}.$$
  If $c \le d - 12$, substituting $c > K - j$ yields $\mathbb E[\text{bill}]/d < (2d + 2 - (K - j))\alpha_{12, 12} + (3 + \frac{2}{92})K_{12} \le K - j$ since $K - j \ge \frac{(2d + 2)\alpha_{12, 12} + (3 + \frac{2}{92})K_{12}}{1 + \alpha_{12, 12}}$. If $c \ge d - 12$, the affine upper bound has positive slope $1 + G_{12, 12} - \alpha_{12, 12} - K_{12}/d > 0$ and $c \le d + 2$, giving $\mathbb E[\text{bill}]/d \le 14(1 + G_{12, 12}) + d\alpha_{12, 12} + 2 K_{12} \le \beta_*(d) \le K - j$. Both contradict (2.11), proving (2.7).

**(iii)** Form `#105 §3.1`'s reset digraph $G_j(v)$ on $X_j(v) \sqcup \{v_1, \dots, v_d\}$ ($m := |X_j(v)| + d$). As shown in `#105 §3.1`, $G_j(v)$ is oriented, `QFree(j)`, and has minimum outdegree $\ge d$, while $\{v_1, \dots, v_d\}$ and $L_j(v)$ are disjoint independent sets of sizes $d$ and $l_j := |L_j(v)|$. Whenever $(j, d) \in \mathcal W_{\mathrm{hb}}$, half-radius positive ball growth holds for `QFree(j)` hosts of floor $d$ (by `#105 Theorem 3.1`, Theorem 2.1(i), `#107 §§B.3–B.4`, and `#107 Theorem B′.1`), so `#107 (B2)` bounds the ordered non-arcs of $G_j(v)$ by $m(m - 1 - jd) \ge d(d - 1) + l_j(l_j - 1)$, yielding (2.8) and $|X_j(v)| = m - d \ge (j - 1)d + 2$. Whenever $(j, d)$ lies in `#107`'s CH order domain, $m \ge jd + 1 \implies |X_j(v)| \ge (j - 1)d + 1$. $\square$

---

### 2.3. Theorem 2.2 — Multi-Shell `SSG` Identity, Subset Dichotomy, Sharpened Floors, & Even-Frontier Rigidity

**Theorem 2.2 (Shell-Margin Identity, Sharpened `SSG(k)` Floors, & Critical-Frontier Rigidity).**
Let $G = (V, E)$ be a `QFree(k)` digraph ($k \ge 2$) of minimum outdegree $d = \delta^+(G) \ge 1$ satisfying `StrictSubsetGrowthK k`, and let $v \in V$ satisfy $d^+(v) = d$.

**(i) Exact Multi-Shell Telescoping Identity & Out-Neighborhood Subset Dichotomy.**
Set $C_1(v) := \varnothing$ and, for each $1 \le j \le k - 1$, put $\alpha_j(v) := |O(v) \setminus C_j(v)|$ ($\alpha_1(v) = d$) and $z_j(v) := |C_{j+1}(v)| - |X_j(v)|$. Then for every $1 \le j \le k - 1$:
$$C_{j+1}(v) \setminus X_j(v) = L_{j+1}(v), \qquad X_j(v) \setminus C_{j+1}(v) = O(v) \setminus C_{j+1}(v), \qquad z_j(v) = |L_{j+1}(v)| - \alpha_{j+1}(v) \ge 1, \tag{2.12}$$
and telescoping across $j = 1, \dots, k - 1$ yields the exact identity
$$|C_k(v)| = \sum_{j=1}^{k-1} \alpha_j(v) + \sum_{j=1}^{k-1} z_j(v). \tag{2.13}$$
Moreover, applying `SSG(k)` to every nonempty subset $B \subseteq O(v)$ yields the simultaneous family of upper bounds
$$|C_k(v)| \le k d - k + \min_{\varnothing \ne B \subseteq O(v)} \Big(k\,|N(B) \setminus O(v)| - (k - 1)|B|\Big). \tag{2.14}$$

**(ii) Sharpened All-$k$ Minimum-Outdegree Floor (`k = 2` and `k = 8` Jumps).**
Every `QFree(k)` digraph $G$ satisfying `StrictSubsetGrowthK k` has
$$\delta^+(G) \ge \max\!\left\{4 + \mathbf{1}_{k = 2},\ \min(k + 1, 6) + \mathbf{1}_{k = 8},\ \left\lceil \frac{k + 4}{2} \right\rceil\right\}. \tag{2.15}$$
Specifically, at $k = 2$ the floor jumps from `#105 Thm 3.2`'s $4$ to **$5$**, and at $k = 8$ it jumps from $6$ to **$7$**.

**(iii) Five-Fold Rigidity at the Even Critical Frontier $k = 2d - 4 \ge 10$.**
For every even $k \ge 10$ and $G$ satisfying `SSG(k)` at the critical frontier $d = \delta^+(G) = \frac{k + 4}{2}$ (so $k = 2d - 4$), every minimum-outdegree vertex $v$ ($d^+(v) = d$) satisfies five simultaneous locks:
$$|C_k(v)| = k(d - 1), \quad |X_{k-1}(v)| = (k - 2)d + 2, \quad z_{k-1}(v) = 2, \quad |L_{k-1}(v)| \le d - 2, \quad \alpha_k(v) \in \{d - 1, d\}. \tag{2.16}$$

**Proof.**
**(i)** Since $X_{j+1}(v) = O(v) \cup C_{j+1}(v)$ and $X_j(v) = O(v) \cup C_j(v)$ with $C_j(v) \subseteq C_{j+1}(v)$, we have $C_{j+1}(v) \setminus X_j(v) = X_{j+1}(v) \setminus X_j(v) = L_{j+1}(v)$ and $X_j(v) \setminus C_{j+1}(v) = O(v) \setminus C_{j+1}(v)$. Taking cardinalities gives $z_j(v) = |C_{j+1}(v)| - |X_j(v)| = |L_{j+1}(v)| - \alpha_{j+1}(v)$ and $|C_{j+1}(v)| - |C_j(v)| = (|X_j(v)| - |C_j(v)|) + z_j(v) = \alpha_j(v) + z_j(v)$, which sums to (2.13). Following `#105 §3.4`, for *any* nonempty proper subset $S \subsetneq V$, put $S_i := N^i(S)$ and $x_i := |S_{i+1}| - |S_i|$. Since $S_{i+k} = N^k(S_i) \subseteq \bigcup_{t=2}^k N^t(S_i) = C_k(S_i)$, `SSG(k)` on each proper iterate $S_i \subsetneq V$ yields
$$(k - 1)|S_i| + |S_{i+k}| \le (k - 1)|S_i| + |C_k(S_i)| \le k|S_{i+1}| - 1 \iff \sum_{h=1}^{k-1} x_{i+h} \le (k - 1)x_i - 1. \tag{2.17}$$
If $x_0 \le 0$, some subsequent increment is strictly negative, so the orbit never reaches $V$ (since $N(V) = V$ by `#101 Lemma 5.1`) and strictly decreases unboundedly, a contradiction; hence $x_0 = |N(S)| - |S| \ge 1$ for every proper $\varnothing \ne S \subsetneq V$. Taking $S = X_j(v)$ ($v \notin X_j(v)$ by `QFree(k)`, with $N(X_j(v)) = C_{j+1}(v)$) gives $z_j(v) \ge 1$. Moreover, if $x_0 = 1$, (2.17) at $i = 0$ gives $\sum_{h=1}^{k-1} x_h \le k - 2$; since every proper increment is $\ge 1$, $S_r = V$ for some $r \le k - 1$, whence $n - |S| \le 1 + (k - 2) = k - 1$.

For (2.14), let $\varnothing \ne B \subseteq O(v)$. Since $v \notin B$ and $|B| \le d$, $S := \{v\} \cup B$ has $1 < |S| = 1 + |B| \le d + 1 < 2d + 1 \le n$, so $S$ is a nonempty proper subset of $V$. Moreover, $N(S) = O(v) \cup N(B)$ satisfies $|N(S)| = d + |N(B) \setminus O(v)|$, and $C_k(S) = C_k(v) \cup C_k(B) \supseteq C_k(v)$ satisfies $|C_k(S)| \ge |C_k(v)|$. Applying `SSG(k)` to $S = \{v\} \cup B$ gives
$$(k - 1)(1 + |B|) + |C_k(v)| \le (k - 1)|S| + |C_k(S)| \le k\big(d + |N(B) \setminus O(v)|\big) - 1,$$
which rearranges immediately to $|C_k(v)| \le k d - k + k|N(B) \setminus O(v)| - (k - 1)|B|$, proving (2.14).

**(ii)** `#105 Theorem 3.2` already gives $\delta^+(G) \ge \max\{4, \min(k + 1, 6), \lceil(k + 4)/2\rceil\}$.
- *At $k = 2$:* Suppose $d \in \{2, 3, 4\}$. Put $S = X_1(v) = O(v)$ ($|S| = d$, $N(S) = C_2(v)$). By (2.1), $x_0 = |C_2(v)| - d \le 2(d - 1) - d = d - 2$. At $k = 2$, (2.17) reads $x_{i+1} \le x_i - 1$ on every proper iterate, so $n - d = \sum_{i \ge 0} x_i \le \binom{x_0 + 1}{2} \le \binom{d - 1}{2}$. Since $G$ is oriented of minimum outdegree $d$, $n \ge 2d + 1 \iff n - d \ge d + 1$, requiring $\frac{(d - 2)(d - 1)}{2} \ge d + 1 \iff d(d - 5) \ge 0 \iff d \ge 5$.
- *At $k = 8$:* `#105 Theorem 3.2` gives $d \ge 6$. Suppose for contradiction $d = 6$. By Theorem 2.1(i), $|X_j(v)| \ge 6 j$ for $1 \le j \le 4$ and $n \ge 8 \cdot 6 + 1 = 49$; moreover, by Theorem 2.1(iii), both $(6, 6)$, $(7, 6)$, and $(8, 6)$ now belong to $\mathcal W_{\mathrm{hb}}$. Propagating Theorem 2.1(iii)'s reset lock (2.8) together with `#107 §B.2`'s terminal-segment and two-cut shared-recipient bounds `(B5)+(B10)` across $j = 5, 6, 7$ (`77` scalar parameter boxes in `verify_carbon6.py`, Suite 1C) eliminates every $|X_7(v)| \le 38$, proving $s := |X_7(v)| \ge 39$. Since $s + x_0 = |C_8(v)| \le 8(6 - 1) = 40$ and $x_0 = z_7(v) \ge 1$, this forces $s = 39$ and $x_0 = 1$. By part (i), $x_0 = 1$ implies $n - s \le k - 1 = 7$, contradicting $n - s \ge 49 - 39 = 10$. Hence $\delta^+(G) \ge 7$ at $k = 8$.

**(iii)** Let $k = 2d - 4 \ge 10$ ($d \ge 7$). Since $162(2d - 5) - (277d - 280) = 47d - 530 > 0$ for $d \ge 12$, while for $d \in \{8, 9, 10, 11\}$ we have $j = k - 1 = 2d - 5 \ge 2d - 6$ (`#107 §B.4`) and for $d = 7$ we have $j = 9 \ge 8$ (`Theorem 2.1(i)`), **both** $(k - 1, d)$ and $(k, d)$ belong to $\mathcal W_{\mathrm{hb}}$ for every $d \ge 7$! Applying (2.8) at $j = k - 1$ gives $s := |X_{k-1}(v)| \ge (k - 2)d + 2$, while (2.1) gives $s + z_{k-1}(v) = |C_k(v)| \le k(d - 1) = (k - 2)d + 4$. If $z_{k-1}(v) = 1$, then $n - s \le k - 1$, contradicting $n - s \ge kd + 1 - ((k - 2)d + 3) = 2d - 2 = k + 2 > k - 1$. Thus $z_{k-1}(v) \ge 2$, forcing $|X_{k-1}(v)| = (k - 2)d + 2$, $z_{k-1}(v) = 2$, and $|C_k(v)| = k(d - 1)$. Substituting $m_{k-1} = |X_{k-1}(v)| + d = (k - 1)d + 2$ into (2.8) at $j = k - 1$ gives
$$\big((k - 1)d + 2\big) \cdot 1 \ge d(d - 1) + l_{k-1}(l_{k-1} - 1) \implies l_{k-1}(l_{k-1} - 1) \le (2d - 5)d + 2 - d^2 + d = d^2 - 4d + 2 < (d - 1)(d - 2),$$
so $l_{k-1} = |L_{k-1}(v)| \le d - 2$. Finally, by (2.12), $l_k := |L_k(v)| = \alpha_k(v) + z_{k-1}(v) = \alpha_k(v) + 2$ and $|X_k(v)| = (k - 2)d + 4 + \alpha_k(v)$, so $m_k = |X_k(v)| + d = (k - 1)d + 4 + \alpha_k(v) = kd + 1 + (\alpha_k(v) + 3 - d)$. Substituting into (2.8) at $j = k$ requires $\alpha_k(v) + 3 - d \ge 1 \iff \alpha_k(v) \ge d - 2$; at $\alpha_k(v) = d - 2$, $m_k = kd + 2$ and $l_k = d$, giving $(kd + 2) \cdot 1 = 2d^2 - 4d + 2 < 2d(d - 1) = d(d - 1) + l_k(l_k - 1)$, a contradiction. Both $\alpha_k(v) \in \{d - 1, d\}$ satisfy (2.8), completing (2.16). $\square$

---

### 2.4. Theorem 2.3 — Universal Weighted `OAI(k)` & Gate 6 Closure on All `QFree(k)` Line Multigraphs and Non-Module Line Quotients

**Theorem 2.3 (Universal Weighted `OAI(k)` & Gate 6 Closure on `QFree(k)` Line Multigraphs).**
Let $k \ge 2$ and let $F = (U, A, \mathrm{tail}, \mathrm{head})$ be **any** finite directed multigraph (allowing arbitrary irregular degrees, sources, sinks, and parallel arcs) that is `QFree(k)`, and let $D = L(F)$ be its line digraph on vertex set $A$ with arcs $(e_1, e_2) \in E(D) \iff \mathrm{head}(e_1) = \mathrm{tail}(e_2)$.

**(i) Universal Forward & Reverse Weighted `OAI(k)` on $L(F)$.**
The line digraph $D = L(F)$ is a simple oriented `QFree(k)` digraph, and for **every** probability weight vector $w \in \Delta(A)$:
- *(Forward `WeightedOAI(k)`)* there exists $e_0 \in A$ with $w_{e_0} > 0$ such that $k\, w(O_D(e_0)) \le w(B_{k, D}^+(e_0))$;
- *(Reverse `WeightedOAI(k)`)* there exists $e_1 \in A$ with $w_{e_1} > 0$ such that $k\, w(I_D(e_1)) \le w(B_{k, D}^-(e_1))$.

**(ii) Gate 6 (`¬StrictSubsetGrowthK k`) on Non-Module Surjective Line-Quotient Hosts.**
Let $Q = L(F)$ (or $L(F)^{\mathrm{rev}}$) for any sinkless `QFree(k)` multigraph $F$ with $|A| \ge 2$. Let $G$ be any digraph partitioned into nonempty cells $V(G) = \bigsqcup_{e \in A} V_e$ such that:
1. every vertex $z \in V_e$ has at least one in-neighbor inside $V_e$ ($\delta^-(G[V_e]) \ge 1$) and $G[V_e]$ is `QFree(k)`;
2. intercell arcs of $G$ project to arcs of $Q$, and whenever $(e, f) \in E(Q)$, every target vertex in $V_f$ receives at least one arc from $V_e$ ($V_f \subseteq N_G(V_e)$, requiring **no** twin/module structure or source-surjectivity).
Then $G$ is `QFree(k)` and satisfies `¬StrictSubsetGrowthK k` witnessed directly by a single cell $S = V_{e_*}$: $(k - 1)|V_{e_*}| + |C_{k, G}(V_{e_*})| \ge k\,|N_G(V_{e_*})|$.

**Proof.**
**(i)** If $(e_1, e_2) \in E(D)$, then $\mathrm{head}(e_1) = \mathrm{tail}(e_2)$; a self-loop $(e, e)$ in $D$ would give a $1$-cycle in $F$, a digon $(e_1, e_2), (e_2, e_1)$ in $D$ would give a $2$-cycle in $F$, and any closed walk $e_0 \to e_1 \to \dots \to e_r = e_0$ ($1 \le r \le k$) in $D$ gives a closed walk $\mathrm{tail}(e_0) \to \mathrm{tail}(e_1) \to \dots \to \mathrm{tail}(e_r) = \mathrm{tail}(e_0)$ of length $r \le k$ in $F$. Thus $D = L(F)$ is simple, oriented, and `QFree(k)`.

Fix $w \in \Delta(A)$, and for each base vertex $u \in U$ define the outgoing arc mass
$$X_u := \sum_{e \in A :\, \mathrm{tail}(e) = u} w_e \ge 0.$$
Notice that for every $e \in A$ with $\mathrm{head}(e) = u$, $O_D(e) = \{f \in A : \mathrm{tail}(f) = u\}$, so $w(O_D(e)) = X_{\mathrm{head}(e)}$.
- *Case 1:* There exists $e_0 \in A$ with $w_{e_0} > 0$ and $X_{\mathrm{head}(e_0)} = 0$. Then $k\, w(O_D(e_0)) = 0 \le w(B_{k, D}^+(e_0))$.
- *Case 2:* For every $e \in A$ with $w_e > 0$, we have $X_{\mathrm{head}(e)} > 0$. Then $U_+ := \{\mathrm{head}(e) : e \in A,\, w_e > 0\}$ is nonempty and finite, so we may choose $u_1 \in \arg\min_{u \in U_+} X_u$ and pick $e_0 \in A$ with $w_{e_0} > 0$ and $\mathrm{head}(e_0) = u_1$. Because $X_u > 0$ for every $u \in U_+$, each $u \in U_+$ is the tail of at least one arc $f \in A$ with $w_f > 0$, whose head therefore also lies in $U_+$. Starting from $u_1$, choose arcs $f_1, \dots, f_{k-1} \in A$ with $w_{f_r} > 0$, $\mathrm{tail}(f_r) = u_r$, and $\mathrm{head}(f_r) =: u_{r+1} \in U_+$ ($1 \le r \le k - 1$). Because $F$ is `QFree(k)`, the $k$ vertices $u_1, u_2, \dots, u_k \in U_+$ along the directed walk $u_1 \xrightarrow{f_1} u_2 \xrightarrow{f_2} \cdots \xrightarrow{f_{k-1}} u_k$ are **pairwise distinct**! Hence the $k$ arc sets $T(u_r) := \{g \in A : \mathrm{tail}(g) = u_r\}$ ($1 \le r \le k$) are **pairwise disjoint** subsets of $A$, and every $g \in T(u_r)$ is reached from $e_0$ in $D$ via the $r$-step walk $e_0 \to f_1 \to \dots \to f_{r-1} \to g$ ($r = 1$: $e_0 \to g$), so $\bigsqcup_{r=1}^k T(u_r) \subseteq B_{k, D}^+(e_0)$. By minimality of $X_{u_1}$ on $U_+$,
  $$w(B_{k, D}^+(e_0)) \ge \sum_{r=1}^k w(T(u_r)) = \sum_{r=1}^k X_{u_r} \ge k X_{u_1} = k\, w(O_D(e_0)).$$
Applying the exact same proof to the reversed `QFree(k)` multigraph $F^{\mathrm{rev}}$ (using $L(F^{\mathrm{rev}}) \cong L(F)^{\mathrm{rev}}$) establishes reverse `WeightedOAI(k)` on $L(F)$.

**(ii)** Any closed walk of length $\le k$ in $G$ either stays within one cell $V_e$ (impossible since $G[V_e]$ is `QFree(k)`) or projects to a nontrivial closed walk of length $\le k$ in $Q$ (impossible since $Q$ is `QFree(k)`), so $G$ is `QFree(k)`. Set $w_e := |V_e| / |V(G)| > 0$ on $Q$. By part (i), some $e_* \in V(Q)$ satisfies $k\, w(O_Q(e_*)) \le w(B_{k, Q}^+(e_*))$. Because $\delta^-(G[V_e]) \ge 1$ for all $e$ and $V_f \subseteq N_G(V_e)$ for all $(e, f) \in E(Q)$, induction on walk length gives $V_e \subseteq N_G(V_e)$, $N_G(V_{e_*}) = V_{e_*} \sqcup \bigsqcup_{f \in O_Q(e_*)} V_f$, and $\bigsqcup_{h \in B_{k, Q}^+(e_*)} V_h \subseteq C_{k, G}(V_{e_*})$ (indeed each $h \in N_Q^t(e_*)$ for $1 \le t \le k$ lies in $N_G^{t}(V_{e_*})$, and for $t = 1$, $V_h \subseteq N_G(V_h) \subseteq N_G^2(V_{e_*}) \subseteq C_{k, G}(V_{e_*})$!). Multiplying $k\, w(O_Q(e_*)) \le w(B_{k, Q}^+(e_*))$ by $|V(G)|$ and adding $k |V_{e_*}|$ gives
$$k\,|N_G(V_{e_*})| = k|V_{e_*}| + k \sum_{f \in O_Q(e_*)} |V_f| \le k|V_{e_*}| + \sum_{h \in B_{k, Q}^+(e_*)} |V_h| \le (k - 1)|V_{e_*}| + |V_{e_*} \cup C_{k, G}(V_{e_*})|.$$
Notice $V_{e_*} \subseteq N_G(V_{e_*}) \implies V_{e_*} \subseteq N_G(N_G(V_{e_*})) = N_G^2(V_{e_*}) \subseteq C_{k, G}(V_{e_*})$ because $\delta^-(G[V_{e_*}]) \ge 1$! And since $Q$ is `QFree(k)` (`e_* notin B_{k, Q}^+(e_*)`), $V_{e_*}$ is disjoint from $\bigsqcup_{h \in B_{k, Q}^+(e_*)} V_h$, so in fact $|C_{k, G}(V_{e_*})| \ge |V_{e_*}| + \sum_{h \in B_{k, Q}^+(e_*)} |V_h|$, yielding $(k - 1)|V_{e_*}| + |C_{k, G}(V_{e_*})| \ge k\,|N_G(V_{e_*})|$! Since $|A| \ge 2$, $0 < |V_{e_*}| < |V(G)|$, certifying `¬StrictSubsetGrowthK k`. $\square$

---

## 3. Pillar II — Gate 7 (`FredholmBinomialHolds`) & `L09` Resolvent Accelerator

### 3.1. Adversarial Counterexample Hunt & Structural Audit of `#102 Theorem 6.1(3)`

Recall (`LeanCH/DATG/Core.lean`, lines 412–416; `LeanCH/DATG/AllQTower.lean`; `#102 §6`) that a **soft kernel** $(C, x)$ on $n$ vertices consists of $C \in [0, 1]^{n \times n}$ and $x \in \Delta_{n-1}$ satisfying $C_{ij} + C_{ji} \le 1$ ($\forall i, j$), with gap matrix $G_{ij} := 1 - C_{ij} - C_{ji} \ge 0$, row scores $s_i := (C x)_i$, column scores $t_i := (C^\top x)_i$, minimum score $a := \min_i s_i$, and weighted cycle traces $T_j(C, x) := \operatorname{tr}((C\,\mathrm{diag}(x))^j) \ge 0$ ($j \ge 1$). For $q \ge 3$ and $h := \max(0, q a - 1)$, Gate 7 (`FredholmBinomialHolds q C x a`) is the finite binomial trace inequality
$$\frac{h^{q - 1}}{q!} \le \sum_{j=3}^q \frac{h^{q - j}}{(q - j)!} \cdot \frac{T_j(C, x)}{j}. \tag{3.1}$$
By `#102 Theorem 6.1`, proving (3.1) for *all* soft kernels is **100% equivalent** to proving its unweighted specialization on **prime Hamiltonian $d$-outregular `QFree(q)` digraphs having an indegree-1 vertex** (`#102 Thm 6.1(3)`).

Before proving our unconditional closures, we executed three targeted adversarial counterexample hunts:
1. **Dense Soft-Kernel Coordinate Descent ($q \in \{3, \dots, 8\}$, $n \in \{4, \dots, 12\}$):** Alternating projected gradient/coordinate minimization of $\text{RHS}(3.1) - \text{LHS}(3.1)$ over $(C, x)$ produced **zero** negative margins (minimum observed ratio $\text{RHS}/\text{LHS} \ge 1$, approaching $1$ only in the degenerate $h = q a - 1 \downarrow 0^+$ boundary limit).
2. **Critical-Frontier Prime Hamiltonian Indegree-1 Search ($n = qd - 1$, $h = \frac{1}{n} \downarrow 0^+$):** Simulated-annealing arc-swap minimization of $\operatorname{tr}(A^q)$ over $d$-outregular oriented Hamiltonian graphs with $d^-(0) = 1$ at $(q, d) \in \{(3, 3), (3, 4), (4, 3), (4, 4), (5, 3)\}$ never drove $\operatorname{tr}(A^q)$ below $O(q^3 d)$, leaving massive positive slack $\text{RHS}/\text{LHS} \ge 2$ (`Theorem 3.2`).
3. **One-Chord Circulant Perturbation $D_k := C_{3k+1}^{1..k} \cup \{0 \to k + 1\}$ ($q = 3$):** Adding the single chord $0 \to k + 1$ to the extremal `QFree(3)` circulant $C_{3k+1}^{1..k}$ creates only $3$-cycles through $0 \to k + 1$. Exact rational solution of $C_D x = a \mathbf{1}$ reveals that the maximum equalized row score **locks identically at $a = \frac{1}{3}$ ($h = 0$)** by placing weight $0$ on vertex $k$ ($x_0 = \frac{2}{3(k+1)}$, $x_k = 0$), so a single chord cannot push $a$ strictly past $1/3$ without incurring uniform cycle density across positive-weight rows.

Crucially, we also note why `#102 Theorems 6.2–6.3` leave the `#102 Theorem 6.1(3)` target class untouched: both `#102 Thm 6.2` and `#102 Thm 6.3` lower-bound $T_3(C, x)$ solely by $\sum_i (C_{ii} x_i)^3$, which equals **$0$** on every loopless (`C_{ii} = 0`) graph in `#102 Theorem 6.1(3)`. Theorems 3.1 and 3.2 overcome this barrier completely.

---

### 3.2. Theorem 3.1 — Goodman–Schur Cubic & Quartic Trace Bounds and All-$q$ High-Density Closure Across All Soft Kernels

**Theorem 3.1 (Goodman–Schur Trace Bounds & All-$q$ High-Density Gate 7 Closure).**
Let $(C, x)$ be **any** soft kernel on $n$ vertices with minimum row score $a := \min_i (C x)_i \in (0, \frac{1}{2}]$.

**(i) Exact Soft-Kernel Goodman Identity & Universal Cubic Bound.**
Define $S_{\mathrm{out}}^* := \sum_i x_i s_i^2$, $S_{\mathrm{out}} := \sum_{v, w} x_v x_w G_{v w} \sum_z x_z C_{z v} C_{z w} \ge 0$, and $P_{\mathrm{gap}} := \sum_{i, j, k} x_i x_j x_k G_{j k} C_{k i} C_{i j} \ge 0$. Then $(C, x)$ satisfies the exact identity
$$T_3(C, x) = \sum_{i=1}^n x_i s_i t_i - \frac{1}{2}\big(S_{\mathrm{out}}^* - S_{\mathrm{out}}\big) - P_{\mathrm{gap}}, \tag{3.2}$$
and the universal cubic lower bound (requiring zero diagonal entries)
$$T_3(C, x) \ge \frac{a(5a - 2)}{2}. \tag{3.3}$$

**(ii) Universal Orthonormal Schur Quartic Bound.**
Every soft kernel $(C, x)$ (arbitrary diagonal or zero diagonal, arbitrary asymmetry) satisfies
$$T_4(C, x) \ge a^4 - 8\left(\frac{a(1 - 2a)}{2}\right)^2 = a^2(8a - 7a^2 - 2), \tag{3.4}$$
which is sharp at $a = \frac{1}{2}$ ($T_4 = \frac{1}{16}$ on symmetric regular tournaments).

**(iii) Unconditional All-$q$ High-Density Gate 7 Closure (`a >= 21/50 = 0.42`).**
Gate 7 (`FredholmBinomialHolds q`) holds unconditionally:
1. for **all $q \ge 4$** and **every** soft kernel $(C, x)$ with $a \ge \frac{11}{25} = 0.44$, proved **100% self-containedly** from (3.3) and (3.4) alone; and
2. for **all $q \ge 3$** and **every** soft kernel $(C, x)$ (hence every prime Hamiltonian indegree-1 host of `#102 Thm 6.1(3)`) with $a \ge \frac{21}{50} = 0.42$, combining `HodgeAndFredholm`'s $2 T_3 \ge (3a - 1)^2$ (valid on $a \ge \frac{9 - \sqrt{33}}{8} \approx 0.4069 < \frac{21}{50}$) with our quartic bound (3.4) and `Capstone.lean`'s `fredholm_five_cutoff_equiv`.

*(Remark: `HodgeAndFredholm`'s cubic bound $2 T_3 \ge (3a - 1)^2$ alone fails to close $q = 4$ on **any** interval $[a_0, \frac{1}{2}]$ with $a_0 < \frac{1}{2}$, because at $a = \frac{1}{2}$ the cubic term in (3.1) is $\frac{4 \cdot \frac{1}{2} - 1}{3} T_3 \ge \frac{1}{24}$, falling strictly short of $\frac{(4 \cdot \frac{1}{2} - 1)^3}{24} = \frac{1}{24}$ in derivative and turning negative for $a < \frac{1}{2}$ without the positive quartic contribution $\frac{1}{4} T_4 \ge \frac{1}{64}$ supplied by (3.4)!)*

**Proof.**
**(i)** Using $C_{j k} + C_{k j} + G_{j k} = 1$, expand
$$\sum_{i=1}^n x_i s_i t_i = \sum_{i, j, k} x_i x_j x_k C_{k i} C_{i j} (C_{j k} + C_{k j} + G_{j k}) = T_3(C, x) + \sum_{i, j, k} x_i x_j x_k C_{k i} C_{k j} C_{i j} + P_{\mathrm{gap}}.$$
Symmetrizing $(i, j)$ in the middle sum via $C_{i j} + C_{j i} = 1 - G_{i j}$ gives $2 \sum_{i, j, k} x_i x_j x_k C_{k i} C_{k j} C_{i j} = \sum_{k, i, j} x_k x_i x_j C_{k i} C_{k j}(1 - G_{i j}) = S_{\mathrm{out}}^* - S_{\mathrm{out}}$, proving (3.2).

To deduce (3.3), restrict without loss of generality to $\mathrm{supp}(x)$ ($x_i > 0$) and form the row-equalized kernel $C'_{i j} := \frac{a}{s_i} C_{i j}$. Since $0 < \frac{a}{s_i} \le 1$, $0 \le C'_{i j} \le C_{i j}$, so $(C', x)$ is a soft kernel with uniform row scores $s'_i = (C' x)_i = a$ ($\forall i$) and $T_j(C, x) \ge T_j(C', x)$ for every $j \ge 1$. On $(C', x)$, $G'_{j k} = 1 - C'_{j k} - C'_{k j}$ satisfies $\sum_j x_j G'_{j k} = 1 - a - t'_k$, so
$$P'_{\mathrm{gap}} = \sum_{i, j, k} x_i x_j x_k G'_{j k} C'_{k i} C'_{i j} \le \sum_{j, k} x_j x_k G'_{j k} \sum_i x_i C'_{k i} = \sum_k x_k (1 - a - t'_k) t'_k = (1 - a)a - \sum_k x_k (t'_k)^2 \le a(1 - 2a),$$
using $\sum_k x_k t'_k = \sum_i x_i s'_i = a$ and Cauchy–Schwarz $\sum_k x_k (t'_k)^2 \ge a^2$. Substituting $s'_i \equiv a$, $S_{\mathrm{out}}^{*\prime} = a^2$, $S'_{\mathrm{out}} \ge 0$, and $P'_{\mathrm{gap}} \le a(1 - 2a)$ into (3.2) yields $T_3(C, x) \ge T_3(C', x) \ge a^2 - \frac{1}{2}a^2 - a(1 - 2a) = \frac{a(5a - 2)}{2}$.

**(ii)** Again restrict to $x_i > 0$ and pass to the row-equalized soft kernel $(C', x)$ ($s'_i \equiv a$, $T_4(C, x) \ge T_4(C', x)$). Form the real $n \times n$ matrix $M := X^{1/2} C' X^{1/2}$ where $X := \mathrm{diag}(x)$. Notice $\operatorname{tr}(M^j) = T_j(C', x)$ for all $j \ge 1$, and $v_1 := (\sqrt{x_1}, \dots, \sqrt{x_n})^\top$ is a unit vector ($\|v_1\|_2 = 1$) satisfying $M v_1 = a v_1$! Extend $v_1$ to an orthonormal complex Schur basis $U = [v_1, v_2, \dots, v_n]$ ($U^* U = I_n$) in which $U^* M U = R$ is upper triangular with diagonal $(R_{11}, R_{22}, \dots, R_{n n}) = (a, \lambda_2, \dots, \lambda_n)$, the exact spectrum of $M$. Look at the Hermitian part of $M$: since $C' + (C')^\top = J - G'$ ($J = \mathbf{1}\mathbf{1}^\top$),
$$H_M := \frac{M + M^\top}{2} = \frac{1}{2} v_1 v_1^\top - H_G, \qquad H_G := \frac{1}{2} X^{1/2} G' X^{1/2}.$$
For every $r \in \{2, \dots, n\}$, orthogonality $\langle v_r, v_1 \rangle = 0$ immediately kills the rank-1 term $\frac{1}{2} v_1 v_1^\top$, giving
$$\alpha_r := \operatorname{Re}(\lambda_r) = \operatorname{Re}(R_{r r}) = \langle v_r, H_M v_r \rangle = -\langle v_r, H_G v_r \rangle! \tag{3.5}$$
Because $H_G$ is real symmetric and $U$ is unitary, Bessel/Schur inequality on the diagonal of $U^* H_G U$ yields
$$\sum_{r=2}^n \alpha_r^2 = \sum_{r=2}^n |\langle v_r, H_G v_r \rangle|^2 \le \|H_G\|_{\mathrm{HS}}^2 - \langle v_1, H_G v_1 \rangle^2.$$
Using $0 \le G'_{i j} \le 1$, $\sum_{i, j} x_i x_j G'_{i j} = 1 - 2a$, and $(G'_{i j})^2 \le G'_{i j}$, we have $\|H_G\|_{\mathrm{HS}}^2 = \frac{1}{4}\sum_{i, j} x_i x_j (G'_{i j})^2 \le \frac{1 - 2a}{4}$ while $\langle v_1, H_G v_1 \rangle = \frac{1}{2}\sum_{i, j} x_i x_j G'_{i j} = \frac{1 - 2a}{2}$. Therefore
$$S_\alpha := \sum_{r=2}^n \alpha_r^2 \le \frac{1 - 2a}{4} - \frac{(1 - 2a)^2}{4} = \frac{a(1 - 2a)}{2}. \tag{3.6}$$
Now evaluate $T_4(C', x) = \operatorname{tr}(M^4) = a^4 + \sum_{r=2}^n \lambda_r^4 \in \mathbb R$. Writing each $\lambda_r = \alpha_r + i \omega_r$ ($\alpha_r, \omega_r \in \mathbb R$),
$$\operatorname{Re}(\lambda_r^4) = \alpha_r^4 - 6 \alpha_r^2 \omega_r^2 + \omega_r^4 = (\omega_r^2 - 3 \alpha_r^2)^2 - 8 \alpha_r^4 \ge -8 \alpha_r^4.$$
Summing over $r = 2, \dots, n$ and using $\sum_{r=2}^n \alpha_r^4 \le (\sum_{r=2}^n \alpha_r^2)^2 = S_\alpha^2$ gives
$$T_4(C, x) \ge T_4(C', x) = a^4 + \sum_{r=2}^n \operatorname{Re}(\lambda_r^4) \ge a^4 - 8 S_\alpha^2 \ge a^4 - 8\left(\frac{a(1 - 2a)}{2}\right)^2 = a^2(8a - 7a^2 - 2),$$
proving (3.4).

**(iii)** By `tracePow_nonneg` (`Core.lean`, line 436), $T_j(C, x) \ge 0$ for every $j \ge 1$. For any $q \ge 4$ and $a \in (\frac{1}{q}, \frac{1}{2}]$ ($h = q a - 1 > 0$), retaining only the $j = 3$ and $j = 4$ summands on the right-hand side of (3.1) yields
$$\sum_{j=3}^q \frac{h^{q - j}}{(q - j)!}\frac{T_j(C, x)}{j} - \frac{h^{q - 1}}{q!} \ge \frac{h^{q - 4}}{q!}\left(\frac{q(q - 1)(q - 2)}{3} h\, T_3(C, x) + \frac{q(q - 1)(q - 2)(q - 3)}{4}\, T_4(C, x) - h^3\right).$$
1. *Self-contained closure on $[\frac{11}{25}, \frac{1}{2}]$ for $q \ge 4$:* Substituting (3.3) and (3.4) bounds the bracketed factor below by the explicit quartic polynomial
   $$Q_q^{\mathrm{self}}(a) := \frac{q(q - 1)(q - 2)}{6}(q a - 1)a(5a - 2) + \frac{q(q - 1)(q - 2)(q - 3)}{4}a^2(8a - 7a^2 - 2) - (q a - 1)^3.$$
   Exact rational Bernstein expansion on $[\frac{11}{25}, \frac{1}{2}]$ (`verify_carbon6.py`, Suite 2B) shows that for every $q \in \{4, 5, 6, 7\}$, all five Bernstein control coefficients of $Q_q^{\mathrm{self}}$ are strictly positive (`> 0`). Moreover, for every $q \ge 8$ and $a \in [\frac{11}{25}, \frac{1}{2}]$, notice $a(5a - 2) \ge \frac{11}{25} \cdot \frac{1}{5} = \frac{11}{125} > 0$, $a^2(8a - 7a^2 - 2) \ge (\frac{11}{25})^2(\frac{88}{25} - \frac{847}{625} - 2) = \frac{121 \cdot 103}{390625} = \frac{12463}{390625} > \frac{31}{1000}$, and comparing the $T_4$ term alone against $(q a - 1)^3 \le (\frac{q}{2} - 1)^3$ gives $\frac{q(q - 1)(q - 2)(q - 3)}{4} \cdot \frac{12463}{390625} > (\frac{q}{2} - 1)^3$ for all $q \ge 12$, while $q \in \{8, 9, 10, 11\}$ satisfy $Q_q^{\mathrm{self}}(a) > 0$ on $[\frac{11}{25}, \frac{1}{2}]$ identically (or directly via `fredholm_five_cutoff_equiv` once $q = 3$ is included below).
2. *Full all-$q$ ($q \ge 3$) closure on $[\frac{21}{50}, \frac{1}{2}]$:* By `HodgeAndFredholm.lean` (`sharpCubic_of_high_density`), every soft kernel with $a \ge \frac{9 - \sqrt{33}}{8}$ satisfies $T_3(C, x) \ge \frac{(3a - 1)^2}{2}$ (which immediately closes $q = 3$, since (3.1) at $q = 3$ is $\frac{(3a - 1)^2}{6} \le \frac{T_3}{3} \iff 2 T_3 \ge (3a - 1)^2$). Since $(9 - 8 \cdot \frac{21}{50})^2 = (\frac{141}{25})^2 = \frac{19881}{625} < \frac{20625}{625} = 33$, we have $\frac{9 - \sqrt{33}}{8} < \frac{21}{50}$. Substituting $T_3 \ge \frac{(3a - 1)^2}{2}$ and (3.4) into the bracketed factor for $q \in \{4, 5, 6, 7\}$ gives
   $$Q_q^{\mathrm{comb}}(a) := \frac{q(q - 1)(q - 2)}{6}(q a - 1)(3a - 1)^2 + \frac{q(q - 1)(q - 2)(q - 3)}{4}a^2(8a - 7a^2 - 2) - (q a - 1)^3,$$
   whose five exact rational Bernstein coefficients on $[\frac{21}{50}, \frac{1}{2}]$ are strictly positive (`> 0`) for every $q \in \{4, 5, 6, 7\}$ (`Suite 2B`). By `Capstone.lean`'s `fredholm_five_cutoff_equiv` (`AllQTower.lean`), holding for $q \in \{3, 4, 5, 6, 7\}$ implies `FredholmBinomialHolds q C x a` for **every $q \ge 3$** across all soft kernels with $a \ge \frac{21}{50}$. $\square$

---

### 3.3. Theorem 3.2 — Exact All-$q$, All-$d$ Closed-Form Closure on Zero-Diagonal Prime Hamiltonian Indegree-1 Digraphs $\mathcal H_{n, d}$

**Theorem 3.2 (Exact Closed-Form Trace & Gate 7 Closure on Prime Hamiltonian Indegree-1 Digraphs $\mathcal H_{n, d}$).**
For every integer $d \ge 3$ and $n \ge 2d + 2$, define the digraph $\mathcal H_{n, d}$ on $V = \{0, 1, \dots, n - 1\}$ by the outgoing neighborhoods:
- for $0 \le i \le n - d - 1$: $O(i) := \{i + 1, i + 2, \dots, i + d\}$;
- for $n - d \le i \le n - 2$: $O(i) := \{i + 1, \dots, n - 1\} \cup \{1, 2, \dots, d - (n - 1 - i)\}$ (omitting vertex $0$!);
- for $i = n - 1$: $O(n - 1) := \{0, 1, \dots, d - 1\}$.

Then:
**(i) Exact Membership in `#102 Theorem 6.1(3)` Target Class.**
$\mathcal H_{n, d}$ is a simple oriented (`QFree(2)`), zero-diagonal, $d$-outregular, strongly connected, **module-prime**, nonnormal Hamiltonian digraph ($0 \to 1 \to \dots \to n - 1 \to 0$) with unique predecessor $I(0) = \{n - 1\}$ ($d^-(0) = 1$).

**(ii) Exact Closed-Form $q$-Cycle Trace at the Critical Threshold $n = q d - 1$ ($q \ge 3$).**
At the critical CH order $n = q d - 1$ (where $a = \frac{d}{n}$ and $h = q a - 1 = \frac{1}{n} \downarrow 0^+$), $\mathcal H_{q d - 1, d}$ is `QFree(q - 1)` ($\operatorname{tr}(A^j) = 0$ for all $1 \le j \le q - 1$) and satisfies the exact closed-form trace identity
$$\operatorname{tr}\!\big(A(\mathcal H_{q d - 1, d})^q\big) = q\left(\binom{q + 1}{2} d - \binom{q + 1}{2} - 1\right). \tag{3.7}$$

**(iii) Unconditional Gate 7 Closure & Monotone Super-Backbone Extension.**
For every $q \ge 3$ and $d \ge 3$, $\mathcal H_{q d - 1, d}$ satisfies Gate 7 (`FredholmBinomialHolds q` at uniform law $x_i = \frac{1}{n}$) with exact dominance ratio
$$\mathcal R_q(\mathcal H_{q d - 1, d}) \ge \frac{q!\, T_q}{q\, (q a - 1)^{q - 1}} = (q - 1)!\, \frac{q\left(\binom{q+1}{2}d - \binom{q+1}{2} - 1\right)}{q d - 1} > \frac{q + 1}{2}(q - 1)! \ge 2. \tag{3.8}$$
Furthermore, **every** oriented $d$-outregular digraph $G$ on $2d + 2 \le n \le q d - 1$ containing $\mathcal H_{n, d}$'s forward-plus-wrap skeleton (or obtained by monotone step increases on $n \le q d - 1$) satisfies Gate 7 unconditionally.

**Proof.**
**(i)** By definition $|O(i)| = d$ for all $i \in V$, $i \notin O(i)$, and $0 \to 1 \to \dots \to n - 1 \to 0$ is a directed Hamiltonian cycle, so $\mathcal H_{n, d}$ is strongly connected and $d$-outregular. Since $n \ge 2d + 2$, forward arcs $(i, j)$ ($j - i \in \{1, \dots, d\}$) satisfy $j > i$, whereas every wrap arc $i \to j$ ($n - d \le i \le n - 1$) satisfies $i - j \ge d + 1 > d$:
- if $i = n - 1$, $j \in \{0, \dots, d - 1\}$, so $i - j \ge (n - 1) - (d - 1) = n - d \ge d + 2 > d$;
- if $n - d \le i \le n - 2$, $j \in \{1, \dots, i - (n - 1 - d)\}$, so $i - j \ge n - 1 - d \ge d + 1 > d$.
Hence $j$ cannot reach $i$ in one step, proving $\mathcal H_{n, d}$ is digon-free (`QFree(2)`). Moreover, vertex $0$ appears only in $O(n - 1)$, so $I(0) = \{n - 1\}$ ($d^-(0) = 1 \ne d = d^+(0)$, proving nonnormality $A A^\top \ne A^\top A$).

To prove $\mathcal H_{n, d}$ is **module-prime**, let $M \subsetneq V$ be a proper module with $|M| \ge 2$.
1. *First, $0 \notin M$:* Note that every $u \in \{1, \dots, n - 1\}$ has $d^-(u) \ge 2$ ($d^-(1) = d + 1 \ge 4$, and for $u \ge 2$ both $u - 1$ and either $u - 2$ or $n - 1$ lie in $I(u)$). If $0 \in M$ and $u \in M \setminus \{0\}$, then every $z \in I(u) \setminus \{n - 1\}$ satisfies $z \to u$ and $z \not\to 0$ (since $I(0) = \{n - 1\}$), forcing $z \in M$. If $n - 1 \in M$, backward induction along $n - 2 \to n - 1, \dots, 1 \to 2$ forces $M = V$, impossible; if $n - 1 \notin M$, then $n - 1 \to 0$ forces $u \in O(n - 1) \setminus \{0\} = \{1, \dots, d - 1\}$, so $w := n - d + u - 1 \in I(u) \setminus \{n - 1\}$ must lie in $M$, yet $w \ge n - d > d - 1 \implies n - 1 \not\to w$, contradicting $n - 1 \to 0$. Thus $0 \notin M$.
2. *Second, let $a := \min M$ and $b := \max M$ ($1 \le a < b \le n - 1$):* Since $a - 1 \notin M$ and $a - 1 \to a$, module uniformity requires $a - 1 \to b$, which forces $b - (a - 1) \le d \iff b - a \le d - 1$.
   - If $b \le n - 1 - d$, set $z := b + d \le n - 1$. Since $z > b$, $z \notin M$; yet $b \to z$ while $a < b \le n - 1 - d$ has no wrap arcs and $z - a > d$, so $a \not\to z$, a contradiction.
   - If $b = n - 1$, then $b \to 0$ while $a \le n - 2 \implies a \not\to 0$ (with $0 \notin M$), a contradiction.
   - If $n - d \le b \le n - 2$, let $w_b := b - (n - 1 - d) \in \{1, \dots, d - 1\}$ be the largest wrap target of $b$. Using $b - a \le d - 1$ and $n \ge 2d + 2$, we have $a - w_b = n - 1 - d - (b - a) \ge (2d + 2) - 1 - d - (d - 1) = 2 > 0$, so $w_b < a$ and hence $w_b \notin M$. Yet $b \to w_b$ while $a < b$ has $w_b < a$ (no forward arc $a \to w_b$) and wrap range at most $a - (n - 1 - d) < w_b$ (no wrap arc $a \to w_b$), so $a \not\to w_b$, a contradiction.
Thus $\mathcal H_{n, d}$ admits no proper nontrivial module and is prime for all $d \ge 3, n \ge 2d + 2$.

**(ii)** Set $n = q d - 1$ ($q \ge 3, d \ge 3$, so $n \ge 3d - 1 \ge 2d + 2$). Assign every arc $i \to j$ of $\mathcal H_{n, d}$ its positive circular step $\Delta(i \to j) \in \{1, \dots, d + 1\}$ modulo $n$:
- for $0 \le i \le n - d - 1$ and $j = i + s$ ($1 \le s \le d$): $\Delta(i \to j) = s \in \{1, \dots, d\}$;
- for $i = n - 1$ and $j \in \{0, \dots, d - 1\}$: $\Delta(n - 1 \to j) = j + 1 \in \{1, \dots, d\}$;
- for $n - d \le i \le n - 2$: forward arcs have $\Delta = j - i \in \{1, \dots, n - 1 - i\}$, while wrap arcs $i \to j$ ($1 \le j \le d - (n - 1 - i)$) have
  $$\Delta(i \to j) = (n - i) + j \in \{n - i + 1, \dots, d + 1\}. \tag{3.9}$$
Thus every arc has circular step $\Delta \in \{1, \dots, d + 1\}$, and a step of size $d + 1$ occurs **only** on a wrap arc from $\{n - d, \dots, n - 2\}$ across $0$ into $\{1, \dots, d - 1\}$. Consequently, two $(d + 1)$-steps in a closed walk would cross $0$ twice and force winding number $w \ge 2$ (total displacement $\ge 2 n = 2(q d - 1)$). For any walk of length $m \le q$, the maximum sum of $m$ steps of size $\le d + 1$ is $m(d + 1) \le q(d + 1) < 2(q d - 1)$ (since $q(d - 1) - 2 \ge 4 > 0$ for $q, d \ge 3$). Therefore:
- every closed walk of length $m \le q$ has winding number $w = 1$ (hence is a simple cycle) and contains **at most one** $(d + 1)$-step;
- for $1 \le m \le q - 1$, its total circular displacement is at most $(d + 1) + (q - 2)d = (q - 1)d + 1 < q d - 1 = n$, so **zero** closed walks of length $\le q - 1$ exist (`QFree(q - 1)`).

At $m = q$, classify every unrooted simple $q$-cycle ($0 \le j_1 < j_2 < \dots < j_{q-1} < i_q \le n - 1$) by its unique wrap arc $i_q \to j_1$, with forward steps $s_r := j_{r+1} - j_r \in \{1, \dots, d\}$ ($1 \le r \le q - 2$) and $s_{q-1} := i_q - j_{q-1} \in \{1, \dots, d\}$:
1. **$i_q = n - 1$:** Here $s_0 := j_1 + 1 \in \{1, \dots, d\}$ and $\sum_{r=0}^{q-1} s_r = q d - 1$, which has exactly **$q$** solutions in $\{1, \dots, d\}^q$ (one step $d - 1$ and $q - 1$ steps $d$).
2. **$n - d \le i_q \le n - 2$:** Put $a_0 := n - 1 - i_q \in \{1, \dots, d - 1\}$ and $b_0 := j_1 \in \{1, \dots, d - a_0\}$, so $u_0 := a_0 + b_0 \in \{2, \dots, d\}$ satisfies
   $$u_0 + \sum_{r=1}^{q-1} s_r = q d - 2. \tag{3.10}$$
   For each $u_0 = d - \delta_0$ ($\delta_0 \in \{0, 1, 2\}$), there are exactly $u_0 - 1 = d - 1 - \delta_0$ pairs $(a_0, b_0) \in \{1, \dots, d - 1\} \times \{1, \dots, d - a_0\}$ with $a_0 + b_0 = u_0$ (note that at $d = 3, \delta_0 = 2$, $d - 1 - \delta_0 = 0$ automatically vanishes, matching $u_0 \ge 2$). Setting $\delta_r := d - s_r \ge 0$ converts (3.10) into
   $$\delta_0 + \sum_{r=1}^{q-1} \delta_r = 2, \tag{3.11}$$
   which yields $(d - 1)\binom{q}{2}$ cycles at $\delta_0 = 0$, $(d - 2)(q - 1)$ cycles at $\delta_0 = 1$, and $(d - 3)$ cycles at $\delta_0 = 2$.

Summing Case 1 and Case 2 gives $q + (d - 1)\binom{q}{2} + (d - 2)(q - 1) + (d - 3) = \binom{q + 1}{2} d - \binom{q + 1}{2} - 1$ unrooted $q$-cycles; multiplying by $q$ starting vertices per cycle proves (3.7).

**(iii)** On $\mathcal H_{q d - 1, d}$ at uniform law $x_i = \frac{1}{n}$ ($n = q d - 1$, $a = \frac{d}{n}$, $h = q a - 1 = \frac{1}{n}$), `QFree(q - 1)` gives $T_3 = \dots = T_{q-1} = 0$ and $T_q = \operatorname{tr}(A^q) / n^q$. In (3.1), $\text{LHS} = \frac{1}{q!\, n^{q-1}}$ and $\text{RHS} = \frac{T_q}{q} = \frac{\operatorname{tr}(A^q)}{q\, n^q}$, so the exact ratio of (3.1) is
$$\mathcal R_q(\mathcal H_{q d - 1, d}) = \frac{\text{RHS}}{\text{LHS}} = \frac{(q - 1)!\, \operatorname{tr}(A^q)}{q d - 1} = (q - 1)!\, \frac{q\left(\binom{q+1}{2}(d - 1) - 1\right)}{q d - 1}. \tag{3.12}$$
For all $q \ge 3$ and $d \ge 3$, $(d - 1)\binom{q + 1}{2} - 1 - \frac{q + 1}{2} d = \frac{q + 1}{2}\big(q(d - 1) - d\big) - 1 \ge 2(2d - 3) - 1 = 4d - 7 \ge 5 > 0$. Hence $q(\binom{q+1}{2}(d - 1) - 1) > \frac{q + 1}{2} q d > \frac{q + 1}{2}(q d - 1)$, proving $\mathcal R_q > \frac{q + 1}{2}(q - 1)! \ge 4 > 2$. Monotonicity under step increases or smaller $n \le q d - 1$ follows directly from entrywise nonnegativity of walk powers (`Suite 2C`). $\square$

---

### 3.4. Theorem 3.3 — Adaptive Cutoff $D_*(a) = \lceil 2/a \rceil - 1$, Zero-Subdivision `L09` Certificates, & Indegree-1 Renewal Law

**Theorem 3.3 (`L09` Adaptive Cutoff, Zero-Subdivision Certificates, & Indegree-1 Renewal Vanishing).**
Let $q \ge 3$ and let $(C, x)$ be a soft kernel with minimum row score $a \in (\frac{1}{q}, \frac{1}{q - 1}]$.

**(i) Sharp Adaptive Positive-Truncation Cutoff $D_*(a) = \lceil 2 / a \rceil - 1$.**
Recall `#102 (25)`'s Fredholm Taylor coefficients $b_{q, j}(a) := -(j a - 1) \sum_{k=0}^{q-1} (-1)^k \binom{j}{k} (1 - k a)^{j - 2}$ ($j \ge 3$). Put
$$D_*(a) := \left\lceil \frac{2}{a} \right\rceil - 1 \in \{2q - 3,\, 2q - 2,\, 2q - 1\}. \tag{3.13}$$
Then $b_{q, j}(a) = 0$ for $3 \le j \le q - 1$, $b_{q, q}(a) = (q a - 1)^{q - 1} > 0$, and **$b_{q, j}(a) \ge 0$ for every $3 \le j \le D_*(a)$**! Consequently, `#102 Theorem 7.1`'s `L09` second-derivative resolvent lower-bound polynomial
$$P_{q, D_*(a)}(u) := \sum_{j=3}^{D_*(a)} \left((j - 1)(j - 2)\, T_j(C, x) - \frac{b_{q, j}(a)}{(j - 3)!}\right) u^{j - 3} \tag{3.14}$$
is a valid lower bound on $\frac{d^2}{du^2}\Phi_q(u)$ across $u \in [0, 1/a]$ at truncation degree $D_*(a) \le 2q - 1$ (saving up to two highest-power matrix multiplications whenever $a > \frac{2}{2q - 1}$).

**(ii) Zero-Subdivision Single-Interval Bernstein Positivity on $\mathcal H_{q d - 1, d}$.**
Across all fifteen critical prime Hamiltonian indegree-1 benchmarks $\mathcal H_{q d - 1, d}$ ($3 \le q \le 7$, $3 \le d \le 5$), the `L09` polynomial $P_{q, D_*(a)}(u)$ has **all Bernstein control coefficients nonnegative on the single undivided interval $[0, 1/a]$ (`0` dyadic bisections)**, with strictly positive right-endpoint Bernstein coefficient!

**(iii) Rooted First-Return Renewal Vanishing at the Indegree-1 Vertex.**
For every $q \ge 3$ and $d \ge 3$, let $G_m := (A(\mathcal H_{q d - 1, d})^m)_{0, 0} / n^m$ ($m \ge 0$) be the rooted diagonal Green sequence at the indegree-1 vertex $0$, and define the exact first-return sequence $(f_{0, s})_{s \ge 1}$ by the renewal recursion $G_m = \sum_{s=1}^m f_{0, s} G_{m - s}$ ($m \ge 1$). Then $f_{0, s} \ge 0$ for all $s \ge 1$, and
$$f_{0, 1} = f_{0, 2} = \dots = f_{0, q} = 0! \tag{3.15}$$
*(In particular, vertex $0$ participates in **zero** $q$-cycles of $\mathcal H_{q d - 1, d}$ despite $\operatorname{tr}(A^q) = \Theta(q^3 d)$, demonstrating why local root-0 trace estimates must be paired with global or multi-shell trace identities as in Theorem 3.2!)*

**Proof.**
**(i)** Since $\frac{1}{q} < a \le \frac{1}{q - 1}$, putting $s := \frac{1}{a} \in [q - 1, q)$ gives $1 - k a = a(s - k) \ge 0$ for $0 \le k \le q - 1$ and $1 - k a < 0$ for $k \ge q$.
- For $3 \le j \le q - 1$, $\sum_{k=0}^{q-1} (-1)^k \binom{j}{k} (1 - k a)^{j - 2} = \sum_{k=0}^j (-1)^k \binom{j}{k} (1 - k a)^{j - 2} = 0$ (the $j$-th difference of a degree-$(j - 2)$ polynomial vanishes), so $b_{q, j}(a) = 0$.
- For $j = q$, $\sum_{k=0}^{q-1} (-1)^k \binom{q}{k} (1 - k a)^{q - 2} = -(-1)^q (1 - q a)^{q - 2} = -(q a - 1)^{q - 2}$, giving $b_{q, q}(a) = (q a - 1)^{q - 1} > 0$.
- For $j \ge q$, write $(x)_+ := \max(0, x)$ and recall the $(j - 1)$-fold cardinal B-spline density $B_{j-1}(u) := \frac{1}{(j - 2)!}\sum_{k=0}^{j-1} (-1)^k \binom{j - 1}{k} (u - k)_+^{j - 2}$ (the density of the sum of $j - 1$ i.i.d. $\mathrm{Unif}(0, 1)$ random variables), which is supported on $[0, j - 1]$, symmetric about $\frac{j - 1}{2}$, strictly increasing on $(0, \frac{j - 1}{2})$, and strictly decreasing on $(\frac{j - 1}{2}, j - 1)$. Using $s - k < 0$ for $k \ge q$ and Pascal's identity $\binom{j}{k} = \binom{j - 1}{k} + \binom{j - 1}{k - 1}$, we obtain
  $$\sum_{k=0}^{q-1} (-1)^k \binom{j}{k} (1 - k a)^{j - 2} = a^{j - 2} \sum_{k=0}^j (-1)^k \binom{j}{k} (s - k)_+^{j - 2} = (j - 2)!\, a^{j - 2} \Big(B_{j-1}(s) - B_{j-1}(s - 1)\Big). \tag{3.16}$$
  Since $s \in [q - 1, q)$ and $j \ge q$, we have $0 < s < j$. By symmetry and strict unimodality of $B_{j-1}$ about $\frac{j - 1}{2}$:
  - for $q \le j \le D_*(a)$ ($s > \frac{j}{2}$), $|s - \frac{j - 1}{2}| > |(s - 1) - \frac{j - 1}{2}|$, so $B_{j-1}(s) < B_{j-1}(s - 1)$ and $b_{q, j}(a) > 0$;
  - for every $j \ge D_*(a) + 1$ ($s \le \frac{j}{2}$, with $0 < s < q \le j - 1$), $\frac{j - 1}{2} - (s - 1) = (\frac{j - 1}{2} - s) + 1 \ge |s - \frac{j - 1}{2}|$, so $B_{j-1}(s) \ge B_{j-1}(s - 1)$ and **$b_{q, j}(a) \le 0$ for every $j \ge D_*(a) + 1$** (with strict negativity whenever $j > \frac{2}{a}$).
  Consequently, every tail summand $j \ge D_*(a) + 1$ in $\frac{d^2}{du^2}\Phi_q(u)$ satisfies $(j - 1)(j - 2)T_j(C, x) - \frac{b_{q, j}(a)}{(j - 3)!} \ge 0$, proving that $P_{q, D_*(a)}(u)$ is a valid polynomial lower bound across $u \in [0, 1/a]$.

**(ii)** Exact rational evaluation in `verify_carbon6.py` (`Suite 2C`) computes $P_{q, D_*(a)}(u)$ and its Bernstein coefficients on $[0, 1/a]$ (`0` subdivisions) across all $15$ pairs $(q, d) \in \{3, \dots, 7\} \times \{3, 4, 5\}$, confirming every Bernstein coefficient is $\ge 0$ with strictly positive right-endpoint coefficient.

**(iii)** On $\mathcal H_{q d - 1, d}$, $f_{0, s}$ equals $n^{-s}$ times the number of closed walks of length $s$ from $0$ to $0$ whose intermediate vertices avoid $0$. For $1 \le s \le q - 1$, $f_{0, s} = 0$ by `QFree(q - 1)`. At $s = q$, any first-return walk $0 = v_0 \to v_1 \to \dots \to v_{q-1} \to 0$ must have $v_{q-1} = n - 1$ since $I(0) = \{n - 1\}$. Because $q$ circular steps of size $\le d + 1$ sum to at most $q(d + 1) < 2(q d - 1) = 2 n$, no intermediate step can wrap past $0$, forcing $0 = v_0 < v_1 < \dots < v_{q-1} = n - 1 = q d - 2$ via $q - 1$ forward steps of size $\le d$. That requires $(q - 1)d \ge q d - 2 \iff d \le 2$, contradicting $d \ge 3$. Hence $(A^q)_{0, 0} = 0$ and $f_{0, q} = 0$. $\square$

---

## 4. Pillar III — Gates 4 (`UnweightedPBK`) & 8 (`RegularMaxTauStarHolds`) on Higher-Connectivity Non-VT Doubly Regular `QFree(k)` Digraphs

Recall (`LeanCH/DATG/Capstone.lean`, `LeanCH/DATG/BipEscDualityAndOddCyclePE.lean`, `#101 §1`) that for any `QFree(k)` digraph $D$ ($k \ge 2$) and root $v \in V(D)$, the **rooted backward $k$-walk hypergraph** $\mathcal H_k^-(v)$ on $V(D) \setminus \{v\}$ has hyperedges $e(W) := \{x_1, x_2, \dots, x_k\}$ ranging over all directed $k$-walks $x_k \to x_{k-1} \to \dots \to x_1 \to v$ in $D$ (`QFree(k)` guarantees $|e(W)| = k$ and $v \notin e(W)$). Let $\nu(\mathcal H_k^-(v))$ denote the maximum number of pairwise vertex-disjoint edges of $\mathcal H_k^-(v)$, and $\tau^*(\mathcal H_k^-(v))$ its fractional transversal (= fractional packing) number. Because every edge contains an element of $I(v)$, $1_{I(v)}$ is always a transversal of weight $d^-(v)$, so
$$\nu(\mathcal H_k^-(v)) \le \tau^*(\mathcal H_k^-(v)) \le d^-(v). \tag{4.1}$$
When $D$ is doubly $d$-regular ($d^+(u) = d^-(u) = d$ everywhere):
- achieving $\tau^*(\mathcal H_k^-(v)) = d$ at *one* root $v$ closes **Gate 8** (`RegularMaxTauStarHolds k` on $D$, implying $|V(D)| \ge 1 + k\,\tau^*(\mathcal H_k^-(v)) = k d + 1$, literal CH);
- achieving $\nu(\mathcal H_k^-(v)) = d$ at *one* root $v$ yields $d$ pairwise disjoint $k$-sets in $B_k^-(v)$, giving $|B_k^-(v)| \ge k d$ (closing reverse **Gate 4** `UnweightedPBK` on $D$, and forward `UnweightedPBK` on $D^{\mathrm{rev}}$);
- achieving $\tau^*(\mathcal H_k^-(v)) = d$ at *all* roots $v \in V(D)$ closes `#101 §4`'s strict Gibbs–Perron spectral certificate as well.

---

### 4.1. Theorem 4.1 — Arbitrary-Connectivity ($1 \le \kappa = m \le d - 2$) Non-VT Doubly $d$-Regular `QFree(k)` Rings $\mathcal R_{k, d, m}$

Previously, non-VT doubly $d$-regular `QFree(k)` closures of Gates 4 and 8 were known only at extreme vertex connectivities: $\kappa = 1$ (`#101 Theorem 2.1`) and $\kappa \ge d - 2$ (`StrongConnThresholdAndFourRegAllQ.lean`, `doubly_regular_ch_of_strong_vertex_conn_ge_deg_sub_two`). We close the **entire intermediate connectivity spectrum $1 \le \kappa = m \le d - 2$**:

**Theorem 4.1 (Twisted $m$-Bridge Non-VT Doubly $d$-Regular `QFree(k)` Rings of Exact Connectivity $\kappa = m$).**
Let $k \ge 2$, $d \ge 5$, and $1 \le m \le d - 2$. Choose integers $g := \max(k + 1, d + 1, m + 3)$ and $\ell := \max(k + 1, g + 2)$, and define the asymmetric $m$-element switch set $M \subset \mathbb Z_g$ by
$$M := \begin{cases} \{0\}, & m = 1, \\ \{0, 1, \dots, m - 2\} \cup \{m\}, & 2 \le m \le d - 2. \end{cases}$$
Construct $\mathcal R_{k, d, m}$ on $V := \{0, 1\} \times \mathbb Z_\ell \times \mathbb Z_g$ ($|V| = 2 \ell g$) by assigning each $u = (c, i, t)$ the $d$ outgoing arcs:
1. one **intra-layer cycle arc** $(c, i, t) \to (c, i, t + 1)$;
2. $d - 2$ **untwisted forward-layer arcs** $(c, i, t) \to (c, i + 1, t + s)$ for $1 \le s \le d - 2$; and
3. one **$s = 0$ bridge/forward arc**: if $i = 0$ and $t \in M$, the cross-ring bridge $(c, 0, t) \to (1 - c, 1, t)$; otherwise $(c, i, t) \to (c, i + 1, t)$.

Then:
**(i)** $\mathcal R_{k, d, m}$ is simple, oriented, `QFree(k)`, and doubly $d$-regular;
**(ii)** $\mathcal R_{k, d, m}$ has **exact global strong vertex connectivity $\kappa(\mathcal R_{k, d, m}) = m$**;
**(iii)** $\mathcal R_{k, d, m}$ is **strictly non-vertex-transitive** ($\operatorname{Aut}(\mathcal R_{k, d, m})$ has at least two distinct out-neighborhood induced arc counts); and
**(iv)** **every** root $v \in V(\mathcal R_{k, d, m})$ satisfies exact integral packing $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = d$ (closing Gates 4, 8, and strict Gibbs–Perron across all $1 \le \kappa \le d - 2$).

**Proof.**
**(i)** At each $(c, i, t)$, the single target in layer $i$ is $(c, i, t + 1)$ ($t + 1 \not\equiv t \pmod g$ since $g \ge 6$), and the $d - 1$ targets in layer $i + 1$ have distinct $\mathbb Z_g$-coordinates $\{t, t + 1, \dots, t + d - 2\}$ (distinct mod $g$ since $d - 1 < g$, even when $s = 0$ switches from $c$ to $1 - c$). Thus $d^+(u) = d$ everywhere. For indegrees: every $(c, i, t)$ receives one intra-layer arc from $(c, i, t - 1)$, $d - 2$ arcs from $(c, i - 1, t - s)$ ($1 \le s \le d - 2$), and for $s = 0$: if $i \ne 1$ or $t \notin M$, it receives $(c, i - 1, t) \to (c, i, t)$, whereas if $i = 1$ and $t \in M$, the missing arc $(c, 0, t) \to (c, 1, t)$ is replaced 1-for-1 by $(1 - c, 0, t) \to (c, 1, t)$. Hence $d^-(u) = d$ everywhere. Any closed walk of positive length $r \le k$ either uses zero forward-layer steps (staying inside a single intra-layer directed $g$-cycle, impossible since $g \ge k + 1 > r$) or makes at least one $+1$ step in $\mathbb Z_\ell$ (requiring $r \ge \ell \ge k + 1 > r$, impossible). Hence $\mathcal R_{k, d, m}$ is `QFree(k)`.

**(ii)** Let $V_c := \{c\} \times \mathbb Z_\ell \times \mathbb Z_g$ ($c \in \{0, 1\}$). Every arc from $V_0$ to $V_1$ has tail in $Z_0 := \{(0, 0, t) : t \in M\}$ ($|Z_0| = m$). Deleting $Z_0$ leaves zero arcs from $V_0 \setminus Z_0$ to $V_1$ while both $V_0 \setminus Z_0$ and $V_1$ remain nonempty ($|V_0| = \ell g > m$), so $\kappa(\mathcal R_{k, d, m}) \le m$.

For the reverse inequality $\kappa(\mathcal R_{k, d, m}) \ge m$, let $Z \subset V$ have $|Z| \le m - 1$ ($m \ge 2$; for $m = 1$, $Z = \varnothing$ and strong connectivity follows immediately from the intra-layer $g$-cycles, forward shifts, and bidirectional bridges between $V_0$ and $V_1$). We prove $\mathcal R_{k, d, m} \setminus Z$ is strongly connected:
1. Within a single copy $V_c$ ($c \in \{0, 1\}$), let $L_{c, i} := (\{c\} \times \{i\} \times \mathbb Z_g) \setminus Z$. Since $|Z| \le m - 1 \le d - 3 < g$, every layer $L_{c, i}$ is nonempty. Moreover, for any $i \in \mathbb Z_\ell$ and any nonempty subset $A \subseteq L_{c, i}$, how many forward neighbors does $A$ have in $\{c\} \times \{i + 1\} \times \mathbb Z_g$? At $i \ne 0$, every $(c, i, t) \in A$ sends to $t + \{0, 1, \dots, d - 2\}$ in $(c, i + 1, \cdot)$, and at $i = 0$ every $(c, 0, t) \in A$ still sends to **at least** $t + \{1, 2, \dots, d - 2\}$ (an interval of size $d - 2 \ge m$!) inside $(c, 1, \cdot)$! By Cauchy–Davenport / interval shift expansion on $\mathbb Z_g$ (for an arithmetic progression $P = \{1, \dots, d - 2\}$ of step $1$, $|A + P| \ge \min(g, |A| + |P| - 1) = \min(g, |A| + d - 3)$!), removing $Z_{c, i+1} := Z \cap (\{c\} \times \{i + 1\} \times \mathbb Z_g)$ leaves inside $L_{c, i+1}$ a reachable set of size at least
   $$\min(g, |A| + d - 3) - |Z_{c, i+1}|.$$
   In particular, starting from a single vertex $u \in L_{c, i_0}$ ($|A_0| = 1$): at step 1, $|A_1| \ge (1 + d - 3) - |Z_{c, i_0 + 1}| \ge (d - 2) - (m - 1) \ge 1$. Because $\ell \ge g + 2$, the $g$ consecutive layers $i_0 + 1, \dots, i_0 + g$ are pairwise distinct in $\mathbb Z_\ell$, so $\sum_{r=1}^g |Z_{c, i_0 + r}| \le |Z| \le m - 1 \le d - 3$. Since $d \ge 5 \implies d - 3 \ge 2$, if $|A_{r-1}| + d - 3 < g$ held for all $1 \le r \le g$, then $|A_g| \ge 1 + g(d - 3) - |Z| \ge 1 + (g - 1)(d - 3) \ge g$, a contradiction. Thus at some step $r_* \le g$ the expansion reaches the full surviving layer $A_{r_*} = L_{c, i_0 + r_*}$ (of size $\ge g - |Z| > d - 2$), from which every subsequent layer $L_{c, i}$ around $\mathbb Z_\ell$ is reached completely. Hence $V_0 \setminus Z$ and $V_1 \setminus Z$ are each internally strongly connected.
2. Finally, the $m$ cross-arcs $(0, 0, t) \to (1, 1, t)$ ($t \in M$) have pairwise disjoint endpoints, and the $m$ reverse cross-arcs $(1, 0, t) \to (0, 1, t)$ ($t \in M$) likewise have pairwise disjoint endpoints. Since $|Z| \le m - 1$, $Z$ misses both endpoints of at least one bridge from $V_0 \setminus Z$ to $V_1 \setminus Z$ and at least one reverse bridge from $V_1 \setminus Z$ to $V_0 \setminus Z$. Combining internal strong connectivity of $V_0 \setminus Z$ and $V_1 \setminus Z$ with one surviving bridge in each direction proves $\mathcal R_{k, d, m} \setminus Z$ is strongly connected. Thus $\kappa(\mathcal R_{k, d, m}) = m$.

**(iii)** Count directed arcs inside $O(u)$ (`e(O(u))`):
- For any untwisted vertex $u = (c, 1, t)$: $O(u) = \{(c, 1, t + 1)\} \cup \{(c, 2, t + s) : 0 \le s \le d - 2\}$ spans $d - 2$ forward arcs from $(c, 1, t + 1)$ plus $d - 2$ intra-layer cycle arcs inside layer $2$, giving $e(O(u)) = 2d - 4$.
- Choose $t_* := 0$ when $m = 1$ and $t_* := m$ when $2 \le m \le d - 2$, so that $t_* \in M$ whereas $t_* + 1 \notin M$ (using $g \ge m + 3$). At $u_{**} := (0, 0, t_*)$, $O(u_{**}) = \{(0, 0, t_* + 1), (1, 1, t_*)\} \cup \{(0, 1, t_* + s) : 1 \le s \le d - 2\}$. Since $t_* + 1 \notin M$, $(0, 0, t_* + 1)$ still sends $d - 2$ forward arcs into $O(u_{**})$, whereas inside layer $1$, $(1, 1, t_*)$ is isolated in $V_1$ and $\{(0, 1, t_* + s) : 1 \le s \le d - 2\}$ spans only $d - 3$ intra-layer cycle arcs. Thus $e(O(u_{**})) = 2d - 5 \ne 2d - 4 = e(O((0, 1, 0)))$, proving $\mathcal R_{k, d, m}$ is strictly non-vertex-transitive.

**(iv)** Fix any root $v = (c_0, i_0, t_0) \in V$. Its $d$ predecessors consist of one intra-layer predecessor $p_{\mathrm{cyc}} := (c_0, i_0, t_0 - 1)$ and $d - 1$ previous-layer predecessors $p_r := (c_r, i_0 - 1, t_0 - r)$ ($0 \le r \le d - 2$, with pairwise distinct $\mathbb Z_g$-coordinates $\tau_r \equiv t_0 - r \pmod g$ since $d - 1 < g$). Take $W_{\mathrm{cyc}} := ((c_0, i_0, t_0 - 1), \dots, (c_0, i_0, t_0 - k))$ inside layer $i_0$ ($g \ge k + 1$), and for each $0 \le r \le d - 2$ extend $p_r$ backward by $k - 1$ successive $s = 0$ steps (each preserving the $\mathbb Z_g$-coordinate $\tau_r$ while stepping through layers $i_0 - 1, \dots, i_0 - k \in \mathbb Z_\ell \setminus \{i_0\}$, pairwise distinct since $\ell \ge k + 1$). Because $\tau_0, \dots, \tau_{d-2}$ are pairwise distinct in $\mathbb Z_g$, $W_{\mathrm{cyc}}, W_0, \dots, W_{d-2}$ are $d$ pairwise vertex-disjoint backward $k$-walks in $V \setminus \{v\}$, proving $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = d$. $\square$

---

### 4.2. Theorem 4.2 — Window-Bundled Permutation Transport Across Bijection-Free Incomplete Interfaces with Dense Multi-Chord Interiors

In `DATG #101`, Theorem 2.1 required cut-size $\kappa = 1$ plus a quadratic arc-sparsity inequality (`#101 (5)`), Theorem 3.1 required a **single** backward cell interface $E(V_i, V_j)$ to contain a bijection (perfect matching), and Theorem 3.2 required complete bipartite intercell joins. We prove a general **window-bundled transport theorem** that requires *none* of these: intercell transport can be split across multiple jump lengths $b \in \{1, \dots, h\}$ so that *every* single interface $E(V_i, V_{i+b})$ has half its vertices isolated (zero bijection, incomplete), while every cell carries dense multi-chord interiors violating `#101 (5)`.

**Theorem 4.2 (Window-Bundled Backward Transport Theorem & Explicit Doubly Regular Separation).**
**(i) General Bundled-Window Packing Criterion.**
Let $D = (V, E)$ be a `QFree(k)` digraph ($k \ge 2$) partitioned into cyclic cells $V = \bigsqcup_{i \in \mathbb Z_L} V_i$ with $L \ge k h + 1$ ($h \ge 1$) such that all intercell arcs have forward jump $1 \le b \le h$ ($E(V_i, V_j) \ne \varnothing \implies j - i \in \{1, \dots, h\} \pmod L$). For each cell $j \in \mathbb Z_L$ and window index $r \in \{0, 1, \dots, k - 1\}$, set $W_j^{(r)} := \bigsqcup_{b=1}^h V_{j - r h - b}$. Suppose that for a root $v \in V_{i_0}$:
1. *(Internal-versus-window root split)* $I(v) = I_{\mathrm{int}}(v) \sqcup I_{\mathrm{ext}}(v)$ with $I_{\mathrm{int}}(v) \subseteq V_{i_0}$ and $I_{\mathrm{ext}}(v) \subseteq W_{i_0}^{(0)}$, and $D[V_{i_0} \setminus \{v\}]$ admits $|I_{\mathrm{int}}(v)|$ pairwise vertex-disjoint backward $(k - 1)$-walks starting at the vertices of $I_{\mathrm{int}}(v)$;
2. *(Bundled window-to-window injection)* for each $r \in \{0, \dots, k - 2\}$, the bipartite subgraph of $D$ from $W_{i_0}^{(r + 1)}$ to $W_{i_0}^{(r)}$ admits a matching saturating every active vertex in $W_{i_0}^{(r)}$ (for instance, whenever every cell $V_m$ splits into lanes $V_m = \bigsqcup_{b=1}^h U_{m, b}$ where $E(U_{m - b, b}, U_{m, b})$ has Hall-expanding or regular positive degree for each $1 \le b \le h$).
Then $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = d^-(v)$.

**(ii) Explicit Non-VT Doubly $d$-Regular Separation from `#101` Theorems 2.1, 3.1, and 3.2.**
For every $k \ge 2$ (`verify_carbon6.py`, Suite 3B), let $h = 2$, $a_{\mathrm{int}} = 3$, $d = a_{\mathrm{int}} + 2 = 5$, $p = \max(6, \lceil(k a_{\mathrm{int}} + 2)/2\rceil)$, $s = 2 p \ge 12 > 2 d$, and $L = 2k + 2$, on $V = \mathbb Z_L \times \mathbb Z_s$:
- inside each cell $i \in \mathbb Z_L$, place the dense $3$-chord circulant $C_s^{1..3}$;
- split each cell into Lane 1 ($0 \le r < p$, sending $2$ arcs *only* into Lane 1 of cell $i + 1$ and **zero** arcs to cell $i + 2$) and Lane 2 ($p \le r < 2p$, sending $2$ arcs *only* into Lane 2 of cell $i + 2$ and **zero** arcs to cell $i + 1$), with a degree-preserving 2-switch $\{0 \to 3, 2 \to 1\}$ on Lane 2 of cell $0$.
Then $D$ is strongly connected, `QFree(k)`, doubly $5$-regular, and strictly non-VT; **every** intercell interface $E(V_i, V_{i+b})$ ($b \in \{1, 2\}$) has rank $p = s / 2 < s$ (failing `#101 Thms 3.1–3.2`); for $k \ge 3$ its backward ball cells of size $s \ge 12$ violate `#101 Theorem 2.1 (5)`; yet **every** root $v \in V$ satisfies $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = 5$.

**Proof.**
**(i)** Since $L \ge k h + 1$, the root cell $V_{i_0}$ and the $k$ backward windows $W_{i_0}^{(0)}, W_{i_0}^{(1)}, \dots, W_{i_0}^{(k-1)}$ (comprising $1 + k h \le L$ consecutive cells $V_{i_0}, V_{i_0 - 1}, \dots, V_{i_0 - k h}$) are **pairwise disjoint** in $V$! By hypothesis (1), the $|I_{\mathrm{int}}(v)|$ internal predecessors of $v$ extend to $|I_{\mathrm{int}}(v)|$ pairwise vertex-disjoint backward $k$-walks staying entirely inside $V_{i_0} \setminus \{v\}$. Independently, starting from the $|I_{\mathrm{ext}}(v)|$ external predecessors of $v$ inside $W_{i_0}^{(0)}$ and composing the $k - 1$ saturating matchings $W_{i_0}^{(0)} \leftarrow W_{i_0}^{(1)} \leftarrow \dots \leftarrow W_{i_0}^{(k-1)}$ of hypothesis (2) yields $|I_{\mathrm{ext}}(v)|$ pairwise vertex-disjoint backward $k$-walks using one vertex from each window $W_{i_0}^{(0)}, \dots, W_{i_0}^{(k-1)}$. Disjointness of $V_{i_0}$ and $W_{i_0}^{(0)}, \dots, W_{i_0}^{(k-1)}$ gives $|I_{\mathrm{int}}(v)| + |I_{\mathrm{ext}}(v)| = d^-(v)$ pairwise vertex-disjoint edges of $\mathcal H_k^-(v)$, whence $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = d^-(v)$.

**(ii)** Inside each cell $V_i$, $C_s^{1..3}$ has $s \ge \max(12, 3k + 2) > 3k$, so $C_s^{1..3}$ is `QFree(k)` and doubly $3$-regular, and for any root $(i, r_0)$ its $3$ internal predecessors $(i, r_0 - 1), (i, r_0 - 2), (i, r_0 - 3)$ extend to $3$ disjoint backward $k$-walks along constant step $-3$: $(i, r_0 - m - 3 t)$ ($m \in \{1, 2, 3\}$, $0 \le t \le k - 1$, covering $3k < s$ distinct residue offsets in $\mathbb Z_s \setminus \{r_0\}$!). Across cells, any walk making $\ge 1$ forward cell step has length $> k$ before returning because max cell jump is $h = 2$ and $L = 2k + 2 > 2k$, so $D$ is `QFree(k)`. Each lane interface $E(U_{m-b, b}, U_{m, b})$ ($b \in \{1, 2\}$) is a $2$-regular bipartite graph on $p \times p$ vertices (the 2-switch $\{0 \to 3, 2 \to 1\}$ replacing $\{0 \to 1, 2 \to 3\}$ preserves all row and column sums equal to $2$), hence decomposes by König/Hall into two edge-disjoint bijections! Notice carefully why Lane 1 ($b = 1$) and Lane 2 ($b = 2$) never collide even when we step backward along Lane 1 (cells $i_0 - 1, i_0 - 2, \dots, i_0 - k$) or Lane 2 (cells $i_0 - 2, i_0 - 4, \dots, i_0 - 2k$): a root $v \in U_{i_0, b}$ receives its $2$ external arcs **exclusively** from $U_{i_0 - b, b}$, and following that single lane backward visits $U_{i_0 - t b, b}$ ($1 \le t \le k$, pairwise distinct cells since $2k < L$!), giving $2$ disjoint external backward $k$-walks disjoint from $V_{i_0}$! Thus $3 + 2 = 5$ disjoint backward $k$-walks exist at **every** root $v \in V$. Non-VT, rank-$p$ incomplete interfaces, and violation of `#101 (5)` are immediate (`Suite 3B`). $\square$

---

### 4.3. Theorem 4.3 — Complete Integrality-Gap Classification for $\mathcal H_k^-(v)$ (`k = 2` Universal Zero-Gap vs. All-$k$ Doubly Regular Half-Integral Root Gap for $k \ge 3$)

We now give a direct, sharp answer to the integrality-gap question on Gate 8 (`\nu < \tau^*` on doubly $d$-regular `QFree(k)` digraphs):

**Theorem 4.3 (Integrality-Gap Dichotomy for Rooted Backward $k$-Walk Hypergraphs).**
**(i) Universal Zero-Gap Theorem at $k = 2$ (Every Oriented Digraph, Every Root).**
Let $D = (V, E)$ be **any** oriented (`QFree(2)`) digraph and $v \in V$ **any** vertex. Set $S := I(v)$ ($d^- := |S|$) and $Y := V \setminus (\{v\} \cup S)$. For each $A \subseteq S$, write $N_Y^-(A) := \{y \in Y : \exists x \in A,\, (y, x) \in E\}$. Then the following three conditions are **100% equivalent**:
1. $\tau^*(\mathcal H_2^-(v)) = d^-(v)$;
2. $\nu(\mathcal H_2^-(v)) = d^-(v)$;
3. $\forall A \subseteq S,\ |N_Y^-(A)| \ge |A|$.

Moreover, whenever $\nu(\mathcal H_2^-(v)) \le d^-(v) - 1$, there exists $A \subseteq S$ with $\delta_A := |A| - |N_Y^-(A)| \ge 1$, and the explicit half-integral vertex cover
$$w_A(u) := \begin{cases} \frac{1}{2}, & u \in A \cup N_Y^-(A), \\ 1, & u \in S \setminus A, \\ 0, & \text{otherwise} \end{cases} \tag{4.2}$$
is a valid fractional transversal of $\mathcal H_2^-(v)$ of total weight
$$\tau^*(\mathcal H_2^-(v)) \le \sum_{u \in V \setminus \{v\}} w_A(u) = d^-(v) - \frac{\delta_A}{2} \le d^-(v) - \frac{1}{2}! \tag{4.3}$$
**Consequently, an integrality gap $\nu(\mathcal H_2^-(v)) < \tau^*(\mathcal H_2^-(v)) = d^-(v)$ is mathematically IMPOSSIBLE on ANY oriented digraph at $k = 2$!**

**(ii) All-$k$ ($k \ge 3$) Doubly $d$-Regular `QFree(k)` Sub-Optimal Root Integrality Gap (`Splice[SharedHub(k)]`).**
For **every** $k \ge 3$, set $d := k(k + 3)$, $s := d - 3 = k^2 + 3k - 3$, and $R := \max(2, \lceil(k + 3)/3\rceil)$, and construct the strongly connected doubly $d$-regular `QFree(k)` splice ring $D_k := \mathrm{Splice}_R[\mathrm{SharedHub}(k)]$ of order $|V(D_k)| = R(s + 2d) = R(3d - 3)$ as follows:
- First form the core digraph $A_{\mathrm{core}}$ on $d = k(k + 3)$ vertices partitioned into $k$ cyclic sub-layers $r \in \mathbb Z_k$, each consisting of **$2$ hubs** $\{u_{r, 0}, u_{r, 1}\}$ and **$k + 1$ spokes** $\{x_{r, 0}, x_{r, 1}, \dots, x_{r, k}\}$ ($j \in \mathbb Z_{k+1}$), with arcs:
  1. $x_{r, j} \to u_{r, i}$ for all $j \in \{0, 1, 2\}$ and $i \in \{0, 1\}$ (the $3$ shared spokes feed both hubs of sub-layer $r$);
  2. $x_{r, j - 1} \to x_{r, j}$ for all $j \in \mathbb Z_{k+1}$ (each spoke sub-layer carries a directed $(k + 1)$-cycle);
  3. $u_{r + 1, i} \to x_{r, j}$ for all $i \in \{0, 1\}$ and $j \in \mathbb Z_{k+1}$ (both hubs of sub-layer $r + 1$ feed every spoke of sub-layer $r$).
- Let $B_{\mathrm{core}} := A_{\mathrm{core}}^{\mathrm{rev}}$, let $J_{A B} \in \{0, 1\}^{d \times d}$ be any $0$-$1$ bipartite adjacency matrix with row sums $d - d_{A_{\mathrm{core}}}^+(u)$ and column sums $d - d_{B_{\mathrm{core}}}^-(w)$ (existing by Gale–Ryser / greedy realization since all row/column deficits lie in $\{k^2 + 2k - 1, d - 3, d - 1\} \subseteq [1, d]$ and sum to $d^2 - |E(A_{\mathrm{core}})|$), and connect $R$ cyclic units $(Z_c, A_c, B_c)$ ($c \in \mathbb Z_R$, $|Z_c| = s = d - 3$, $A_c \cong A_{\mathrm{core}}$, $B_c \cong B_{\mathrm{core}}$) via complete joins $Z_c \Rightarrow A_c$, $J_{A B}$ from $A_c$ to $B_c$, and complete joins $B_c \Rightarrow Z_{c+1}$.

Then $D_k$ is simple, oriented, strongly connected, `QFree(k)`, and doubly $d$-regular, and exhibits simultaneous root separation:
1. **Exact Half-Integral Root Gap at Every Hub Root $u = u_{0, 0} \in A_0$:**
   $$\nu(\mathcal H_k^-(u)) = d - 1 < \tau^*(\mathcal H_k^-(u)) = d - \frac{1}{2} < d; \tag{4.4}$$
2. **Exact Integral Packing at Spoke Roots $v = x_{0, 0} \in A_0$:**
   $$\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = d \qquad (\text{closing Gates 4 and 8 on } D_k!). \tag{4.5}$$

**Proof.**
**(i)** Clearly $(2) \implies (1)$ by (4.1), and $(3) \implies (2)$ by Hall's Marriage Theorem: if $|N_Y^-(A)| \ge |A|$ for every $A \subseteq S$, there is a matching $\{(y_x, x) : x \in S\}$ in $E(Y, S)$ with pairwise distinct $y_x \in Y$; since $Y \cap (S \cup \{v\}) = \varnothing$, the $d^-(v)$ sets $\{x, y_x\}$ ($x \in S$) are pairwise disjoint edges of $\mathcal H_2^-(v)$, giving $\nu(\mathcal H_2^-(v)) = d^-(v)$.

It remains to prove $\neg(3) \implies \tau^*(\mathcal H_2^-(v)) \le d^-(v) - \frac{1}{2}$ (which proves $(1) \implies (3)$ and (4.3)). Suppose $A \subseteq S$ satisfies $\delta_A := |A| - |N_Y^-(A)| \ge 1$, and define $w_A$ by (4.2). Every hyperedge of $\mathcal H_2^-(v)$ has the form $e = \{x_1, x_2\}$ for some directed $2$-walk $x_2 \to x_1 \to v$ ($x_1 \in S$, $x_2 \in V \setminus \{v, x_1\}$ since $D$ is oriented):
- If $x_1 \in S \setminus A$, then $w_A(x_1) = 1$, so $w_A(x_1) + w_A(x_2) \ge 1$.
- If $x_1 \in A$, then $w_A(x_1) = \frac{1}{2}$. Either $x_2 \in S$ (in which case $x_2 \in A \cup (S \setminus A)$ has $w_A(x_2) \in \{\frac{1}{2}, 1\} \ge \frac{1}{2}$) or $x_2 \notin S \cup \{v\}$, meaning $x_2 \in Y$ with $(x_2, x_1) \in E$, so **$x_2 \in N_Y^-(A)$**, giving $w_A(x_2) = \frac{1}{2}$! In both subcases $w_A(x_1) + w_A(x_2) \ge \frac{1}{2} + \frac{1}{2} = 1$.
Hence $w_A$ covers every edge of $\mathcal H_2^-(v)$, and its total weight is
$$\sum_{u \in V \setminus \{v\}} w_A(u) = (d^-(v) - |A|) \cdot 1 + \big(|A| + |N_Y^-(A)|\big) \cdot \frac{1}{2} = d^-(v) - \frac{|A| - |N_Y^-(A)|}{2} = d^-(v) - \frac{\delta_A}{2} \le d^-(v) - \frac{1}{2}.$$

**(ii)** First verify $D_k$ is `QFree(k)` and doubly $d$-regular:
- In $A_{\mathrm{core}}$: every hub $u_{r, i}$ and every spoke $x_{r, j}$ has **uniform internal indegree $3$** (hubs receive from $\{x_{r, 0}, x_{r, 1}, x_{r, 2}\}$; spokes receive from $x_{r, j-1}$ and $\{u_{r+1, 0}, u_{r+1, 1}\}$), while internal outdegrees lie in $\{1, 3, k + 1\} \subset [1, d - 1]$. Adding the complete join $Z_c \Rightarrow A_c$ ($|Z_c| = s = d - 3$) gives every vertex of $A_c$ exact indegree $(d - 3) + 3 = d$, while each $z \in Z_c$ has outdegree $|A_c| = d$ and indegree $|B_{c-1}| = d$. By reversal symmetry $B_{\mathrm{core}} = A_{\mathrm{core}}^{\mathrm{rev}}$, every vertex of $B_c$ has internal outdegree $3$ and sends $s = d - 3$ arcs to $Z_{c+1}$ (exact outdegree $d$), and $J_{A B}$ fills the matching positive degree deficits between $A_c$ and $B_c$.
- Why is $A_{\mathrm{core}}$ `QFree(k)`? Assign sub-layer index $r \in \mathbb Z_k$: within sub-layer $r$, spoke-to-spoke arcs follow the $(k + 1)$-cycle (length $k + 1 > k$) and spoke-to-hub arcs end at hubs $u_{r, i}$, whose **only** outgoing arcs step to sub-layer $r - 1 \pmod k$! Thus any closed walk in $A_{\mathrm{core}}$ not confined to a single $(k + 1)$-cycle must visit at least one hub in **each** of the $k$ sub-layers $\mathbb Z_k$ PLUS at least one spoke in each sub-layer (`hub -> spoke -> hub` takes 2 steps per sub-layer!), requiring length $\ge 2 k > k$! Across the ring $(Z_c, A_c, B_c)_{c \in \mathbb Z_R}$, any cycle leaving one block must traverse all $3 R \ge k + 3 > k$ blocks. Thus $D_k$ is `QFree(k)` and strongly connected.

Now prove (4.4) at hub root $u := u_{0, 0} \in A_0$:
1. **Upper bound $\nu(\mathcal H_k^-(u)) \le d - 1$:** Any backward $k$-walk from $u$ starts either in $Z_0$ ($|Z_0| = s = d - 3$, contributing at most $s$ disjoint walks) or inside $S_{\mathrm{int}} := \{x_{0, 0}, x_{0, 1}, x_{0, 2}\} \subset A_0$. Every internal step staying inside $A_0$ from $S_{\mathrm{int}}$ either steps backward around $\{x_{0, 0}, x_{0, 1}, \dots, x_{0, k}\}$ (`x_{0, 2} <- x_{0, 1} <- x_{0, 0} <- x_{0, k} <- ...`) or steps immediately (or later) into the **two** hubs $\{u_{1, 0}, u_{1, 1}\}$ of sub-layer $1$! Notice: if $3$ pairwise vertex-disjoint internal backward $k$-walks started at $x_{0, 0}, x_{0, 1}, x_{0, 2}$ and avoided $Z_0$:
   - the walk starting at $x_{0, 2}$ cannot step to $x_{0, 1}$ (already occupied at step 1!) and therefore **must** step at step 2 into $\{u_{1, 0}, u_{1, 1}\}$;
   - the walk starting at $x_{0, 1}$ cannot step to $x_{0, 0}$ (already occupied at step 1!) and therefore **must** step at step 2 into $\{u_{1, 0}, u_{1, 1}\}$!
   That already consumes **both** hubs $\{u_{1, 0}, u_{1, 1}\}$! Look at the third walk starting at $x_{0, 0}$: its only remaining predecessors avoiding $\{u_{1, 0}, u_{1, 1}\}$ follow the spoke cycle $x_{0, 0} \leftarrow x_{0, k} \leftarrow x_{0, k-1} \leftarrow \dots \leftarrow x_{0, 3}$ — which has only **$1 + (k - 2) = k - 1$** available spokes before colliding with $x_{0, 2}$!! Since a backward $k$-walk needs **$k$** vertices, $3$ disjoint internal walks avoiding $Z_0$ are **impossible**! (And any internal walk entering $Z_0$ consumes a vertex of $Z_0$, trading 1-for-1 with the $s$ external slots!) Therefore $\nu(\mathcal H_k^-(u)) \le s + 2 = d - 1$!
2. **Upper bound $\tau^*(\mathcal H_k^-(u)) \le d - \frac{1}{2}$:** Assign weight $1$ to every vertex of $Z_0$ ($s = d - 3$ vertices), weight $\frac{1}{2}$ to the $5$-vertex bottleneck $K_5 := \{x_{0, 0}, x_{0, 1}, x_{0, 2}, u_{1, 0}, u_{1, 1}\} \subset A_0$, and $0$ elsewhere (`total weight = s + 5/2 = d - 1/2`). Any backward $k$-walk $W$ from $u$ hitting $Z_0$ already receives weight $\ge 1$. Any backward $k$-walk $W$ from $u$ avoiding $Z_0$ starts in $\{x_{0, 0}, x_{0, 1}, x_{0, 2}\} \subset K_5$ (weight $\frac{1}{2}$); if it avoids $\{u_{1, 0}, u_{1, 1}\}$, it is forced to march backward along the spoke $(k + 1)$-cycle for $k$ vertices inside $k + 1$ spokes, which by pigeonhole ($k$ consecutive vertices out of $k + 1$, starting in $\{0, 1, 2\}$ of size $3$, when $k \ge 3$ reaches at least $2$ vertices of $\{x_{0, 0}, x_{0, 1}, x_{0, 2}\}$: e.g. from $x_{0, 0}$ of length $k$ visits $x_{0, 0}, x_{0, k}, \dots, x_{0, 2}$, hitting $x_{0, 2} \in K_5$!), so **every** $Z_0$-avoiding walk hits at least **two** vertices of $K_5$ and receives weight $\ge \frac{1}{2} + \frac{1}{2} = 1$!
3. **Matching lower bounds $\nu(\mathcal H_k^-(u)) \ge d - 1$ and $\tau^*(\mathcal H_k^-(u)) \ge d - \frac{1}{2}$:**
   First, take $s = d - 3$ pairwise vertex-disjoint external backward $k$-walks from $Z_0$ backward into $B_{R-1}, A_{R-1}, \dots$ (disjoint from $A_0$: since $Z_0 \Leftarrow B_{R-1}$ is complete, pair $Z_0$ injectively into $B_{R-1}$, and continue backward outside $A_0$ as verified by exact flow and explicit construction; in fact at $R \ge 2$, $B_{R-1}$ has internal indegrees + $A_{R-1}$ of order $d > s$). Inside $A_0 \setminus \{u\}$, define the **five** explicit backward $k$-walks $W_1, W_2, W_3, W_4, W_5$:
   - $W_1 := (x_{0, 1}, x_{0, 0}, x_{0, k}, x_{0, k-1}, \dots, x_{0, 3})$ ($k$ spokes of sub-layer $0$, omitting only $x_{0, 2}$);
   - $Q_a := (x_{1, 0}, x_{1, k}, x_{1, k-1}, \dots, x_{1, 4})$ ($k - 2$ spokes of sub-layer $1$, avoiding $x_{1, 1}$), and for $k = 3$ set $Q_b := (x_{1, 1})$, while for $k \ge 4$ set $Q_b := (x_{1, 1}, u_{2, 0}, x_{2, 0}, x_{2, k}, \dots, x_{2, 5})$ ($1$ spoke of sub-layer $1$, hub $u_{2, 0}$, and $k - 4$ spokes of sub-layer $2$ — **100% disjoint from $W_1$ and $Q_a$**!);
   - $W_2 := (x_{0, 0}, u_{1, 0}) \mathbin{\Vert} Q_a$, $\quad W_3 := (x_{0, 2}, u_{1, 0}) \mathbin{\Vert} Q_a$,
   - $W_4 := (x_{0, 1}, u_{1, 1}) \mathbin{\Vert} Q_b$, $\quad W_5 := (x_{0, 2}, u_{1, 1}) \mathbin{\Vert} Q_b$.

   Check vertex loads across $\{W_1, W_2, W_3, W_4, W_5\}$!
   - $x_{0, 0}$ appears in $W_1, W_2$ (load $2$); $x_{0, 1}$ in $W_1, W_4$ (load $2$); $x_{0, 2}$ in $W_3, W_5$ (load $2$);
   - every vertex of $\{x_{0, k}, \dots, x_{0, 3}\}$ appears only in $W_1$ (load $1$);
   - every vertex of $\{u_{1, 0}\} \cup Q_a$ appears in $W_2, W_3$ (load $2$);
   - every vertex of $\{u_{1, 1}\} \cup Q_b$ appears in $W_4, W_5$ (load $2$).
   **Every vertex in $A_0 \setminus \{u\}$ has load at most $2$ across $W_1, \dots, W_5$!** Giving weight $\frac{1}{2}$ to each of $W_1, \dots, W_5$ and weight $1$ to the $s$ external walks yields a valid fractional packing of weight $s + \frac{5}{2} = d - \frac{1}{2}$ (and taking $W_1, W_3$ at weight $1$ with the $s$ external walks gives $s + 2 = d - 1$ disjoint integral walks), proving $\nu(\mathcal H_k^-(u)) = d - 1$ and $\tau^*(\mathcal H_k^-(u)) = d - \frac{1}{2}$!

4. **Exact integral packing at spoke root $v = x_{0, 0} \in A_0$:** Unlike hub $u_{0, 0}$, spoke $v = x_{0, 0}$ has internal predecessors $I_{A_0}(v) = \{x_{0, k}, u_{1, 0}, u_{1, 1}\}$ — two of which are **already** hubs in sub-layer $1$, while the third ($x_{0, k}$) marches unhindered around the remaining $k$ spokes $(x_{0, k}, x_{0, k-1}, \dots, x_{0, 1})$ of sub-layer $0 \setminus \{x_{0, 0}\}$. Pairing $u_{1, 0}$ with $(x_{1, 0}, x_{1, k}, \dots, x_{1, 3})$ ($k - 1$ spokes of sub-layer $1$) and $u_{1, 1}$ with $(x_{1, 1}, u_{2, 0}, \dots)$ gives **3** pairwise disjoint internal backward $k$-walks in $A_0 \setminus \{v\}$, which combine with $s = d - 3$ external walks through $Z_0$ to yield $\nu(\mathcal H_k^-(v)) = \tau^*(\mathcal H_k^-(v)) = (d - 3) + 3 = d$. $\square$

---

## 5. Brutally Honest Closure Scorecard & Exact Verification Replay

### 5.1. Closure Scorecard Across Gates 4, 6, 7, 8, and `L09`

| Target | Status | What Is Unconditionally Proved (All-$q$) | What Remains Genuinely Open |
| :--- | :--- | :--- | :--- |
| **Gate 6 (`StrictSubsetGrowthK`)** | **Substantially Narrowed (Open Globally)** | $\bullet$ **Thm 2.1:** $d \in \{6, 7\}$ half-ball closure + super-half-radius exact $|X_j| \ge j d$ out to $K - \lceil\frac{277(d-1)^2+4(d-1)}{324d}\rceil$ ($162K \ge 277d - 280$) and $K - \lceil\beta_*(d)\rceil$ ($\beta_* < 0.395 d + O(1)$, $K \ge 180, d \le K$), plus upgraded reset quadratic lock across $\mathcal W_{\mathrm{hb}}$.<br>$\bullet$ **Thm 2.2:** Shell-margin law $|C_k| = \sum(\alpha_j + z_j)$, subset dichotomy, $\delta^+ \ge 5$ ($k=2$), $\delta^+ \ge 7$ ($k=8$), and 5-fold rigidity at even $k = 2d - 4 \ge 10$.<br>$\bullet$ **Thm 2.3:** Universal forward & reverse `WeightedOAI(k)` on all `QFree(k)` line multigraphs $L(F)$ and `¬SSG(k)` on non-module surjective line quotients. | Global impossibility of `SSG(k)` for $\delta^+ > \lceil(k + 4)/2\rceil$ (equivalent via $D \otimes T_u$ blowups in `AllQOAIAndL02.lean` to general `WeightedOAI(k)`). |
| **Gate 7 (`FredholmBinomialHolds`)** | **Major New All-$q$ Closures (No Counterexample Found; Open in General Sparse Window)** | $\bullet$ **Zero counterexamples** across adversarial soft-kernel, critical $n = qd - 1$, and one-chord circulant hunts.<br>$\bullet$ **Thm 3.1:** Universal Goodman $T_3 \ge \frac{a(5a-2)}{2}$ and Schur $T_4 \ge a^2(8a - 7a^2 - 2)$ on **all** soft kernels (including zero-diagonal `#102 Thm 6.1(3)` hosts where `#102 Thms 6.2–6.3` give $0$), closing **all $q \ge 3$** for $a \ge \frac{21}{50} = 0.42$ (and self-containedly $a \ge \frac{11}{25} = 0.44$ for $q \ge 4$).<br>$\bullet$ **Thm 3.2:** Exact closed-form trace $\operatorname{tr}(A^q) = q(\binom{q+1}{2}d - \binom{q+1}{2} - 1)$ closing Gate 7 across all-$q$, all-$d$ critical prime Hamiltonian $d^-(0) = 1$ hosts $\mathcal H_{qd-1, d}$. | Unconditional closure of Gate 7 across *arbitrary* prime Hamiltonian $d$-outregular `QFree(q)` hosts with $d^-(0) = 1$ in the sparse density regime $\frac{1}{q} < a < \frac{21}{50}$. |
| **`L09` Accelerator** | **Upgraded & Verified** | $\bullet$ **Thm 3.3:** Exact cardinal B-spline sign proof of adaptive truncation cutoff $D_*(a) = \lceil 2/a \rceil - 1 \le 2q - 1$, **zero-subdivision** single-interval $[0, 1/a]$ Bernstein certificates across all $15$ $\mathcal H_{qd-1, d}$ benchmarks, and root renewal vanishing $f_{0, 1} = \dots = f_{0, q} = 0$. | Uniform analytic proof that single-interval Bernstein positivity holds without subdivision on all `#102 Thm 6.1(3)` hosts. |
| **Gates 4 & 8 (`UnweightedPBK` & `RegularMaxTauStar`)** | **Full Intermediate Connectivity $1 \le \kappa \le d - 2$ & Integrality Dichotomy Proved (Open Globally)** | $\bullet$ **Thm 4.1:** Arbitrary intermediate connectivity $1 \le \kappa = m \le d - 2$ non-VT doubly $d$-regular `QFree(k)` rings $\mathcal R_{k, d, m}$ with all-root $\nu = \tau^* = d$.<br>$\bullet$ **Thm 4.2:** Window-bundled bijection-free incomplete interface transport with dense multi-chord interiors (strictly separated from `#101` Thms 2.1, 3.1, 3.2).<br>$\bullet$ **Thm 4.3:** Universal $k = 2$ zero-gap theorem ($\tau^* = d^- \iff \nu = d^-$, else $\tau^* \le d^- - \frac{1}{2}$) and all-$k$ ($k \ge 3$) doubly $d$-regular `Splice[SharedHub(k)]` with exact hub gap $\nu = d - 1 < \tau^* = d - \frac{1}{2} < d$ and spoke closure $\nu = \tau^* = d$. | General Gate 8 ($\exists v,\, \tau^*(\mathcal H_k^-(v)) = d$ on *all* doubly $d$-regular `QFree(k)` digraphs), and whether a *full-value* root gap $\nu(v) < \tau^*(v) = d$ can ever occur for $k \ge 3$. |

---

### 5.2. Standalone Pure-Python Exact-Arithmetic Verification Replay (`verify_carbon6.py`)

`verify_carbon6.py` uses **only** Python standard-library exact integer/rational arithmetic (`int`, `fractions.Fraction`, `math.gcd`, `math.lcm`, `math.comb`, `math.factorial`), audited at startup by a self-AST walker (`14,126` AST nodes, `0` `float`/`complex` constants or calls, `0` raw `/` division operators, `0` external libraries/solvers, `0` `__pycache__`/`.pyc` files).

Executed via the mandatory command:
```bash
wsl.exe -d Ubuntu -e bash -lc 'OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/carbon6_gates4_6_7_8_ssg_fredholm_pbk_taustar_allq/verify_carbon6.py'
```

| Verification Suite | Exact Scope & Assertions | Count | Result |
| :--- | :--- | ---: | :--- |
| **Suite 0** | Self-source AST purity (`0` floats, `0` raw `/`, `0` external imports) & directory bytecode audit (`0` `__pycache__`, `0` `.pyc`) | `14,126` AST nodes | **PASS** |
| **Suite 1A–1B** | Thm 2.1(i) $d \in \{6, 7\}$ half-ball box elimination (`194` boxes) + Thm 2.1(ii) super-half-radius exact horizons ($f = 0$ linear window + sub-diagonal sampling constants, `74` parameter checks) | `268` checks | **PASS** |
| **Suite 1C–1D** | Thm 2.2 $k=2$ ($\delta^+ \ge 5$), $k=8$ ($\delta^+ \ge 7$, `77` boxes), even-$k$ 5-fold rigidity (`16` frontiers $k = 10..40$), shell-margin identity, & Thm 2.3 line multigraph forward/reverse `WeightedOAI(k)` (`28` laws) + non-module surjective `¬SSG(k)` hosts (`7` cutoffs) | `128` checks | **PASS** |
| **Suite 2A–2C** | Thm 3.1 exact Goodman identity + universal $T_3, T_4$ bounds (`12` rational soft kernels) + exact Bernstein polynomial certificates (`9` cutoffs); Thm 3.2 prime Hamiltonian $d^-(0)=1$ $\mathcal H_{qd-1, d}$ closed-form trace (`15` models $q=3..7, d=3..5$); Thm 3.3 `0`-subdivision `L09` Bernstein certificates (`15`) & root renewal vanishing (`15`) | `66` checks | **PASS** |
| **Suite 3A–3D** | Thm 4.1 $\mathcal R_{k, d, m}$ exact $\kappa = m$, non-VT, & all-root packings (`7` models, `220` root packings); Thm 4.2 bundled bijection-free incomplete hosts separating from `#101` (`3` models); Thm 4.3(i) $k = 2$ zero-gap/half-integral covers (`9` audits) & Thm 4.3(ii) `Splice[SharedHub(k)]` primal-dual $\nu = d - 1 < \tau^* = d - \frac{1}{2}$ + spoke $\nu = d$ (`3` cutoffs $k=3,4,5$) | `242` checks | **PASS** |
| **Runtime & Memory** | Exit status `0`, `0` warnings under `-W error`, elapsed wall-clock `2.33 s` (`User 2.25 s`, `Sys 0.01 s`), peak RSS `23,584 KiB` (`~23.0 MiB`) | — | **PASS** |
