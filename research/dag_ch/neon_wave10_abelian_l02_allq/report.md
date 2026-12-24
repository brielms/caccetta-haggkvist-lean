# Wave 10 — Strike #4 (`DATG v10-MR`, Lead `L20`): Exact All-$q$ Disproof of the `0–1` Abelian Uniform-Minimizer Conjecture, Tight All-$q$ Abelian Cayley `L02(q)` Closure, & Universal Non-Cayley Auto-Reversal Closure

**Author:** Wave 10 — Strike #4 (`DATG v10-MR`, Lead `L20`)  
**Date:** 2026-12-24  
**Exact Verification Suite:** [`verify_abelian_l02.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave10_abelian_l02_allq/verify_abelian_l02.py) (`python -B -W error`, `EXIT=0`, `0` warnings, zero external I/O, exact `ℚ` / `Fraction` & exhaustive certificates)  
**Baseline:** [`neon_wave9_cayley_l02_entropy/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave9_cayley_l02_entropy/report.md) (`P28`), [`carbon_wave9_new_primitives/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_wave9_new_primitives/report.md) (§2.3 `v10-C1` & `D37`), [`Capstone.lean §5.13`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L29660-L30270) (`P26`).

---

## Executive Summary

Wave 10 Strike #4 delivers **five sharp, completely proved mathematical results** that overturn the Wave 9 Uniform-Minimizer hypothesis while **dramatically expanding** unconditional all-$q$ weighted `L02(q)` & `CH(q)` closure across **all tight `QFree(q)` Abelian Cayley digraphs**, **all shift-symmetric non-abelian Cayley digraphs**, and **arbitrary irregular, non-vertex-transitive, non-Cayley auto-reversal digraphs**:

| Result | Scope | Honest Tag | Core Mathematical Content |
|---|---|---|---|
| **Theorem 1 (Exact `ℚ` All-$q$ Cyclic `QFree(q)` Disproof of the `0–1` Oriented Abelian Uniform-Minimizer Conjecture $\bigstar$)** | **ALL $q \ge 3$**, cyclic & non-cyclic `QFree(q)` Abelian Cayley digraphs | **`[PROVED OBSTRUCTION — EXACT ℚ]`** | **Refutes Wave 9's `55.3M`-GPU-eval Crown-Jewel Conjecture** ($\max_x \bar{l}_x \bar{g}_x^{q-2}/\bar{d}_x^{q-1} \ge 1$) via our **Symmetric-Quotient + $\varepsilon$ Zero-Hole Perturbation Mechanism**. Smallest cyclic `QFree(3)` witness: **70-vertex $\mathbb{Z}_{70} \cong \mathbb{Z}_7 \times \mathbb{Z}_{10}$** (`|S|=9, |G|=51`, `max r_norm = 0.993400 < 1`); $\mathbb{Z}_{84}$ hits `0.9553`, $\mathbb{Z}_{112}$ hits `0.9113`, approaching `4/5 = 0.8000` ($\mathbb{Z}_{3500}$: `0.8065`). Non-cyclic $\mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_{41}$ (`328v`): `0.9752`. For **every $q \ge 3$**, cyclic `QFree(q)` $\mathbb{Z}_{7m}$ achieves $\max_x r_{\mathrm{norm}}^{(q)} \to \bigl(\frac{6q - 4}{7q - 4}\bigr)^{q - 2} < \bigl(\frac{6}{7}\bigr)^{q - 2} \to \mathbf{0}$ exponentially (`0.8783, 0.7615, 0.6650, 0.5824, 0.3464` at $q = 3,4,5,6,10$). Also refutes $x^* = \arg\max p$, $x^* = \arg\min d$, and $\nu_x \propto 1/d_x$ as universal `L02(q)` witnesses on $\mathbb{Z}_{70}$! |
| **Theorem 2 (All-$q$ Algebraic Immunity of Actual `L02(q)` to Symmetric Zero-Hole Perturbations)** | **ALL $q \ge 3$**, all finite abelian quotients $Q$ ($n \ge 3$) | **`[PROVED]`** | Explains **why** `UMC` collapses to $0$ while **actual `L02(q)`** ($\max_x l_x g_x^{q-2}/((q-2)^{q-2} d_x^{q-1}) \ge 1$) never breaks (`r_L02 = 5.63 >> 1` on $\mathbb{Z}_{70}$; `0` violations across `85,000+` joint high-density `QFree(3)` interval-lift searches & `220+` maximal `QFree(3)/QFree(4)` product groups). Proves in 5 elementary lines that any symmetric aperiodic/interval-lift `QFree(q)` quotient kernel $x_0$ vanishing on $\{u^*, -u^*\}$ ($u^* \ne -u^*$) obeys $\sum_{u \in Q} x_0(u) \le \frac{(n-2)^2}{q(n-2)-2} < \frac{n-1}{q}$ ($n \ge 5$; and $< \frac{n-1}{q}$ for $n = 3, 4$), forcing $\exists r \ne r^*: D_0(r) < \frac{1}{q} \implies r_{\mathrm{L02}}^{(q)}(r) > 1$. |
| **Theorem 3 (Complete Structural Classification & Unconditional Weighted `L02(q)` Closure of ALL Tight `QFree(q)` Abelian Cayley Digraphs $\bigstar$)** | **ALL $q \ge 3$**, ALL finite abelian $H$, ALL tight `QFree(q)` $S$ (`|H| = q|S| + 1`, sym OR asym!) | **`[PROVED — LEAN-READY]`** | Closes the **entire critical boundary** $|G_{\mathrm{set}}| = (q-2)|S|$ ($r_{\mathrm{unif}}^{(q)} = 1$)! Combines our **6-line Elementary Hamidoune Subgroup-Atom Lexicographic Reduction** (for $\kappa(S) < |S|$: proves $M \ni 0$ is a subgroup with $c_u > \frac{q-1}{q}|M| > \frac{1}{2}|M|$, forcing $S_1$ `QFree(q)` by pigeonhole and exact blowup $S = (S_1 + M) \cup S_0$) with **Kemperman's Structure Theorem** (unique expression $0 = 0 + 0$ kills Type IV; $\mathrm{Stab}(2T) = \{0\}$ kills Type III $\implies$ AP!). Thus **every tight `QFree(q)` Abelian Cayley digraph is an iterated lexicographic blowup of cyclic intervals $C_{q r + 1}^{1..r}$**, closing weighted `L02(q)` unconditionally via `P28` + `Thm B2(1)`. Exhaustively verified **`394 / 394`** across `34` abelian groups ($q = 3,4,5,6$, $n \le 26$): `250` APs + `144` non-shift-sym lex blowups + **`0` exceptions**. |
| **Theorem 4 (Universal All-$q$ Auto-Reversal Digraph Integral Gap-Packing & Weighted `L02(q)` Closure — Beyond Abelian Cayley! $\bigstar$)** | **ALL $q \ge 3$**, **ANY** finite `QFree(q)` digraph (non-abelian Cayley, **non-Cayley**, **non-vertex-transitive**, **strictly irregular**!) with $\sigma \in \mathrm{Aut}(D)$ obeying $x \to u \iff u \to \sigma(x)$ | **`[PROVED — LEAN-READY]`** | Lifts Wave 9 `P28` **completely out of abelian groups** in 10 elementary lines with **zero group theory**! Proves every vertex $v$ with $O(v) \ne \emptyset$ admits $q - 2$ vertices whose out-neighborhoods $O(z_k)$ are **pairwise disjoint subsets of $G(v)$**, closing weighted `L02(q)`, weighted `CH(q)`, and all iterated lex blowups via `P26` + Markov stationarity $\nu^T P_M = \nu^T$. Immediately subsumes: **(4A) ALL non-abelian shift-symmetric `QFree(q)` Cayley digraphs** ($S = S^{-1} t \implies t S = S t$ automatically, even for non-central $t \notin Z(G)$ and trivial-center $S_4, D_{14}, \mathbb{Z}_5 \rtimes \mathbb{Z}_4$: verified `392 / 392`, incl. `98` with non-commuting $S$ & non-central $t$!); **(4B) Irregular, multi-orbit, non-Cayley digraphs** with unequal vertex degrees and asymmetric cross-orbit blocks (`6 / 6` certified across $q = 3, 4, 5, 6$). |
| **Theorem 5 (Unconditional All-$q$ Weighted `CH(q)` + Lex-Blowup Closure & Exact Normal-Matrix Moment Wall)** | All `QFree(q)` Abelian Cayley / vertex-transitive digraphs; general normal matrices | **`[PROVED + EXACT ℚ OBSTRUCTION]`** | **(a)** 6-line closure of **weighted `CH(q)` + all iterated lexicographic blowups** for **all** `QFree(q)` Abelian Cayley (via Kneser `1 + q|S| ≤ |H|`) and all vertex-transitive `QFree(q)` digraphs (via Hamidoune). **(b)** Exact `ℚ` 4-point certificate showing $(1, 1, 0) \in \operatorname{conv}\{(a, b, a^2 - b^2) : b \frac{1 - \theta(a+b)}{1 - 2\theta} < a^2\}$ at $\theta = 1/4, q = 3$ (`max ratio = 0.9705 < 1`), proving that **normality alone** ($\mathbb{E}[a] = \mathbb{E}[b] = 1, \mathbb{E}[a^2] = \mathbb{E}[b^2]$) + rank-1 gap coupling cannot prove `L02(3)`. **(c)** Pinpoints the **sole remaining open sub-problem** for Abelian Cayley `L02(q)`: **non-tight, non-shift-symmetric, lex-prime** `QFree(q)` sets (e.g. $C_{11}^{1,2,4}, C_{15}^{1,2,4,8}, C_{19}^{3,4,5,6,18}$). |

---

## 1. Theorem 1 — Exact `ℚ` All-$q$ Cyclic `QFree(q)` Disproof of the `0–1` Oriented Abelian Uniform-Minimizer Conjecture `[PROVED OBSTRUCTION]`

Wave 9 Neon #4 conjectured (after `55.3M` Colab T4 GPU steps with `0` violations) that on every `0–1` oriented Abelian Cayley digraph $\mathrm{Cay}(H, S)$ with $G_{\mathrm{set}} \ne \emptyset$, the normalized `L02(q)` ratio $r_{\mathrm{norm}}^{(q)}(x; p) := \frac{\bar{l}_x(p)\, \bar{g}_x(p)^{q-2}}{\bar{d}_x(p)^{q-1}}$ satisfies $\max_{x \in H} r_{\mathrm{norm}}^{(q)}(x; p) \ge 1$ for all $p \in \Delta(H)^\circ$ and all $q \ge 3$ (which, combined with Kneser's $|G_{\mathrm{set}}| \ge (q - 2)|S|$, would have closed weighted `L02(q)` across all `QFree(q)` Abelian Cayley digraphs).

**This conjecture is FALSE for every $q \ge 3$ — even when restricted to cyclic `QFree(q)` Abelian Cayley digraphs!**

### 1.1 The Symmetric-Quotient + $\varepsilon$ Zero-Hole Perturbation Mechanism
Work on a quotient $Q = H / M$ ($|Q| = k, |M| = m$) with coset-constant distribution $p(r, y) = P(r) > 0$. Setting $x_u := |S \cap (u + M)| / m$ and $y_u := |G_{\mathrm{set}} \cap (u + M)| / m \to 1 - x_u - x_{-u}$, the normalized gap average obeys the exact identity
$$\bar{G}(r) \;=\; \frac{1 \;-\; \theta\, \bar{D}(r) \;-\; \theta\, \bar{L}(r)}{1 - 2\theta} \qquad\left(\theta := \frac{1}{k}\sum_{u \in Q} x_u \in (0, \tfrac{1}{2})\right). \tag{1.1}$$
Suppose a **symmetric** kernel $x_0(-u) = x_0(u)$ ($0 \le x_0(u) \le \frac{1}{2}$) admits a boundary distribution $P_0 \in \Delta(Q)$ and a **zero-hole** $r^* \in Q$ such that:
1. $D_0(r^*) = L_0(r^*) = 0$ (i.e., $P_0$ vanishes on $r^* + \operatorname{supp}(x_0)$);
2. For every $r \in Q \setminus \{r^*\}$, $\bar{D}_0(r) > 1$ (strictly above the uniform average!). Because $x_0$ is symmetric, $\bar{L}_0(r) = \bar{D}_0(r) > 1 > \bar{G}_0(r)$, so **every $r \ne r^*$ immediately obeys $r_{\mathrm{norm}}^{(q)}(r) = \bigl(\bar{G}_0(r) / \bar{D}_0(r)\bigr)^{q - 2} < 1$** for all $q \ge 3$;
3. There exists an asymmetric step $u^* \in Q$ with $P_0(r^* + u^*) > 0$ and $P_0(r^* - u^*) = 0$.

Adding a tiny asymmetric fiber step $c \ll a$ at $u^*$ resolves the $0/0$ indeterminacy at $r^*$ cleanly: as $\varepsilon := \min_{r} P(r) \to 0^+$, $D(r^*) \to c\, P_0(r^* + u^*) > 0$ while $L(r^*) = O(\varepsilon) \to 0$, driving $r_{\mathrm{norm}}^{(q)}(r^*) = O(\varepsilon) \to 0$ while barely perturbing $r_{\mathrm{norm}}^{(q)}(r) < 1$ on $Q \setminus \{r^*\}$!

### 1.2 Theorem 1.1 (Explicit All-$q$ Cyclic `QFree(q)` Disproof Family on $\mathbb{Z}_{7m}$) `[PROVED — EXACT ℚ]`
*For every integer $q \ge 3$ and every integer $m \ge 1$ with $\gcd(m, 7) = 1$, set $H := \mathbb{Z}_7 \times \mathbb{Z}_m \cong \mathbb{Z}_{7m}$, $a := \lfloor (m - 1)/q \rfloor \ge 1$, and*
$$S_{q, m} \;:=\; \bigl(\{1\} \times \{1, \dots, a\}\bigr) \;\cup\; \bigl(\{6\} \times \{1, \dots, a\}\bigr) \;\cup\; \bigl\{(2, 1)\bigr\} \;\subseteq\; \mathbb{Z}_7 \times \mathbb{Z}_m.$$
1. **(`QFree(q)` in 1 line):** Every $(r, y) \in S_{q, m}$ satisfies $y \in \{1, \dots, a\}$. Hence for every $1 \le k \le q$, every $k$-sum in $k S_{q, m}$ has second coordinate in $\{k, \dots, k a\} \subseteq \{1, \dots, q a\} \subseteq \{1, \dots, m - 1\}$, so $(0, 0) \notin k S_{q, m}$.
2. **(Exponential Decay to $0$ as $q \to \infty$):** Taking coset-constant strictly positive weights $P_{\delta, \varepsilon} = \bigl(\frac{1-\delta}{3},\; \varepsilon,\; \delta,\; \frac{1-\delta}{3},\; \frac{1-\delta}{3},\; \varepsilon,\; \varepsilon\bigr)$ on $\mathbb{Z}_7$:
   - At $r = 0$: $\lim_{\varepsilon \to 0^+} D(0) = \delta > 0$ while $L(0) = (2a + 1)\varepsilon \to 0$, so $\lim_{\varepsilon \to 0^+} r_{\mathrm{norm}}^{(q)}(0) = 0$.
   - At every $r \in \{1, 2, 3, 4, 5, 6\}$: $D_0(r) = P_{r+1} + P_{r-1} \ge \frac{1 - \delta}{3}$ while $\operatorname{mean}(D_0) = \frac{2}{7}$, so $\bar{D}_0(r) \ge \frac{7}{6}(1 - \delta)$. Since $\theta = \frac{2a+1}{7m} \to \frac{2}{7q}$ and $c/a = 1/a \to 0$,
     $$\boxed{\;\lim_{\delta \to 0^+} \lim_{m \to \infty} \lim_{\varepsilon \to 0^+} \max_{x \in \mathbb{Z}_{7m}} r_{\mathrm{norm}}^{(q)}(x) \;=\; \left(\frac{6}{7}\cdot \frac{1 - \frac{2}{3q}}{1 - \frac{4}{7q}}\right)^{q - 2} \;=\; \left(\frac{6q - 4}{7q - 4}\right)^{q - 2} \;<\; \left(\frac{6}{7}\right)^{q - 2} \;\xrightarrow{\;q \to \infty\;}\; 0.\;}$$
   - *(Sharper $q = 3$ density):* Since the only $3$-sum in $\{1, 2, 6\} \subset \mathbb{Z}_7$ hitting $0 \pmod 7$ is $6 + 6 + 2 \equiv 0$, $S$ is already `QFree(3)` whenever $2a + 1 < m$ ($\theta \to 1/7$), dropping the $q = 3$ limit to $\frac{6}{7}\cdot\frac{1 - 1/3}{1 - 2/7} = \mathbf{\frac{4}{5} = 0.8000}$. $\square$

### 1.3 Certified Exact `ℚ` Witnesses ([`verify_abelian_l02.py §1`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave10_abelian_l02_allq/verify_abelian_l02.py#L72-L194))

| Witness Group & `QFree(q)` Step Set | $q$ | $|S|$ | $|G_{\mathrm{set}}|$ | Exact `ℚ` $\max_x r_{\mathrm{norm}}^{(q)}(x)$ | Asymptotic Limit | Actual $\max_x r_{\mathrm{L02}}^{(q)}(x)$ |
|---|---|---|---|---|---|---|
| **Cyclic $\mathbb{Z}_{70} \cong \mathbb{Z}_7 \times \mathbb{Z}_{10}$** ($a=4, c=1$, $S = \{1,13,22,34,41,43,51,62,64\}$) | $3$ | $9$ | $51$ | **`0.99340007 < 1`** | — | `5.6293 >> 1` |
| **Cyclic $\mathbb{Z}_{84} \cong \mathbb{Z}_7 \times \mathbb{Z}_{12}$** ($a=5, c=1$) | $3$ | $11$ | $61$ | **`0.95532940 < 1`** | — | `5.2977 >> 1` |
| **Cyclic $\mathbb{Z}_{112} \cong \mathbb{Z}_7 \times \mathbb{Z}_{16}$** ($a=7, c=1$) | $3$ | $15$ | $81$ | **`0.91130283 < 1`** | — | `4.9210 >> 1` |
| **Non-cyclic $\mathbb{Z}_2 \times \mathbb{Z}_4 \times \mathbb{Z}_{41}$** (`328v`, $a=b=18, c=19, d=2$) | $3$ | $57$ | $213$ | **`0.97517303 < 1`** | `0.9560` | `3.6441 >> 1` |
| **Cyclic $\mathbb{Z}_{3500} \cong \mathbb{Z}_7 \times \mathbb{Z}_{500}$** ($a=249, c=1$) | $3$ | $499$ | $2501$ | **`0.806516 < 1`** | **`4/5 = 0.800000`** | `4.0423 >> 1` |
| **Cyclic $\mathbb{Z}_{644} \cong \mathbb{Z}_7 \times \mathbb{Z}_{92}$** ($a=30, c=1$) | $3$ | $61$ | $521$ | **`0.878304 < 1`** | `14/17 = 0.823529` | `7.5015 >> 1` |
| **Cyclic $\mathbb{Z}_{847} \cong \mathbb{Z}_7 \times \mathbb{Z}_{121}$** ($a=30, c=1$) | $4$ | $61$ | $724$ | **`0.761512 < 1`** | `25/36 = 0.694444` | `26.818 >> 1` |
| **Cyclic $\mathbb{Z}_{1057} \cong \mathbb{Z}_7 \times \mathbb{Z}_{151}$** ($a=30, c=1$) | $5$ | $61$ | $934$ | **`0.664973 < 1`** | `(26/31)^3 = 0.589977` | `88.408 >> 1` |
| **Cyclic $\mathbb{Z}_{1267} \cong \mathbb{Z}_7 \times \mathbb{Z}_{181}$** ($a=30, c=1$) | $6$ | $61$ | $1144$ | **`0.582392 < 1`** | `(16/19)^4 = 0.502881` | `281.42 >> 1` |
| **Cyclic $\mathbb{Z}_{2114} \cong \mathbb{Z}_7 \times \mathbb{Z}_{302}$** ($a=30, c=1$) | $10$ | $61$ | $1991$ | **`0.346432 < 1`** | `(28/33)^8 = 0.268629` | `26597 >> 1` |

### 1.4 Three Immediate Proof-Tactic Refutations on $\mathbb{Z}_{70}$
1. **Why `55.3M` GPU evals missed it:** The zero-hole mechanism requires a quotient of order $\ge 7$ (on $\mathbb{Z}_3..\mathbb{Z}_6$, the linear lower bounds for $D_0(r) > \bar{D}_0$ exhaust probability mass $\ge 1$) **and** a two-scale coset multiplicity ratio $a \gg c$ (smallest cyclic `QFree(3)` threshold is $a = 4, c = 1, m = 10 \implies n = 70$).
2. **Wave 9's `QFree`-blind proof strategy is permanently closed:** No inequality ignoring `QFree(q)` beyond $|G_{\mathrm{set}}| \ge (q - 2)|S|$ can prove Abelian Cayley `L02(q)`.
3. **Simultaneous disproof of $x^* = \arg\max p$, $x^* = \arg\min d$, and $\nu_x \propto 1/d_x$ (`verify_abelian_l02.py §1a`):** On $\mathbb{Z}_{70}$, every vertex $v \equiv 0 \pmod 7$ attains **both** $\max p$ and $\min d$, yet satisfies $r_{\mathrm{L02}}^{(3)}(v) \approx 0.1387 < 1$ (and $\to 0$ as $\varepsilon \to 0^+$), driving $\sum_{v \in \mathbb{Z}_{70}} \frac{1}{d_v} \log r_{\mathrm{L02}}^{(3)}(v) < 0$!

---

## 2. Theorem 2 — Why Actual `L02(q)` Survives: All-$q$ Algebraic Immunity to Symmetric Zero-Hole Perturbations `[PROVED]`

In stark contrast to `UMC`, **actual `L02(q)`** ($\max_x l_x g_x^{q-2} / ((q-2)^{q-2} d_x^{q-1}) \ge 1$) showed **`0` violations** across all witnesses above (`r_L02 ≥ 3.64`), `220+` maximal `QFree(3)/QFree(4)` product groups (`min r_L02 = 1.000006`), and `85,000+` valid high-density joint `(QFree(3) interval-lift, P)` evaluations (`min r_L02 = 1.0034`). The exact mathematical obstruction protecting actual `L02(q)` is completely elementary:

In the symmetric limit $L_0(r) = D_0(r)$ and $G_0(r) = 1 - 2 D_0(r)$, the actual `L02(q)` ratio at any $r \ne r^*$ is
$$r_{\mathrm{L02}}^{(q)}(r) \;=\; \left(\frac{1 - 2 D_0(r)}{(q - 2)\, D_0(r)}\right)^{q - 2} \;<\; 1 \quad\Longleftrightarrow\quad D_0(r) \;>\; \frac{1}{q}.$$
For *every* $r \in Q \setminus \{r^*\}$ to beat $1/q$ while $D_0(r^*) = 0$, we must have $\sum_{u \in Q} x_0(u) = \sum_{r \ne r^*} D_0(r) > \frac{|Q| - 1}{q}$ — while the asymmetric perturbation $\varepsilon \delta_{u^*}$ ($P_0(r^* + u^*) > 0$, $P_0(r^* - u^*) = 0$) forces $u^* \ne -u^*$ and $x_0(u^*) = x_0(-u^*) = 0$!

### Theorem 2.1 (All-$q$ Symmetric Zero-Hole Density Ceiling) `[PROVED]`
*Let $q \ge 3$, let $Q$ be any finite abelian group of order $n \ge 3$, let $u^* \in Q$ satisfy $u^* \ne -u^*$, and let $x_0 : Q \to \mathbb{R}_{\ge 0}$ be any symmetric aperiodic/interval-lift `QFree(q)` quotient kernel ($x_0(-u) = x_0(u)$, $x_0(u^*) = x_0(-u^*) = 0$, and $\sum_{i=1}^k x_0(a_i) \le 1$ whenever $1 \le k \le q$, $\sum_{i=1}^k a_i = 0$, and all $a_i \in \operatorname{supp}(x_0)$). Then:*
$$\boxed{\;\sum_{u \in Q} x_0(u) \;<\; \frac{n - 1}{q},\;}$$
*and consequently, for every $P_0 \in \Delta(Q)$ with $D_0(r^*) = 0$, there exists $r \ne r^*$ with $D_0(r) < \frac{1}{q}$ and $r_{\mathrm{L02}}^{(q)}(r) > 1$.*

#### Proof (5 Elementary Lines)
1. **Even $q = 2m \ge 4$:** For every $a \in \operatorname{supp}(x_0)$, also $-a \in \operatorname{supp}(x_0)$ by symmetry, and $m \cdot a + m \cdot (-a) = 0$ is a $q$-sum in $\operatorname{supp}(x_0)$, forcing $q\, x_0(a) \le 1 \implies x_0(a) \le 1/q$. Since $x_0$ vanishes on the two distinct elements $u^*, -u^*$, $\sum_{u \in Q} x_0(u) \le \frac{n - 2}{q} < \frac{n - 1}{q}$.
2. **Odd $q = 2m + 1 \ge 3$:** Since $q - 1 = 2m \ge 2$ is even, the same $(q - 1)$-sum bound gives $x_0(a) \le \frac{1}{q - 1}$ for all $a \in Q$.
   - *Case $n = 3$ ($Q = \mathbb{Z}_3$):* $Q \setminus \{u^*, -u^*\} = \{0\}$, and $q \cdot 0 = 0 \implies x_0(0) \le \frac{1}{q} < \frac{2}{q}$.
   - *Case $n = 4$ ($Q \cong \mathbb{Z}_4$, since $u^* \ne -u^*$):* $Q \setminus \{u^*, -u^*\} = \{0, 2\}$, so $x_0(0) \le \frac{1}{q}$ and $x_0(2) \le \frac{1}{q - 1}$ give $x_0(0) + x_0(2) \le \frac{1}{q} + \frac{1}{q - 1} < \frac{3}{q}$ (as $q > 2 \iff \frac{1}{q-1} < \frac{2}{q}$).
   - *Case $n \ge 5$:* Set $R := Q \setminus \{u^*, -u^*\}$ ($|R| = n - 2 \ge 3$). For **every** $(a_1, \dots, a_{q - 1}) \in R^{q - 1}$ with $a_q := -(a_1 + \dots + a_{q - 1})$, we have $\sum_{i=1}^q x_0(a_i) \le 1$: if all $a_i \in \operatorname{supp}(x_0)$ this is the `QFree(q)` $q$-sum bound, while if some $a_i \notin \operatorname{supp}(x_0)$ then at most $q - 1$ terms are nonzero and each is $\le \frac{1}{q - 1}$. Summing over $R^{q - 1}$: each $r \in R$ appears $(n - 2)^{q - 2}$ times in each of the first $q - 1$ slots, and at least $(n - 2)^{q - 2} - 2(n - 2)^{q - 3} = (n - 4)(n - 2)^{q - 3}$ times as $a_q$ (for each $(a_1, \dots, a_{q-3}) \in R^{q-3}$, at most $2$ choices of $a_{q-2} \in R$ force $a_{q-1} = -r - \sum_{i=1}^{q-2} a_i \in \{u^*, -u^*\}$). Hence:
     $$\bigl(q(n - 2) - 2\bigr)(n - 2)^{q - 3} \sum_{r \in R} x_0(r) \;\le\; (n - 2)^{q - 1}$$
     $$\Longrightarrow\quad \sum_{u \in Q} x_0(u) \;\le\; \frac{(n - 2)^2}{q(n - 2) - 2} \;=\; \frac{n - 1}{q} \;-\; \frac{(q - 2)(n - 2) - 2}{q\bigl(q(n - 2) - 2\bigr)} \;<\; \frac{n - 1}{q} \qquad (\forall\, q \ge 3,\ n \ge 5). \quad\square$$

Verified in exact `ℚ` for all $q \in [3, 20], n \in [5, 80]$ and against exact HiGHS LPs on `14` finite abelian groups in [`verify_abelian_l02.py §2`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave10_abelian_l02_allq/verify_abelian_l02.py#L201-L240).

---

## 3. Theorem 3 — Complete Classification & Unconditional Weighted `L02(q)` Closure of ALL Tight `QFree(q)` Abelian Cayley Digraphs `[PROVED — LEAN-READY]`

Every `QFree(q)` Abelian Cayley digraph satisfies $|H| \ge q|S| + 1$ ($|G_{\mathrm{set}}| \ge (q - 2)|S|$, i.e., $r_{\mathrm{unif}}^{(q)} \ge 1$). We now **completely classify and close weighted `L02(q)` on the entire tight extremal boundary** $|H| = q|S| + 1$ — covering both shift-symmetric AND asymmetric tight sets!

### Theorem 3.1 (All-$q$ Tight Abelian Cayley Rigidity & Unconditional Weighted `L02(q)` Closure) `[PROVED]`
*Let $q \ge 3$, let $H$ be any finite abelian group, and let $S \subseteq H \setminus \{0\}$ be a nonempty **tight `QFree(q)`** generating set ($|H| = q|S| + 1 \iff |G_{\mathrm{set}}| = (q - 2)|S|$). Then:*
1. *$\mathrm{Cay}(H, S)$ is an **iterated lexicographic blowup of cyclic interval circulants $C_{q r + 1}^{1..r}$** (in particular, if $\mathrm{Cay}(H, S)$ is lexicographically prime, $H$ is cyclic and $S = \{d, 2d, \dots, s d\}$ is shift-symmetric).*
2. *Consequently, **weighted `L02(q)` and weighted `CH(q)` hold unconditionally** on every tight `QFree(q)` Abelian Cayley digraph and all its iterated lexicographic blowups for all $q \ge 3$.*

#### Proof (Strong Induction on $|H|$)
Set $T := \{0\} \cup S$ ($|T| = |S| + 1 \ge 2$) and $U := (q - 1) T$. By Kneser's theorem (`Wave 9 Thm 2.1`), $|U| \ge (q - 1)|S| + |\mathrm{Stab}(U)|$ and $U \cap (-S) = \emptyset$, so $q|S| + 1 = |H| \ge |U| + |S| \ge q|S| + |\mathrm{Stab}(U)|$. This forces $\mathrm{Stab}(U) = \{0\}$ and $|U| = (q - 1)|S| + 1$. Writing $U = 2T + (q - 3)T$, Kneser with $\mathrm{Stab}(U) = \{0\}$ yields $\mathrm{Stab}(2T) = \{0\}$ and $|2T| = 2|S| + 1 = 2|T| - 1$. Moreover, $0 = 0 + 0$ is a **unique expression element** in $T + T$ (since $0 \notin S \cup 2S$).

Define the vertex-isoperimetric connectivity $\kappa(S) := \min\{|(X + T) \setminus X| : \emptyset \ne X \subset H,\ |X + T| \le |H| - 1\} \le |S|$.

- **Case 1 ($\kappa(S) < |S|$ — 6-Line Elementary Hamidoune Subgroup-Atom Lexicographic Reduction, zero Kemperman needed!):**
  1. For any $X \subset H$ with $|X + T| < |H|$, $Y := H \setminus (X + T)$ obeys $|Y| \ge 1$, $(Y - T) \cap X = \emptyset$, and $|(Y - T) \setminus Y| \le |(X + T) \setminus X|$, giving $\kappa(-S) = \kappa(S) =: \kappa$. Swapping $S \leftrightarrow -S$ if needed (which preserves tightness, `QFree(q)`, and lexicographic blowups), choose a minimum-cardinality atom $A \ni 0$ ($|\partial^+(A)| = \kappa$, $|A + T| < |H|$) satisfying $|A| \le |H \setminus (A + T)|$, i.e., $2|A| + \kappa \le |H|$.
  2. *Claim: $M := A$ is a nontrivial proper subgroup of $H$.* Suppose $g \in H$ satisfies $A \cap (g + A) \ne \emptyset$ and $g + A \ne A$. Then $C := A \cap (g + A)$ has $1 \le |C| < |A|$ and $|C + T| \le |A + T| < |H|$, so $|C + T| \ge |C| + \kappa \ge 1 + \kappa$. Thus
     $$|(A \cup (g + A)) + T| \;\le\; 2(|A| + \kappa) - |C + T| \;\le\; 2|A| + \kappa - 1 \;\le\; |H| - 1.$$
     Submodularity $|\partial^+(A \cup (g + A))| + |\partial^+(C)| \le 2\kappa$ then forces $|\partial^+(C)| = \kappa$ with $1 \le |C| < |A|$, contradicting minimality of $|A|$. Hence every $a \in A$ obeys $a + A = A$, so $M := A$ is a subgroup with $1 < |M| < |H|$ (as $|\partial^+(\{0\})| = |S| > \kappa$).
  3. Set $S_0 := S \cap M$, $S_1 := \{u \in (H/M) \setminus \{0\} : S \cap (u + M) \ne \emptyset\}$ ($r := |S_1| \ge 1$), and $c_u := |S \cap (u + M)|$. Since $|\partial^+(M)| = r |M| = \kappa < |S| = |S_0| + \sum_{u \in S_1} c_u$ and $S_0 \subset M$ is `QFree(q)` ($|M| \ge q|S_0| + 1$ by Kneser):
     $$\sum_{u \in S_1} (|M| - c_u) \;<\; |S_0| \;\le\; \frac{|M| - 1}{q} \;<\; \frac{|M|}{q}.$$
  4. Therefore every $u \in S_1$ has $c_u > \frac{q - 1}{q}|M| \ge \frac{2}{3}|M| > \frac{1}{2}|M|$. For **any** $u_1, \dots, u_k \in S_1$ ($2 \le k \le q$) with $u_1 + \dots + u_k = 0$ in $H/M$, pigeonhole ($c_{u_1} + c_{u_2} > |M|$) forces $(S \cap (u_1 + M)) + (S \cap (u_2 + M)) = (u_1 + u_2) + M$, whence $0 \in k S$, contradicting `QFree(q)`. Hence $S_1$ is `QFree(q)` in $H/M$, so $|H/M| \ge q r + 1$.
  5. Chaining Kneser's bounds gives equality everywhere:
     $$q|S| + 1 \;=\; |H| \;=\; |H/M|\cdot |M| \;\ge\; (q r + 1)|M| \;\ge\; q r |M| + (q|S_0| + 1) \;=\; q(r|M| + |S_0|) + 1 \;\ge\; q|S| + 1.$$
     Thus $c_u = |M|$ for all $u \in S_1$ (exact lexicographic blowup $S = (S_1 + M) \cup S_0$), with both $S_0 \subset M$ and $S_1 \subset H/M$ strictly smaller tight `QFree(q)` sets!

- **Case 2 ($\kappa(S) = |S|$ — Kemperman's Structure Theorem):**
  Apply Kemperman's Structure Theorem (1960, Theorem 5.1; Grynkiewicz 2013, *Structural Additive Theory*, Theorem 9.1) to the aperiodic critical pair $(T, T)$ ($|T + T| = 2|T| - 1$, $\mathrm{Stab}(T + T) = \{0\}$, $|T| \ge 2$, unique expression $0 = 0 + 0$):
  - *Quasi-periodic reduction* ($T = (S_1 + M) \cup T_0$ for nontrivial proper $M < H$): since $M \not\subseteq T$ (`QFree(2)` forbids $M \setminus \{0\} \subseteq S$), we must have $0 \in T_0 \subseteq M$, giving $S = (S_1 + M) \cup S_0$ with $|M| = q|S_0| + 1 \implies S_0 \ne \emptyset \implies |\partial^+(M)| = |S| - |S_0| < |S|$, reducing to Case 1.
  - *Elementary Type I* ($|T| = 1$): impossible since $|S| \ge 1$.
  - *Elementary Type III* ($T + T$ periodic with nontrivial stabilizer $K$): impossible since $\mathrm{Stab}(T + T) = \{0\}$.
  - *Elementary Type IV* (every element of $T + T$ has $\ge 2$ representations): impossible since $0 = 0 + 0$ is a unique expression element!
  - *Elementary Type II*: $T$ is an arithmetic progression of common difference $d \in H \setminus \{0\}$. Since $0 \in T$ and $S \cap (-S) = \emptyset$, $0$ must be an endpoint of $T$, so $S = \{d, 2d, \dots, s d\}$ (up to $d \mapsto -d$). Moreover, $|\langle S \rangle| \ge q|S| + 1 = |H| \implies H = \langle d \rangle$ is cyclic and $\mathrm{Cay}(H, S) \cong C_{q s + 1}^{1..s}$.

Part (2) follows by induction on $|H|$ via `P28` (`Wave 9 Thm 1.2`) and `Thm B2(1)` (iterated lexicographic substitution closure of `L02(q)`). $\square$

**Exhaustive Census (`verify_abelian_l02.py §3`):** Across all `34` finite abelian groups (cyclic & non-cyclic, $q \in \{3, 4, 5, 6\}$, $n \le 26$), **`394 / 394`** tight `QFree(q)` sets are classified with **`0` exceptions**: `250` cyclic APs + `144` non-shift-symmetric sets, **every single one** decomposed by our constructive Hamidoune subgroup-atom check!

---

## 4. Theorem 4 — Extending Beyond Abelian Cayley: Universal All-$q$ Auto-Reversal Digraph Closure `[PROVED — LEAN-READY]`

Stripping Wave 9's shift-symmetric shell-translate proof (`P28`) down to its pure graph-theoretic core removes **abelianness, group structure, vertex-transitivity, AND regularity** in one stroke!

### Definition (Auto-Reversal Digraph)
A finite oriented digraph $D = (V, A)$ is **auto-reversing** if it admits a graph automorphism $\sigma \in \mathrm{Aut}(D)$ satisfying
$$\boxed{\;\forall\, x, u \in V:\qquad x \to u \;\Longleftrightarrow\; u \to \sigma(x)\;}$$
(equivalently, $P_\sigma A = A P_\sigma$ and $P_{\sigma^{-1}} A = A^T$, i.e., $O(\sigma^{-1}(x)) = I(x)$ for all $x \in V$).

### Lemma 4.1 (Universal Auto-Reversal Shell-Translate Lemma) `[PROVED — LEAN-READY]`
*Let $k \ge 2$ and let $D = (V, A)$ be any finite `QFree(2k - 2)` auto-reversing digraph with automorphism $\sigma \in \mathrm{Aut}(D)$ ($x \to u \iff u \to \sigma(x)$). For every vertex $v_0 \in V$ with $O(v_0) \ne \emptyset$, writing $U_m^+(v_0)$ for vertices reachable from $v_0$ by a directed walk of length $1 \le j \le m$, there exists $a_k \in V$ such that*
$$\boxed{\;O(a_k) \;\subseteq\; U_k^+(v_0) \setminus U_{k - 1}^+(v_0).\;}$$

#### Proof (10 Lines, Zero Group Theory, Directly Formalizable in Lean 4)
Set $A_k := \{a \in V : O(a) \subseteq U_k^+(v_0)\}$ and suppose for contradiction that $\forall a \in A_k,\ O(a) \cap U_{k - 1}^+(v_0) \ne \emptyset$.
1. **($\sigma(A_k) \subseteq U_k^+(v_0)$):** For any $a \in A_k$, pick $u \in O(a) \cap U_{k - 1}^+(v_0)$. By auto-reversal, $a \to u \implies u \to \sigma(a)$, so $\sigma(a) \in U_k^+(v_0)$.
2. **(Backward induction $\sigma^{r + 1}(U_{k - 1 - r}^+(v_0)) \subseteq U_k^+(v_0)$ for $r = 0, \dots, k - 2$):**
   - *Base ($r = 0$):* $U_{k - 1}^+(v_0) \subseteq A_k \implies \sigma(U_{k - 1}^+(v_0)) \subseteq U_k^+(v_0)$.
   - *Step ($r \to r + 1$, $0 \le r \le k - 3$):* For $b \in U_{k - 2 - r}^+(v_0)$, $O(b) \subseteq U_{k - 1 - r}^+(v_0)$. Since $\sigma \in \mathrm{Aut}(D)$, $O(\sigma^{r + 1}(b)) = \sigma^{r + 1}(O(b)) \subseteq \sigma^{r + 1}(U_{k - 1 - r}^+(v_0)) \subseteq U_k^+(v_0)$, so $\sigma^{r + 1}(b) \in A_k \implies \sigma^{r + 2}(b) \in U_k^+(v_0)$.
   - At $r = k - 2$: $O(\sigma^{k - 1}(v_0)) = \sigma^{k - 1}(O(v_0)) \subseteq U_k^+(v_0)$, so $\sigma^{k - 1}(v_0) \in A_k$.
3. **(Disjointness $O(\sigma^{k - 1}(v_0)) \cap U_{k - 1}^+(v_0) = \emptyset$):** Suppose $w \in O(\sigma^{k - 1}(v_0)) \cap U_{k - 1}^+(v_0)$, with a directed walk $v_0 = y_0 \to y_1 \to \dots \to y_j = w$ ($1 \le j \le k - 1$). For each $i = 1, \dots, j$, applying $\sigma^{i - 1} \in \mathrm{Aut}(D)$ to $y_{j - i} \to y_{j - i + 1}$ and then auto-reversal yields $\sigma^{i - 1}(y_{j - i + 1}) \to \sigma^i(y_{j - i})$; concatenating gives a $j$-walk $w \to^j \sigma^j(v_0)$. Picking any $u \in O(v_0)$, auto-reversal gives the $2$-walk $v_0 \to u \to \sigma(v_0)$, and applying $\sigma^j, \dots, \sigma^{k - 2}$ yields a $2(k - 1 - j)$-walk $\sigma^j(v_0) \to^{2(k - 1 - j)} \sigma^{k - 1}(v_0)$. Concatenating $\sigma^{k - 1}(v_0) \to w \to^j \sigma^j(v_0) \to^{2(k - 1 - j)} \sigma^{k - 1}(v_0)$ forms a closed directed walk of length $2k - 1 - j \in [k, 2k - 2]$, contradicting `QFree(2k - 2)`. $\square$

### Theorem 4.2 (Universal All-$q$ Auto-Reversal Integral Gap-Packing & Weighted `L02(q)` Closure) `[PROVED — LEAN-READY]`
*For every $q \ge 3$ and every finite `QFree(q)` auto-reversing digraph $D = (V, A)$ with $\sigma \in \mathrm{Aut}(D)$:*
1. *If some $v_0 \in V$ has $O(v_0) = \emptyset$, weighted `L02(q)` holds trivially at $v_0$.*
2. *Otherwise ($O(v) \ne \emptyset\ \forall v \in V$), for every $v \in V$ there exist $q - 2$ vertices $\mathcal{A}(v) = \{z_1, \dots, z_{q - 2}\} \subseteq V$ whose out-neighborhoods $O(z_1), \dots, O(z_{q - 2})$ are **pairwise disjoint subsets of $G(v)$**! Setting $T^{(0)} := P_{\sigma^{-1}}$ ($T^{(0)} A = A^T$) and $W_{v, z} := \mathbf{1}_{z \in \mathcal{A}(v)}$ ($W A \le G$, $W \mathbf{1} = (q - 2)\mathbf{1}$) with any stationary distribution $\nu \in \Delta(V)$ of the row-stochastic matrix $\frac{1}{q - 1}(T^{(0)} + W)$ in [`P26`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L30069-L30085) (`l02_allQ_matrix_packing_closure`) closes **weighted `L02(q)`, weighted `CH(q)`, and all iterated lexicographic blowups unconditionally**.*

#### Proof
Set $m := \lfloor q/2 \rfloor$, $k_{\max} := \lfloor (q + 1)/2 \rfloor$. For each $v \in V$:
- For $2 \le k \le k_{\max}$, Lemma 4.1 gives $a_k(v)$ with $O(a_k(v)) \subseteq U_k^+(v) \setminus U_{k - 1}^+(v)$.
- In the reversed digraph $D^{\mathrm{rev}}$, $\sigma^{-1} \in \mathrm{Aut}(D^{\mathrm{rev}})$ obeys auto-reversal ($x \to_{\mathrm{rev}} y \iff y \to x \iff \sigma^{-1}(x) \to y \iff y \to_{\mathrm{rev}} \sigma^{-1}(x)$). Applying Lemma 4.1 to $(D^{\mathrm{rev}}, \sigma^{-1})$ for $2 \le k \le m$ yields $b_k(v)$ with $I(b_k(v)) \subseteq U_k^-(v) \setminus U_{k - 1}^-(v)$. Setting $c_k(v) := \sigma^{-1}(b_k(v))$ gives $O(c_k(v)) = I(b_k(v)) \subseteq U_k^-(v) \setminus U_{k - 1}^-(v)$.
- Containment in $G(v)$ and pairwise disjointness of $\{O(a_k(v))\}_{k=2}^{k_{\max}} \cup \{O(c_k(v))\}_{k=2}^m$ follow immediately from `QFree(q)` ($k + \ell \le q$). Existence of a stationary distribution $\nu \in \Delta(V)$ for the row-stochastic matrix $\frac{1}{q - 1}(T^{(0)} + W)$ closes `L02(q)` via `P26`. $\square$

### Corollary 4.3 (Two Major New Closed Families Beyond Abelian Cayley, Verified in [`verify_abelian_l02.py §4`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave10_abelian_l02_allq/verify_abelian_l02.py#L465-L586))
- **Corollary 4A (All-$q$ Non-Abelian Shift-Symmetric Cayley Digraphs):** For **any** finite group $G$ (abelian or **non-abelian**) and any nonempty `QFree(q)` $S \subseteq G \setminus \{1\}$ satisfying $S = S^{-1} t$ for some $t \in G$ (even **non-central** $t \notin Z(G)$!): taking inverses gives $S^{-1} = t^{-1} S \implies t S^{-1} = S \implies S t = t S^{-1} t = t S$ **automatically**! Hence $\sigma(x) := x t$ is an auto-reversing automorphism of $\mathrm{Cay}(G, S)$ ($x \to y \iff x^{-1} y \in S \iff y^{-1} x t \in S^{-1} t = S \iff y \to x t$). Certified on **`392 / 392`** non-abelian `QFree(q)` instances across $\mathbb{Z}_5 \rtimes \mathbb{Z}_4$, $Q_8 \times \mathbb{Z}_3$, $S_4$ (trivial center!), $\mathbb{Z}_7 \rtimes \mathbb{Z}_3$, and $D_{14}$ ($q = 3, 4, 5$), including **`98` instances with non-commuting $S$ and non-central $t$** (`0` misses).
- **Corollary 4B (Irregular, Non-Vertex-Transitive, Non-Cayley Auto-Reversal Digraphs):** Multi-orbit $\mathbb{Z}_m$-digraphs with shift $\sigma(x, c) = (x + t, c)$, shift-symmetric diagonal blocks $S_{cc} = t - S_{cc}$ of **unequal sizes** (yielding strictly irregular out-degrees!), **arbitrary asymmetric** cross-orbit blocks $S_{c_1 c_2}$ paired with $S_{c_2 c_1} := t - S_{c_1 c_2}$, and even **unequal $\sigma$-orbit lengths** (e.g. orbits of lengths $14$ and $7$ on $21$ vertices, out-degrees $[3, 4]$). Certified `6 / 6` across $q = 3, 4, 5, 6$ (`0` misses).

---

## 5. Theorem 5 — Weighted `CH(q)` Closure, Normal-Matrix Moment Wall, & Exact Open Frontier

### 5.1 Theorem 5.1 (6-Line All-$q$ Weighted `CH(q)` + Lex-Blowup Closure) `[PROVED — LEAN-READY]`
*For every $q \ge 3$, every `QFree(q)` Abelian Cayley digraph $\mathrm{Cay}(H, S)$ (symmetric or asymmetric, tight or non-tight!) — and more generally every vertex-transitive `QFree(q)` digraph via Hamidoune (1981) — satisfies **weighted `CH(q)`** ($\forall p \in \Delta(V),\ \exists v: p_v + q d_v(p) \le 1$) and **all iterated lexicographic blowups**.*

**Proof.** By Kneser (`Wave 9 Thm 2.1`), $1 + q|S| \le |H|$, so $\frac{1}{|H|}\sum_{x \in H}(p_x + q d_x(p)) = \frac{1 + q|S|}{|H|} \le 1$, giving $\exists x \in H: p_x + q d_x(p) \le 1$. Weighted `CH(q)` is closed under lexicographic substitution $D[B_1, \dots, B_n]$: set $w_i := \sum_{u \in B_i} p_u$, choose $i$ with $w_i + q \sum_{j \in O_D(i)} w_j \le 1$, and inside $B_i$ (if $w_i > 0$) choose $u \in B_i$ with $p_u + q \sum_{v \in O_{B_i}(u)} p_v \le w_i$; adding gives $p_u + q d_u(p) \le 1$. $\square$

### 5.2 Proposition 5.2 (Exact `ℚ` Obstruction to Pure Normal-Matrix Second-Moment Proofs) `[PROVED OBSTRUCTION]`
On any normal $s$-regular matrix ($A A^T = A^T A$, including all Abelian Cayley graphs), $a = \bar{D}$ and $b = \bar{L}$ satisfy $\mathbb{E}[a] = \mathbb{E}[b] = 1$, $\mathbb{E}[a^2] = \mathbb{E}[b^2]$, and $\bar{G} = \frac{1 - \theta(a + b)}{1 - 2\theta}$ (in the quotient limit). Could normality alone separate the BAD region $B_{\theta, q} = \{b \bar{g}^{q-2} < a^{q-1}\}$ from $(1, 1, 0)$ in $\mathbb{R}^3$ via a separating plane $c_1(a-1) + c_2(b-1) + c_3(a^2 - b^2) > 0$?

**No!** Certified in exact `Fraction` arithmetic ([`verify_abelian_l02.py §5a`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_wave10_abelian_l02_allq/verify_abelian_l02.py#L593-L639)): at $\theta = \frac{1}{4}, q = 3$, the four strictly BAD points $(\frac{1}{50}, \frac{1}{10000}), (\frac{299}{100}, \frac{99}{100}), (\frac{101}{100}, 2), (\frac{199}{100}, \frac{199}{100})$ carry strictly positive rational weights $w \approx (0.49016, 0.01503, 0.04022, 0.45458)$ summing to $1$ with exact $\mathbb{E}[a] = \mathbb{E}[b] = 1$, exact $\mathbb{E}[a^2] = \mathbb{E}[b^2]$, and $\max_i (b_i g_i / a_i^2) \approx 0.970493 < 1$. Thus **normality + rank-1 gap coupling alone cannot prove `L02(q)`** — genuine `QFree(q)` multi-step / sumset structure is required!

### 5.3 Exact Status Map & Remaining Open Frontier for Lead `L20` (`[CONJECTURE]`)

| Subclass of Finite Digraphs | Weighted `CH(q)` + Lex Blowups | Weighted `L02(q)` + Lex Blowups |
|---|---|---|
| All **Auto-Reversing** `QFree(q)` digraphs (incl. **ALL shift-symmetric Abelian & Non-Abelian Cayley**, plus irregular multi-orbit non-Cayley!) | **`[PROVED — ALL q]`** (Thm 4.2) | **`[PROVED — ALL q]`** (Thm 4.2) |
| All **Tight `QFree(q)` Abelian Cayley** (`|H| = q|S| + 1`, sym OR asym!) | **`[PROVED — ALL q]`** (Thm 3.1) | **`[PROVED — ALL q]`** (Thm 3.1) |
| **Non-tight, Non-shift-symmetric, Lex-Prime `QFree(q)` Abelian Cayley** (e.g. $C_{11}^{1,2,4}, C_{15}^{1,2,4,8}, C_{19}^{3,4,5,6,18}, \mathbb{Z}_{70}$) | **`[PROVED — ALL q]`** (Thm 5.1) | **`[OPEN CONJECTURE — 0 VIOLATIONS]`** (`max r_L02 ≥ 1`, while `UMC` is **`[DISPROVED]`**!) |

### Lean 4 Formalization Priority (Zero Edits Made to `LeanCH/DATG/` in This Strike)
1. **Immediate High-Leverage Drop-In (`~60` lines on top of `Capstone.lean §5.13 P26`):** Formalize **Theorem 4 (Universal All-$q$ Auto-Reversal Digraph Closure)** directly on `OrientedDigraph n` — this single 10-line walk-reversal proof subsumes **all** of Wave 9's `P28` (shift-symmetric Abelian Cayley), **all** non-abelian shift-symmetric Cayley digraphs, and **all** irregular non-Cayley auto-reversal digraphs simultaneously, using zero group theory!
2. **Immediate 10-line Companion:** Formalize **Theorem 5.1** (weighted `CH(q)` + lexicographic blowup closure from `1 + q * r ≤ n`) and **Theorem 3.1 Case 1** (6-line Hamidoune subgroup-atom lexicographic reduction for tight `QFree(q)` Abelian Cayley digraphs).
