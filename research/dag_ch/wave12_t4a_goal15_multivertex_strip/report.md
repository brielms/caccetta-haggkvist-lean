# Wave 12 Slot 4A — Target 4 (`Goal 15` Weighted-Eulerian & Regular `CH(4)`): Multi-Vertex $Y_v^-$ Strip Coupling, Exact $E_1 E_2$ Forbidden-Strip World Record, Pairwise-3-Cycle $G_T$ Matching, & Sharp $\gamma_4$ Beyond $\frac{1}{3}$

> **Date:** 2026-12-25 | **Slot:** Wave 12 Slot 4A (XHigh Neon — Angle A; zero overlap with Slot 4B's multiscale cochain duals)  
> **Verification Script:** [`verify_t4a_multivertex_strip_gamma4.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t4a_goal15_multivertex_strip/verify_t4a_multivertex_strip_gamma4.py) (`python -u -B -W error`, `EXIT=0`, `0` warnings, `7.27s`, single-threaded)  
> **Grounding References:** [`wave11_slot5_complement_hodge_goal15/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot5_complement_hodge_goal15/report.md) (`V54`, `P64`, `W49`), [`astra_c5_eulerian_qfree4_closure/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_c5_eulerian_qfree4_closure/report.md) (`V40`, `W44`), [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`P52`, `P53`, `P61`, `P64`, `D01`–`D57`, `W01`–`W51`)

---

## Executive Summary & Headline Results

This investigation closes Stage 1's kill-tests on both the $4 \times 4$ block strip plateau (`z ∈ [0.256, 0.267]`) and $\gamma_4 < \frac{1}{3}$, and proves two flagship unconditional theorems advancing `Goal 15`:

| # | Result / Target | Status | Quantitative Headline |
|---|---|---|---|
| **1** | **Unconditional Doubly $d$-Regular `CH(4)` World Record (`Thm 2.1`)** via Exact $E_1 E_2$ Forbidden-Strip & 3-Quadratic Completed-Square Certificate (at already-proved $\gamma_4 = \frac{1}{3}$) | **`[PROVED]`** (100% exact `ℚ`, all finite $n \ge 2$) | **$d < \frac{1641 + \sqrt{424328}}{8442}(n - 1) \approx 0.27154758\,(n - 1)$** (`4d < 1.086190(n-1)`) via $(\alpha,\tau_2) = (\frac{17}{15},\frac{11}{60})$; sharpest exact `ℚ` cert $(\frac{113}{100},\frac{93}{500})$ gives **$d < 0.27153534\,(n - 1)$** (`4d < 1.086141(n-1)`). Smashes `P64`/`V54` (`0.275181n`) by **`0.00365n`**—even beating what $\gamma_4 = \frac{1}{5}$ alone gives in Slot 5 Thm 4.1 (`0.271767n`)! |
| **2** | **Kneser–Hall Exact 2-Factor Bijection Theorem on ALL Finite Abelian Cayley Tournaments (`Thm 3.1`)** | **`[PROVED]`** (12-line elementary proof!) | For every odd finite Abelian group $G$ and every tournament connection set $S \subset G$, $\|(S + I) \cap (-S)\| \ge \|I\|$ for *every* $I \subseteq S$ (even without $I + I \subseteq S$). Hall's theorem gives an explicit bijection $\pi : S \xrightarrow{\sim} S$ with $s + \pi(s) \in -S$, proving $\sum_{e \in E(T)} A_e \le \frac{n(n-1)}{4}$ (`0.250000` / `1.000000`) for **every** (not necessarily Eulerian, not necessarily Cayley, fractional) $A \in [0, 1]^{E(T)}$ with $A_e + A_f \le 1$ on $C_3(T)$! |
| **3** | **Multi-Vertex Pairwise-3-Cycle Pigeonhole LP Ceiling & Bipartisan $G_T$ Fractional Perfect Matching (`§3.2–3.4`)** | **`[PROVED]`** (single arcs & complete bipartite; $c_3^w - t_2^w = \frac{w_x+w_y}{2}$) / **`[OPEN — 0 VIOLATIONS]`** (general $T, w$) | **Answers Stage 1 Q1 decisively:** Single-vertex 4-block matrix strip models (even with BOTH dual strips $T_1, T_2$) stall at **`z ≈ 0.270`** (`[OBSTRUCTED]`). Coupling the $E_1 E_2$ pigeonhole constraint globally across vertices yields the Pairwise-3-Cycle LP ($A_e + A_f \le 1$ on $C_3(T)$, strictly weaker than $A_e + A_f + A_g \le 1$), which drops the ceiling cleanly from `0.267` **all the way to `0.250000` (`1.000000`)** with **`0` violations** across exhaustive $K=4, 5$ (`1,088` tournaments), `15,000+` SA irregular weighted tournaments (even dropping $A \ge 0$ completely!), `161+` regular tournaments ($K \le 19$, even dropping Eulerian $B_1 A = 0$!), `358+71` non-regular bipartisan tournaments (weight ratios up to `483:1`, `no_Eul = 0`), and `15/15` non-Abelian Cayley tournaments on $F_{21} = \mathbb{Z}_7 \rtimes \mathbb{Z}_3$! |
| **4** | **Exact Weighted-Regular Identity & $D_T$ vs $G_T$ Sharp Separation (`Prop 3.2`, `§3.3`)** | **`[PROVED]`** / **`[DISPROVED]`** (directed $D_T$ on non-reg bipartisan) | In every weighted-regular tournament $(T, w)$, $c_3^w(x\to y) - t_2^w(x\to y) = \frac{w_x + w_y}{2}$, giving $w(N_{G_T}(\{e\})) \ge 2w(e)$ and $\|N_{G_T}(Y \to Z)\| \ge 2\|Y \to Z\|$. Directed $D_T$ fractional cycle covers hold `120/120` on regular $T$ & `15/15` on $F_{21}$, but **fail** `97/131` (and `40/71`) on non-regular bipartisan $(T, w)$ while undirected $G_T$ weighted fractional perfect matchings pass `100%` (`0` fails)! |
| **5** | **Irregular Weighted-Eulerian `CH(4)` Signed $E_1 E_2$ Strip Lift (`Prop 2.3`)** | **`[PROVED]`** (exact signed identity) / **`[OBSTRUCTED]`** (large-$V_A$ $O(\sqrt{V_A})$ wall) | Exact signed identity $\sum_{W_v(w)} (\cdots) \le B_v + \sum_{W_v(w)}(d_v - d_x)$ holds pointwise on all irregular Eulerian DTMs. Beats `P64` (`0.279723` / `1.118891 < 28/25`) whenever $V_A / n^3$ is small (approaching `0.27155` as $V_A / n^3 \to 0$), but non-monotonicity of $\bar{\beta}_{vx}$ introduces an $O(\sqrt{V_A})$ error blocking a macroscopic drop across unrestricted $V_A > 0$ (`New Wall W52`). |
| **6** | **Front 1 ($\gamma_4$ Beyond Single-Cut $\frac{1}{3}$): Induced-Nbhd Floor, Exact Kills, SCC $\frac{2}{7}$, & Unbroken Survivors (`§4`)** | **`[PROVED]`** ($\gamma_4^{\mathrm{nbhd}} \ge \frac{1}{5}$; $C_5[I_w]$ `2_min <= 1/4` & `arith_inv >= 4`) / **`[DISPROVED]`** (6 candidate rules) / **`[OPEN]`** (global $\gamma_4 < \frac{1}{3}$) | Induced neighborhood $A[X_v^+]$ on $C_5[C_5]$ is $\{u\} \Rightarrow C_5$, so $\gamma_4^{\mathrm{nbhd}} \ge \frac{1}{5}$ (no neighborhood bonus). **Exact kills (`[DISPROVED]`):** `2_deg` ($\to \frac{1}{2\sqrt{3}} \approx 0.2887 > \frac{1}{4}$), `2_d1` ($\to \frac{1}{2\sqrt{2}} \approx 0.3536 > \frac{1}{3}$), full BFS layering (`0.300` on $C_5[C_5]$), `geom_inv >= 4` (`2.000` on $C_6[I_w]$), worst-tie `argmin_back` (`1/3` on $n=9$), and weighted Slot-5 4-set subset `s5_4sets_inv` (`3.86 < 4`). **Survivors (`0` violations):** `2_min <= 1/4`, `arith_inv >= 4`, `beta=0.5 full_ratio >= 4`, best-tie `argmin_back <= 1/4`, and `SCC_unif` (breaks Slot 5's $\frac{1}{3}$ killer $C_5[TT]$ down to exact limit **$\frac{2}{7} \approx 0.28571$**). |

> **Important Erratum on Wave 11 Slot 5 (`V54`) Summary Table:** Slot 5's summary claimed $\gamma_4 = \frac{1}{5}$ yields $(15 + \sqrt{15})/69 \approx 0.27352n$ and $\gamma_4 = 0$ leaves `0.26795n` on doubly $d$-regular digraphs. In fact, Slot 5's own Theorem 4.1 quadratic $z^2 + \frac{1}{\gamma}(2z - \frac{1}{2})^2 < \frac{1}{12}$ gives $z < \frac{10 + \sqrt{2}}{42} \approx 0.271767n$ at $\gamma = \frac{1}{5}$ and $z \to \frac{1}{4}$ as $\gamma \to 0$ (only the irregular Theorem 4.2 retains a $> \frac{1}{4}$ floor at $\gamma = 0$, due to $(1 + \gamma)M$ in $S + G$). Remarkably, our Theorem 2.1 at **already-proved $\gamma_4 = \frac{1}{3}$** (`0.271535(n-1)`) strictly beats even Slot 5 Theorem 4.1 at $\gamma_4 = \frac{1}{5}$ (`0.271767n`)!

---

## 1. Exact $4 \times 4$ Block Strip Geometry, $Q$ Double-Counting, & Single-Vertex Obstruction Wall

### 1.1 `[PROVED]` Exact Row/Column Sum, 13-Cell, & $Q$ Double-Counting Identities

Let $(T, A)$ be an Eulerian directed-triangle-marking (DTM) on $n$ vertices ($A \subseteq T$, $A^2 \le T$, $B := T - A$, $d_v := |O_A(v)| = |I_A(v)|$, $t_v := |O_T(v)|$). Around every vertex $v \in V$, partition $V \setminus \{v\} = X_v^+ \sqcup Y_v^+ \sqcup Y_v^- \sqcup X_v^-$ where $X_v^+ = O_A(v)$, $Y_v^+ = O_B(v)$, $Y_v^- = I_B(v)$, $X_v^- = I_A(v)$, with $y_v^+ := |Y_v^+| = t_v - d_v$ and $y_v^- := |Y_v^-| = n - 1 - t_v - d_v$. Write:
$$E_1(v) := A[X_v^+, Y_v^+], \quad E_2(v) := A[Y_v^+, Y_v^-], \quad E_3(v) := A[Y_v^-, X_v^-], \quad E_4(v) := A[X_v^-, X_v^+],$$
with row/column sums $\xi_{vx} := |O_A(x) \cap Y_v^+| = d_x - s_{vx}$ ($x \in X_v^+$), $\tilde{\xi}_{vx} := |I_A(x) \cap X_v^-|$, $\eta_{vw} := |I_A(w) \cap Y_v^+|$ ($w \in Y_v^-$), and $\tilde{\eta}_{vw} := |O_A(w) \cap X_v^-|$.

**Proposition 1.1 (Exact Row/Column Strip Sums, Dual Strips, & $Q$ Double-Counting).** *For every Eulerian DTM $(T, A)$:*
1. **Exact Strip Row & Column Sums:** For every $x \in X_v^+$ and $w \in Y_v^-$, putting $c_v(x) := |B[x, Y_v^-]|$ and $r_v(w) := |B[X_v^+, w]|$:
   $$c_v(x) = (t_x - t_v) + (d_v - d_x) + \xi_{vx} - \deg_{B[X_v^+]}^+(x) + |T[Y_v^+, x]| - |B[x, X_v^-]|,$$
   $$r_v(w) = 1 + d_v - t_w + |T[w, Y_v^+]| + |T[w, Y_v^-]| + |T[w, X_v^-]|.$$
2. **Dual Zero-Slack Strip Inclusions:** Writing $S_{12} := \operatorname{supp}(E_1 E_2)$, $S_{34} := \operatorname{supp}(E_3 E_4)$, $S_{23} := \operatorname{supp}(E_2 E_3)$, $S_{41} := \operatorname{supp}(E_4 E_1)$:
   $$S_{12} \le B[X_v^+, Y_v^-], \quad S_{34} \le T[Y_v^-, X_v^+], \quad S_{23} \le B[Y_v^+, X_v^-], \quad S_{41} \le T[X_v^-, Y_v^+],$$
   and hence $S_{12} \cap S_{34}^\top = \varnothing$ inside $X_v^+ \times Y_v^-$ and $S_{23} \cap S_{41}^\top = \varnothing$ inside $Y_v^+ \times X_v^-$. Both inclusions $S_{12} \le B[X_v^+, Y_v^-]$ and $S_{34} \le T[Y_v^-, X_v^+]$ are **100% saturated (`1.000`)** on **both** tight extremizer families $T_{4d+1}^{\mathrm{rot}}$ ($d = 1..5$) and $T_5[T_5]$.
3. **Exact $Q$ Double-Counting Identity:** Letting $S_1(v, x) := O_A(x) \cap Y_v^+$,
   $$Q := \sum_{v \in V}\sum_{x \in X_v^+} \mathrm{gaps}\bigl(A[S_1(v, x)]\bigr) \;=\; \sum_{x \in V} \sum_{\{y_1, y_2\} \in \mathrm{gaps}(A[X_x^+])} \bigl|X_x^- \setminus (I_A(y_1) \cup I_A(y_2))\bigr| \;\le\; \sum_{x \in V} \sum_{\{y_1, y_2\} \in \mathrm{gaps}(A[X_x^+])} \bigl(d_x - \max(\tilde{\xi}_{x, y_1}, \tilde{\xi}_{x, y_2})\bigr).$$
   Equality holds with **zero slack (`1.000`)** on $T_5[T_5]$ (`625/625`), $T_{4d+1}^{\mathrm{rot}}$ (`0/0`), and all tested irregular Eulerian DTMs (`Irreg_C5+C6_10v`, `Irreg_C9+C5_13v`, `Irreg_C13+C5_17v`, `Irreg_C5I3-C5_15v` = `100/100`).

*Proof.* (1) Partition $O_T(x)$ across $\{v\} \sqcup X_v^+ \sqcup Y_v^+ \sqcup Y_v^- \sqcup X_v^-$ using $A[X_v^+, Y_v^- \cup X_v^-] = 0$, $s_{vx} + \xi_{vx} = d_x$, and $|B[x, Y_v^+]| = t_v - d_v - \xi_{vx} - |T[Y_v^+, x]|$ to get $c_v(x)$. Partition $O_T(w)$ across $\{v\} \sqcup X_v^+ \sqcup Y_v^+ \sqcup Y_v^- \sqcup X_v^-$ using $w \to v \in B$ and $|T[w, X_v^+]| = d_v - r_v(w)$ to get $r_v(w)$. (2) Immediate from $A^2 \le T$ and $A[X_v^+, Y_v^-] = A[Y_v^+, X_v^-] = 0$. (3) A triple $(v, x, \{y_1, y_2\})$ contributes to $Q$ iff $v \to x \in A$, $x \to y_1, y_2 \in A$, $\{y_1, y_2\}$ nonadjacent in $A$, and $y_1, y_2 \in Y_v^+$ (i.e. $v \to y_1, y_2 \in B$, which given $v \to x \to y_i$ is equivalent to $v \notin I_A(y_1) \cup I_A(y_2)$ since $A^2 \le T$ already forces $v \to y_i \in T$!). Summing over $v \in X_x^-$ yields the exact RHS, and $|X_x^- \setminus (I_A(y_1) \cup I_A(y_2))| \le d_x - \max(|X_x^- \cap I_A(y_1)|, |X_x^- \cap I_A(y_2)|)$. $\square$

### 1.2 `[OBSTRUCTED]` Exact Ablation & Ceiling of Single-Vertex $4 \times 4$ Strip Models

Before lifting to multi-vertex coupling, we ran a systematic MILP ablation across single-vertex $4 \times 4$ strip relaxations (with continuous $t_{\mathrm{frac}} \in [0, 1]^{K \times K}$ separated from binary disjunction indicators $a_{\mathrm{bin}}, b_{\mathrm{bin}} \in \{0, 1\}^{K \times K}$ to eliminate quantization artifacts) at $\gamma_4 = \frac{1}{3}$:

| Single-Vertex Strip Relaxation (Regular, $W_T = 0$, $\gamma_4 = \frac{1}{3}$) | Exact Density Ceiling $z^*$ | Mechanism |
|---|---:|---|
| Slot 5 Thm 4.1 (`L0`, $X_v^+$ suffix only) | `0.27518` | $z^2 + \frac{1}{\gamma}(2z - \frac{1}{2})^2 = \frac{1}{12}$ |
| **`ONLY strip_E12 + sum(T) = C_100`** (`\|{(x,w): xi_x + eta_w > y}\| <= C_100` alone!) | **`~0.2705`** | **Drives 100% of the single-vertex strip drop!** Analytic proof in Thm 2.1 achieves **`0.271535`** unconditionally for all $W_T \ge 0$. |
| `FULL L1+` (adds `strip_E34`, `eta+teta`, `c_row` pointwise, `gBp`, `z12`) | `~0.2701` | Negligible additional gain (`0.0004`) over `strip_E12` alone |
| `L2 + r + Q` (adds column-sum $r_v(w)$ and $Q$ double-counting) | `~0.267–0.270` | Still allows flat-$\eta$ plateau at $z \in [0.256, 0.267]$ |
| **Full Single-Vertex 4-Block Matrix Model** ($E_1,\dots,E_4 \in [0, 1]^{5 \times 5}$ + BOTH dual strips $T_1 \in \{0, 1\}^{5 \times 5}$ on $X_v^+ \times Y_v^-$ and $T_2 \in \{0, 1\}^{5 \times 5}$ on $Y_v^+ \times X_v^-$) | **`0.270 < z^* < 0.273`** (`0.270: FEAS`, `0.273: INFEAS`, verified in Module 1) | **Proves single-vertex 4-block matrix models CANNOT cross `~0.270` (let alone `0.250`) without multi-vertex coupling!** |

---

## 2. Flagship Theorem 1 (`[PROVED]`): Unconditional $E_1 E_2$ Forbidden-Strip World Record for Doubly $d$-Regular `CH(4)`

Isolating the single active constraint from the ablation above—the pigeonhole counting bound $|\{(x, w) \in X_v^+ \times Y_v^- : \xi_{vx} + \eta_{vw} > y_v^+\}| \le e_B(X_v^+, Y_v^-)$—yields a **100% unconditional, finite-$n$ exact** theorem that works for **arbitrary** tournament out-degrees $t_v$ ($W_T \ge 0$) and **arbitrary** local gap counts $M_v \ge 0$, strictly beating Wave 11 Slot 5 (`P64`/`V54`) by `0.00365n`.

### 2.1 `[PROVED]` Exact Pointwise $N_v(w)$ Concave Envelope & Linear Lower Bound

**Lemma 2.1 (Exact Discrete Backward-Arc Accounting & Pointwise Strip Bound).** *Let $(T, A)$ be any doubly $d$-regular $\mathrm{QFree}(4)$ DTM on $n \ge 2$ vertices. Fix any $v \in V$, put $y_v^+ := t_v - d \ge 0$, $y_v^- := n - 1 - t_v - d \ge 0$, $a_v := 2d - t_v = d - y_v^+$, and $M_v := \mathrm{gaps}(A[X_v^+])$. Suppose $A[X_v^+]$ admits a linear ordering with $B_v \le \gamma M_v$ backward arcs (unconditionally $\gamma = \frac{1}{3}$ by `P64` / Slot 5 Thm 3.1). Put $s_v := \sqrt{2\gamma M_v}$ and $r_v := \sqrt{(2\gamma M_v - (a_v)_+^2)_+}$. Then for every real scalar $\alpha > 1$ and every $w \in Y_v^-$, letting $N_v(w) := |\{x \in X_v^+ : \xi_{vx} + \eta_{vw} > y_v^+\}|$:*
$$N_v(w) \;\ge\; \alpha\,\eta_{vw} \;-\; \Phi_\alpha(v), \qquad \Phi_\alpha(v) \;:=\; \max\Bigl\{\alpha(s_v - a_v),\;\; (\alpha - 1) y_v^+ - a_v + r_v\Bigr\}. \tag{2.1}$$

*Proof.* Order $X_v^+ = \{x_0, x_1, \dots, x_{d-1}\}$ with $B_v \le \gamma M_v$ backward arcs, and let $b_{\mathrm{out}}(x_i)$ be the number of backward arcs leaving $x_i$ to earlier indices $j < i$. Since $x_i$ has $d - 1 - i$ vertices after it, $s_{v, x_i} \le (d - 1 - i) + b_{\mathrm{out}}(x_i)$, hence
$$\xi_{v, x_i} \;=\; d - s_{v, x_i} \;\ge\; (i + 1) - b_{\mathrm{out}}(x_i).$$
Furthermore $\xi_{v, x_i} \le y_v^+$ always. Define the nonnegative shortfall $r_i := (\min(i + 1, y_v^+) - \xi_{v, x_i})_+ \ge 0$. For every $i \in \{0, \dots, d - 1\}$:
- if $i + 1 \le y_v^+$, then $(i + 1 - y_v^+)_+ = 0$ and $r_i = (i + 1 - \xi_{v, x_i})_+ \le b_{\mathrm{out}}(x_i)$;
- if $i + 1 > y_v^+$, then $\xi_{v, x_i} \le y_v^+ < i + 1$, so $b_{\mathrm{out}}(x_i) \ge (i + 1) - \xi_{v, x_i} = (i + 1 - y_v^+) + (y_v^+ - \xi_{v, x_i}) = (i + 1 - y_v^+)_+ + r_i$.

Summing over $i = 0, \dots, d - 1$ gives exact disjoint accounting (with **zero** $O(1)$ error terms):
$$\sum_{i=0}^{d-1} r_i \;\le\; B_v - \sum_{k=1}^{(a_v)_+} k \;=\; B_v - \frac{(a_v)_+((a_v)_+ + 1)}{2} \;\le\; \gamma M_v - \frac{(a_v)_+^2}{2} \;=:\; R_v. \tag{2.2}$$
Note $R_v \ge 0$ automatically since $\sum r_i \ge 0$, so $2\gamma M_v \ge (a_v)_+^2$ holds pointwise at every vertex $v$ (hence $r_v = \sqrt{2 R_v}$).

Now fix any $w \in Y_v^-$, write $\eta := \eta_{vw} \in \{0, 1, \dots, y_v^+\}$ and $\tau := y_v^+ - \eta$. The set of indices $I(\eta) := \{i \in \{0, \dots, d - 1\} : \min(i + 1, y_v^+) > \tau\}$ has cardinality $(d - \tau)_+ = (a_v + \eta)_+$. Let $k$ be the number of indices $i \in I(\eta)$ that fail $\xi_{v, x_i} > \tau$; then $N_v(w) \ge (a_v + \eta)_+ - k$, and each failing $i \in I(\eta)$ satisfies $r_i \ge \min(i + 1, y_v^+) - \tau$. The multiset $\{\min(i + 1, y_v^+) - \tau : i \in I(\eta)\}$ equals $\{1, 2, \dots, \eta\}$ plus $(a_v)_+$ copies of $\eta$ (when $a_v \ge 0$), or $\{1, 2, \dots, (a_v + \eta)_+\}$ (when $a_v < 0$). Summing the $k$ smallest elements of this multiset yields:
- **Case 1 ($k \le \eta$, covering all $a_v < 0$ and small $k$ for $a_v \ge 0$):** $R_v \ge \sum_{j=1}^k j = \frac{k(k+1)}{2} \ge \frac{k^2}{2}$, hence $k \le \sqrt{2 R_v} = r_v$. Thus
  $$N_v(w) \;\ge\; (a_v + \eta)_+ - r_v \;\ge\; a_v + \eta - r_v \;\ge\; \alpha\eta - \bigl((\alpha - 1)y_v^+ - a_v + r_v\bigr),$$
  using $(\alpha - 1)\eta \le (\alpha - 1)y_v^+$ since $\alpha > 1$ and $\eta \le y_v^+$.
- **Case 2 ($a_v \ge 0$ and $k > \eta$):** Necessarily $\eta \ge 1$ (if $\eta = 0$, $N_v(w) \ge 0$ directly), and
  $$R_v \;\ge\; \frac{\eta(\eta + 1)}{2} + (k - \eta)\eta \;\ge\; \eta\!\left(k - \frac{\eta}{2}\right) \;\implies\; k \;\le\; \frac{\eta}{2} + \frac{R_v}{\eta}.$$
  Hence $N_v(w) \ge g(\eta) := \max\!\left(0,\; a_v + \frac{\eta}{2} - \frac{R_v}{\eta}\right)$. Notice $g(\eta)$ is increasing and concave on $(0, \infty)$, with unique root $\eta_0$ solving $a_v + \frac{\eta_0}{2} - \frac{R_v}{\eta_0} = 0$, i.e., $\eta_0 = \sqrt{a_v^2 + 2 R_v} - a_v = \sqrt{2\gamma M_v} - a_v = s_v - a_v$. Because $N_v(w) \ge 0$ everywhere and $N_v(w) \ge a_v + \eta - r_v$ whenever $k \le \eta$:
  - If $\eta \le \eta_0 = s_v - a_v$, then $\alpha\eta - \alpha(s_v - a_v) \le 0 \le N_v(w)$!
  - If $\eta > \eta_0$, look at the concave function $h(\eta) := a_v + \frac{\eta}{2} - \frac{R_v}{\eta} - \alpha\eta = a_v - \bigl(\alpha - \frac{1}{2}\bigr)\eta - \frac{R_v}{\eta}$ on $[\eta_0, \min(y_v^+, \eta_1)]$ where $\eta_1 = \sqrt{2 R_v} = r_v$ is the transition $k = \eta$ (note: for $\eta \ge r_v$, $k \le \eta$ holds whenever $R_v \ge \eta(\eta/2)$, so Case 2 only arises for $\eta < r_v$!). By concavity of $h$ on $[\eta_0, r_v]$, its minimum on $[\eta_0, r_v]$ is attained at one of the two endpoints:
    - at $\eta = \eta_0$: $h(\eta_0) = -\alpha \eta_0 = -\alpha(s_v - a_v)$;
    - at $\eta = r_v$: $h(r_v) = a_v + \frac{r_v}{2} - \frac{r_v}{2} - \alpha r_v = a_v - \alpha r_v = a_v + r_v - r_v - \alpha r_v \ge -\bigl((\alpha - 1)y_v^+ - a_v + r_v\bigr)$ (since $r_v \le y_v^+$ whenever $r_v$ lies in $[\eta_0, y_v^+]$; and if $r_v > y_v^+$, then at $\eta = y_v^+$ we have $h(y_v^+) = a_v + \frac{y_v^+}{2} - \frac{r_v^2}{2 y_v^+} - \alpha y_v^+ \ge a_v - (\alpha - 1)y_v^+ - r_v$ because $\frac{y_v^+}{2} + \frac{r_v^2}{2 y_v^+} \ge r_v$ by AM–GM!!).

Thus in **every** case (both $a_v \ge 0$ and $a_v < 0$, all $\eta \in [0, y_v^+]$, all $r_v \ge 0$), $N_v(w) \ge \alpha\eta - \Phi_\alpha(v)$ holds pointwise with **zero** $O(1)$ error! $\square$

### 2.2 `[PROVED]` Unconditional Doubly $d$-Regular World Record (`0.27154758(n-1)` & `0.27153534(n-1)`)

**Theorem 2.1 (Unconditional $E_1 E_2$ Forbidden-Strip Ceiling for Doubly $d$-Regular $\mathrm{QFree}(4)$).** *Let $D = (V, A) \in \mathrm{QFree}(4)$ be doubly $d$-regular on $n \ge 2$ vertices. Then unconditionally (using only `P64`'s $\gamma_4 = \frac{1}{3}$):*
1. **Clean 4-digit exact rational certificate ($\alpha = \frac{17}{15}$, $\tau_2 = \frac{11}{60}$):**
   $$d \;<\; \frac{1641 + \sqrt{424328}}{8442}\,(n - 1) \;\approx\; 0.27154758\,(n - 1) \;<\; 0.27154758\,n \qquad \Bigl(4d < 1.086190\,(n - 1)\Bigr).$$
2. **Sharpest exact rational certificate ($\alpha = \frac{113}{100}$, $\tau_2 = \frac{93}{500}$):**
   $$d \;<\; \frac{3057849 + \sqrt{1504609155885}}{15778698}\,(n - 1) \;\approx\; 0.27153534\,(n - 1) \;<\; 0.27153534\,n \qquad \Bigl(4d < 1.086141\,(n - 1)\Bigr).$$
3. **Conditional propagation if $\gamma_4$ improves:**
   - If $\gamma_4 \le \frac{1}{4}$: $(\alpha, \tau_2) = (\frac{8}{7}, \frac{1}{6})$ gives $d < \frac{359 + \sqrt{13961}}{1768}\,(n - 1) \approx 0.26988500\,(n - 1)$ (`4d < 1.079540(n-1)`).
   - If $\gamma_4 \le \frac{1}{5}$: $(\alpha, \tau_2) = (\frac{7}{6}, \frac{3}{20})$ gives $d < \frac{1773 + \sqrt{252390}}{8466}\,(n - 1) \approx 0.26876734\,(n - 1)$ (`4d < 1.075069(n-1)`).

*Proof (100% Exact `ℚ` Algebra, Zero Floating-Point Steps, Zero $O(1)$ Error Terms).*
Let $N := n - 1 \ge 1$ and $u := d / N$. If $u \le \frac{1}{4}$, the bound holds trivially, so assume $u \in (\frac{1}{4}, \frac{1}{2})$ (note $2d \le n - 1$ since $D$ is oriented, so $u \le \frac{1}{2}$ always, and in fact $u < \frac{1}{2}$ since $D$ is $4$-free). Complete $D$ to a DTM $(T, A)$ with $A^2 \le T$, and write $m_0 := \frac{N}{2}$, $\delta_v := t_v - m_0 \in [-y, y]$ where $y := m_0 - d = (\frac{1}{2} - u)N > 0$ and $a := 2d - m_0 = (2u - \frac{1}{2})N > 0$. Then $y_v^+ = y + \delta_v$, $y_v^- = y - \delta_v$, $a_v = a - \delta_v$, and $W_T := \sum_{v \in V} \delta_v^2$.

**Step 1 (Global Strip Summation Cancelling Per-Vertex Imbalance).** For every $v \in V$ and $w \in Y_v^-$, if $\xi_{vx} + \eta_{vw} > y_v^+$ then by pigeonhole in $Y_v^+$, $O_A(x) \cap I_A(w) \cap Y_v^+ \ne \varnothing$, so $(x, w) \in \operatorname{supp}(E_1 E_2) \subseteq B[X_v^+, Y_v^-]$. Therefore $\sum_{w \in Y_v^-} N_v(w) \le e_B(X_v^+, Y_v^-)$. Summing Lemma 2.1 over all $w \in Y_v^-$ and all $v \in V$, and using the exact global identity $\sum_{v \in V} e_B(X_v^+, Y_v^-) = C_{100} = \sum_{v \in V} |E_2(v)| = \sum_{v \in V} \sum_{w \in Y_v^-} \eta_{vw}$:
$$C_{100} \;\ge\; \sum_{v \in V}\sum_{w \in Y_v^-} N_v(w) \;\ge\; \alpha\, C_{100} - \sum_{v \in V} y_v^-\, \Phi_\alpha(v) \;\implies\; (\alpha - 1)\, C_{100} \;\le\; \sum_{v \in V} y_v^-\, \Phi_\alpha(v). \tag{2.3}$$

**Step 2 (Matched-Slope AM–GM Linearization in $M_v$).** Fix rational parameters $\alpha > 1$ and $\tau_2 > 0$ with $K_M := \gamma / \tau_2 > \alpha - 1$, and set $\tau_1 := \alpha \tau_2$. By AM–GM ($y_v^- \sqrt{2X} \le \frac{X}{\tau} + \frac{\tau}{2}(y_v^-)^2$):
- On Branch 1: $\alpha y_v^- (s_v - a_v) \le \alpha\bigl(\frac{\gamma}{\tau_1} M_v + \frac{\tau_1}{2}(y_v^-)^2 - y_v^- a_v\bigr) = K_M M_v + Q_1(\delta_v)$, where
  $$Q_1(\delta) \;:=\; \alpha\!\left(\frac{\tau_1}{2}(y - \delta)^2 - (y - \delta)(a - \delta)\right).$$
- On Branch 2: $y_v^-\bigl((\alpha - 1)y_v^+ - a_v + r_v\bigr) \le \frac{\gamma}{\tau_2} M_v + Q_2(\delta_v) = K_M M_v + Q_2(\delta_v)$, where
  $$Q_2(\delta) \;:=\; -\frac{1}{2\tau_2}(a - \delta)_+^2 + \frac{\tau_2}{2}(y - \delta)^2 + (y - \delta)\bigl((\alpha - 1)(y + \delta) - (a - \delta)\bigr).$$
Because $\tau_1 = \alpha\tau_2$, **both** branches have the identical coefficient $K_M = \gamma/\tau_2$ on $M_v$, so
$$y_v^-\,\Phi_\alpha(v) \;\le\; K_M M_v + \max\bigl(Q_1(\delta_v),\, Q_2(\delta_v)\bigr).$$
Averaging `(2.3)` over $(T, A)$ and its reversal $(T^\top, A^\top)$ (which maps $\delta_v \mapsto -\delta_v$ while preserving $C_{100}, M, W_T$ identically) yields:
$$(\alpha - 1)\, C_{100} \;\le\; K_M M + \sum_{v \in V} F_{\mathrm{sym}}(\delta_v), \qquad F_{\mathrm{sym}}(\delta) := \frac{\max(Q_1(\delta), Q_2(\delta)) + \max(Q_1(-\delta), Q_2(-\delta))}{2}. \tag{2.4}$$

**Step 3 (Exact Finite-$n$ Elimination of $C_{100}, M, W_T$ via `(D.1)`).** Recall the exact identities $C_{100} = \frac{nd^2 + nd}{2} + M + U_{00} > \frac{1}{2} n N^2 u^2 + M$ and `(D.1)`:
$$2M + W_T \;\le\; \frac{n(n^2 - 1)}{12} - nd^2 - nd \;=\; n N^2\!\left(\frac{1}{12} - u^2\right) + n N\!\left(\frac{1}{6} - u\right) \;<\; n N^2\!\left(\frac{1}{12} - u^2\right)$$
strictly, because $u > \frac{1}{4} > \frac{1}{6}$! Substituting $C_{100} > \frac{1}{2} n N^2 u^2 + M$ and $M < \frac{1}{2} n N^2(\frac{1}{12} - u^2) - \frac{1}{2} W_T$ into `(2.4)`, letting $c_W := \frac{K_M - (\alpha - 1)}{2} > 0$, we obtain the **strict** finite-$n$ inequality:
$$n N^2\!\left[\frac{\alpha - 1}{2} u^2 - \frac{K_M - (\alpha - 1)}{2}\!\left(\frac{1}{12} - u^2\right)\right] \;<\; \sum_{v \in V} \Bigl(F_{\mathrm{sym}}(\delta_v) - c_W \delta_v^2\Bigr). \tag{2.5}$$

**Step 4 (Exact 3-Quadratic Completed-Square Closure for ALL $\delta_v \in \mathbb{R}$ and ALL $u \in [u_*, \frac{1}{2}]$).** Every term in $F_{\mathrm{sym}}(\delta) - c_W \delta^2$ is **exactly homogeneous of degree 2 in $N = n - 1$**; write $\delta = \hat{\delta} N$ and normalize by $N^2$. By symmetry $\hat{\delta} \leftrightarrow -\hat{\delta}$, assume $\hat{\delta} \ge 0$. Write $Q_2(\hat{\delta}) = Q_{2p}(\hat{\delta})$ when $\hat{\delta} \le \hat{a}$ ($\hat{a} := 2u - \frac{1}{2} > 0$) and $Q_2(\hat{\delta}) = Q_{2z}(\hat{\delta})$ when $\hat{\delta} \ge \hat{a}$ (dropping $-\frac{(\hat{a}-\hat{\delta})^2}{2\tau_2}$). Since $-\hat{\delta} \le 0 < \hat{a}$, we always have $Q_2(-\hat{\delta}) = Q_{2p}(-\hat{\delta})$. Thus $F_{\mathrm{sym}}(\hat{\delta}) - c_W \hat{\delta}^2$ is bounded by the maximum of the five quadratics $H_{ij}(\hat{\delta}) := \frac{Q_i(\hat{\delta}) + Q_j(-\hat{\delta})}{2} - c_W \hat{\delta}^2$ for $(i, j) \in \{(1, 1), (2p, 2p), (1, 2p), (2p, 1)\}$ (on $[0, \hat{a}]$) and $(i, j) \in \{(1, 1), (2z, 2p), (1, 2p), (2z, 1)\}$ (on $[\hat{a}, \infty)$).

For **all four certificates** in Module 2 of [`verify_t4a_multivertex_strip_gamma4.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t4a_goal15_multivertex_strip/verify_t4a_multivertex_strip_gamma4.py), exact `Fraction` arithmetic verifies:
1. All five $\hat{\delta}^2$-coefficients $A_{ij}$ (constants independent of $u$!) are **strictly negative** (e.g. for $(\frac{17}{15}, \frac{11}{60})$: $A_{11} \approx -1.858$, $A_{22} \approx -4.611$, $A_{12} \approx -3.235$, $A_{2z,2p} \approx -3.248$, $A_{2z,1} \approx -1.871$).
2. Both affine-in-$u$ derivatives $H'_{2z,2p}(\hat{a}; u)$ and $H'_{2z,1}(\hat{a}; u)$ are **$\le 0$** at both endpoints $u = \frac{1}{4}$ and $u = \frac{1}{2}$ (hence $\le 0$ for every $u \in [\frac{1}{4}, \frac{1}{2}]$). Since $Q_{2z}(\hat{a}) = Q_{2p}(\hat{a})$ identically and $A_{2z,2p}, A_{2z,1} < 0$, every $\hat{\delta} \ge \hat{a}$ satisfies $H_{2z,2p}(\hat{\delta}) \le H_{2p,2p}(\hat{a}) \le C_{2p}(u)$ and $H_{2z,1}(\hat{\delta}) \le H_{2p,1}(\hat{a}) \le \max_{\mathbb{R}} H_{1,2p}$.
3. Hence for **every** $\hat{\delta} \in \mathbb{R}$, $F_{\mathrm{sym}}(\hat{\delta}) - c_W \hat{\delta}^2 \le \max\!\bigl(C_1(u),\; C_{2p}(u),\; M_{12}(u)\bigr)$, where $M_{12}(u) := \frac{C_1(u) + C_{2p}(u)}{2} - \frac{(B_1(u) - B_{2p}(u))^2}{16 A_{12}}$ is obtained by completing the square in $\hat{\delta}$!
4. Subtracting each of $C_1(u), C_{2p}(u), M_{12}(u)$ from the LHS of `(2.5)` produces three exact integer quadratics $P_{11}(u), P_{22}(u), P_{12}(u)$:

| Certificate ($\gamma_4; \alpha, \tau_2$) | Dominating Quadratic $P_{22}(u) > 0$ | Exact Closed-Form Root $u_*$ | $4 u_*$ | Aux Roots ($P_{11}, P_{12} < u_*$) |
|---|---|---|---|---|
| **UNCOND** $(\frac{1}{3}; \frac{17}{15}, \frac{11}{60})$ | $151956\,u^2 - 59076\,u + 4837$ | $\frac{1641 + \sqrt{424328}}{8442} \approx \mathbf{0.27154758}$ | **`1.086190`** | `0.269737`, `0.271492` |
| **UNCOND** $(\frac{1}{3}; \frac{113}{100}, \frac{93}{500})$ | $7889349\,u^2 - 3057849\,u + 248621$ | $\frac{3057849 + \sqrt{1504609155885}}{15778698} \approx \mathbf{0.27153534}$ | **`1.086141`** | `0.269821`, `0.271517` |
| COND $(\frac{1}{4}; \frac{8}{7}, \frac{1}{6})$ | $1768\,u^2 - 718\,u + 65$ | $\frac{359 + \sqrt{13961}}{1768} \approx 0.26988500$ | `1.079540` | `0.266932`, `0.269402` |
| COND $(\frac{1}{5}; \frac{7}{6}, \frac{3}{20})$ | $16932\,u^2 - 7092\,u + 683$ | $\frac{1773 + \sqrt{252390}}{8466} \approx 0.26876734$ | `1.075069` | `0.264134`, `0.267598` |

Exact `Fraction` bracket checks confirm that $P_{11}$ (concave, $> 0$ at $u_{\mathrm{br}} < u_*$ and at $\frac{1}{2}$), $P_{12}$ (convex, $> 0$ with positive derivative at $u_{\mathrm{br}}$), and $P_{22}$ (convex, positive derivative at $u_{\mathrm{br}}$) are **simultaneously $> 0$** on $[u_*, \frac{1}{2}]$, contradicting `(2.5)` whenever $u \ge u_*$. Hence $u < u_*$, i.e. $d < u_*(n - 1)$ for every finite $n \ge 2$. $\square$

### 2.3 `[PROVED]` / `[OBSTRUCTED]` Irregular Weighted-Eulerian $E_1 E_2$ Lift & `Wall W52`

**Proposition 2.2 (Exact Irregular Signed $E_1 E_2$ Identity & Small-Variance Regime).** *In any (possibly irregular) unweighted Eulerian $\mathrm{QFree}(4)$ DTM $(T, A)$, ordering each $X_v^+$ with $B_v \le \gamma M_v$ backward arcs and defining $W_v(w) := \{x_i \in X_v^+ : i + 1 > y_v^+ - \eta_{vw},\, \xi_{v, x_i} \le y_v^+ - \eta_{vw}\} \cup \{x_i : i + 1 > y_v^+\}$, the exact signed accounting inequality*
$$\sum_{x_i \in S_v^+(w)} \bigl(i + 1 - (y_v^+ - \eta_{vw})\bigr) \;+\; \sum_{x_i \in W_v(w) \setminus S_v^+(w)} (i + 1 - y_v^+) \;\le\; B_v \;+\; \sum_{x \in W_v(w)} (d_v - d_x)$$
*holds pointwise for every $v \in V$ and every $w \in Y_v^-$ (verified 100% in Module 2 on all 4 irregular Eulerian DTMs), forcing $B_v + E_v(w) \ge \frac{1}{2}(a_v)_+^2 \ge 0$ automatically and yielding*
$$(\alpha - 1)\, C_{100} \;\le\; \frac{1}{\tau_2}\bigl(\gamma M + E_{\mathrm{sym}}(\bar{\beta})\bigr) + \sum_{v \in V} F_{\mathrm{sym}}(d_v - d,\, \delta_v), \qquad \bar{\beta}_{vx} := \frac{1}{y_v^-}\bigl|\{w \in Y_v^- : x \in W_v(w)\}\bigr| \in [0, 1].$$
- **`[OBSTRUCTED]` New Wall `W52` (Non-Monotone Irregular Weight Penalty $O(\sqrt{V_A})$):** Because $\bar{\beta}_{vx}$ is **non-monotone** in the ordering of $X_v^+$ (leaving a non-suffix excess $\Delta_{\mathrm{suf}} \sim k N_v(w)$ inside Slot 5's $S + G + L$ bound), bounding $|E(\bar{\beta})| = |\sum_{(v,x)\in A}(\bar{\beta}_{vx} - \frac{1}{2})(d_v - d_x)| \le \sum_v d_v |d_v - d| \le V_A + d\sqrt{n V_A}$ incurs an $O(\sqrt{V_A})$ penalty. Consequently, the irregular strip lift strictly beats `P64`'s `0.279723` (`1.118891 < 28/25`) in the near-regular regime $V_A / n^3 \ll 1$ (approaching `0.271548` as $V_A/n^3 \to 0$), but a naive two-case split with `P64` Thm 4.2 does not achieve a macroscopic ($> 10^{-4}$) drop across unrestricted $V_A > 0$. Closing unrestricted irregular `1.118891` cleanly requires either proving $\gamma_4 < \frac{1}{3}$ (Section 4) or proving the multi-vertex Pairwise-3-Cycle LP dual (Section 3).

---

## 3. Flagship Theorem 2 & Discovery: Multi-Vertex Pairwise-3-Cycle Pigeonhole LP (`0.250000` Ceiling) & Kneser–Hall Bijection Theorem

### 3.1 `[PROVED]` Exact Formulation & Complete Resolution of Stage 1 Question 1

When we couple the $E_1 E_2$ bucket-pigeonhole constraint $A_{ik} + A_{kj} \le 1 + T_{ij}$ simultaneously across **all** $K$ vertex blocks of a quotient tournament $T$ (with positive block weights $w_1, \dots, w_K$), notice that $A_{ik} + A_{kj} \le 1 + T_{ij}$ is trivial whenever $T_{ij} = 1$, and nontrivial **if and only if** $(i \to k \to j \to i)$ is a **directed $3$-cycle of $T$**! This yields the **Multi-Vertex Pairwise-3-Cycle Pigeonhole LP**:
$$P(T, w) \;:=\; \max\left\{\sum_{i \to j} w_i w_j A_{ij} \;:\; 0 \le A_{ij} \le 1,\;\; \sum_{j: i\to j} w_j A_{ij} = \sum_{j: j\to i} w_j A_{ji},\;\; A_{ij} + A_{jk} \le 1\;\forall (i \to j \to k \to i) \in \mathcal{C}_3(T)\right\}. \tag{3.1}$$
Crucially:
- **Strictly weaker than Goal 15's fractional DTM LP:** Goal 15's fractional triangle-packing LP imposes $A_{ij} + A_{jk} + A_{ki} \le 1$ on every $C_3$, whereas `(3.1)` imposes only the pairwise constraint $A_{ij} + A_{jk} \le 1$ (permitting $A \equiv \frac{1}{2}$ on every regular tournament $T$, where triangle sum $= \frac{3}{2} > 1$ and objective $= \frac{1}{4}(1 - \|w\|_2^2)$ identically!).
- **Still a valid relaxation of full Goal 15:** Every $0\text{-}1$ DTM $(T, A)$ satisfies $A^2 \le T \implies A_{ij} + A_{jk} \le 1$ on every directed $C_3$ of $T$.
- **Centered $x = 2A - 1 \in [-1, 1]^{E(T)}$ reformulation:** Writing $x_{ij} = 2A_{ij} - 1$, the exact Goal 15 ceiling $P(T, w) \le \frac{1}{4}((\sum w)^2 - \sum w^2)$ is **100% equivalent** to:
  $$\mathrm{OPT}_x(T, w) \;:=\; \max\left\{\sum_{i \to j} w_i w_j x_{ij} \;:\; x \in [-1, 1]^{E(T)},\;\; \sum_j w_i w_j (x_{ij} - x_{ji}) = -2 w_i \delta_w(i),\;\; x_{ij} + x_{jk} \le 0 \text{ on } \mathcal{C}_3(T)\right\} \;\le\; 0, \tag{3.2}$$
  where $2\delta_w(i) := \sum_{j: i \to j} w_j - \sum_{j: j \to i} w_j$.
- **Graph-theoretic interpretation (`G_T` and `D_T`):** Define:
  - the undirected **pairwise-3-cycle graph $G_T$** on vertex set $E(T)$, where two arcs $e, f \in E(T)$ are adjacent iff $e, f$ lie in a common directed $3$-cycle of $T$;
  - the directed **3-cycle-corner digraph $D_T$** on vertex set $E(T)$, where $(i \to j) \to (j \to k)$ iff $(i \to j \to k \to i)$ is a directed $3$-cycle of $T$.
  When $(T, w)$ is **weighted-regular (bipartisan)** ($(T - T^\top) w = 0, w > 0$, so $\delta_w \equiv 0$), dropping the Eulerian constraint completely (`no_Eul`) gives $\mathrm{OPT}_x^{\mathrm{noEul}}(T, w) = 0$ **if and only if** $G_T$ admits a **$w_i w_j$-weighted fractional perfect matching** (equivalently by Balinski–Tutte duality, $w(A) \le w(N_{G_T}(A))$ for **every** $0\text{-}1$ subdigraph $A \subseteq T$ with $A^2 \le T$—**not even Eulerian!**).

### 3.2 `[PROVED]` Kneser–Hall Exact 2-Factor Bijection Theorem on ALL Odd Finite Abelian Cayley Tournaments

**Theorem 3.1 (Kneser–Hall Exact 2-Factor Bijection & Non-Eulerian `0.250000` Closure for ALL Abelian Cayley Tournaments).** *Let $G$ be any finite Abelian group of odd order $n = 2r + 1$, let $S \subset G \setminus \{0\}$ satisfy $S \sqcup (-S) = G \setminus \{0\}$ ($|S| = r$), and let $T = \mathrm{Cay}(G, S)$.*
1. **Universal Hall Expansion:** For **every** subset $I \subseteq S$ (with NO assumption that $I + I \subseteq S$!),
   $$|(S + I) \cap (-S)| \;\ge\; |I|. \tag{3.3}$$
2. **Exact 2-Factor Bijection:** There exists a bijection $\pi : S \xrightarrow{\sim} S$ such that $s + \pi(s) \in -S$ for every $s \in S$. Consequently, $D_T$ admits an integral $G$-invariant cycle cover and $G_T$ admits an integral $G$-invariant $2$-factor (fractional perfect matching of weight $\frac{n(n-1)}{4}$).
3. **Exact `0.250000` (`1.000000`) Bound Without Eulerian or Cayley Symmetry:** For **every** fractional edge-weighting $A \in [0, 1]^{E(T)}$ (not necessarily Eulerian, not necessarily Cayley!) obeying $A_e + A_f \le 1$ on every directed $3$-cycle of $T$—and in particular every $0\text{-}1$ subdigraph $A \subseteq T$ with $A^2 \le T$—
   $$\sum_{e \in E(T)} A_e \;\le\; \frac{n(n - 1)}{4}.$$

*Proof (12 Self-Contained Lines via Kneser's Theorem & Hall's Marriage Theorem).*
(1) If $I = \varnothing$, `(3.3)` is trivial, so assume $I \ne \varnothing$. Since $I \subseteq S$ and $S \cap (-S) = \varnothing$, we have $0 \notin S + I$, so $S + I \subseteq S \sqcup (-S)$ and $|(S + I) \cap (-S)| = |S + I| - |(S + I) \cap S|$. Let $H := \operatorname{Stab}(S + I) \le G$, $h := |H|$ (necessarily odd since $h \mid n$). Because $0 \notin S + I$, we have $H \cap (S + I) = \varnothing$, and because $S \sqcup (-S) = G \setminus \{0\}$, the subgroup $H$ contains exactly $\frac{h - 1}{2}$ elements of $S$ and $\frac{h - 1}{2}$ elements of $-S$.
- **Case A ($h \ge 3$):** Then $|S \cap H| = \frac{h-1}{2} \ge 1$, so $H \subseteq S + H$, giving $|S + H| - |S| \ge |H| - |S \cap H| = \frac{h + 1}{2}$. Also $|(S + I) \cap S| \le |S \setminus H| = r - \frac{h - 1}{2}$. By Kneser's Theorem,
  $$|(S + I) \cap (-S)| \;=\; |S + I| - |(S + I) \cap S| \;\ge\; \bigl(|S + H| + |I + H| - h\bigr) - \Bigl(r - \frac{h - 1}{2}\Bigr) \;=\; (|S + H| - r) + |I + H| - \frac{h + 1}{2} \;\ge\; |I|.$$
- **Case B ($h = 1$ and $S \not\subseteq S + I$):** By Kneser's Theorem, $|S + I| \ge r + |I| - 1$, while $|(S + I) \cap S| \le r - 1$; subtracting gives $|(S + I) \cap (-S)| \ge |I|$.
- **Case C ($h = 1$ and $S \subseteq S + I$):** Put $C := G \setminus (S + I)$. Since $0 \notin S + I$ and $S \subseteq S + I$, we have $0 \in C$ (so $C \ne \varnothing$) and $C \cap S = \varnothing$ (so $C \subseteq (-S) \cup \{0\}$). Moreover:
  - $(C - I) \cap S = \varnothing$ (if $c - a = s \in S$ then $c = s + a \in S + I$, impossible);
  - $0 \notin C - I$ (if $c - a = 0$ then $c = a \in I \subseteq S$, contradicting $C \cap S = \varnothing$).
  Hence $C - I \subseteq -S$. Let $K := \operatorname{Stab}(C - I) \le G$, $\kappa := |K|$ (odd). Because $0 \notin C - I$, we have $K \cap (C - I) = \varnothing$, so $|C - I| \le |(-S) \setminus K| = r - \frac{\kappa - 1}{2}$. On the other hand, $0 \in C \implies K \subseteq C + K$, and $C \cap K \subseteq ((-S) \cup \{0\}) \cap K$ has size $\le \frac{\kappa + 1}{2}$, so $|C + K| - |C| \ge \kappa - \frac{\kappa + 1}{2} = \frac{\kappa - 1}{2}$. Applying Kneser's Theorem to $C + (-I)$ with $|C| = 2r + 1 - |S + I|$:
  $$r - \frac{\kappa - 1}{2} \;\ge\; |C - I| \;\ge\; |C + K| + |(-I) + K| - \kappa \;\ge\; \Bigl(2r + 1 - |S + I| + \frac{\kappa - 1}{2}\Bigr) + |I| - \kappa \;=\; 2r - |S + I| + |I| - \frac{\kappa - 1}{2}.$$
  The $-\frac{\kappa - 1}{2}$ cancels identically on both sides, yielding $|S + I| \ge r + |I|$, hence $|(S + I) \cap (-S)| = |S + I| - r \ge |I|$.

(2) Consider the bipartite graph on $(S, S)$ with edges $\{(s, t) : s + t \in -S\}$. For every $I \subseteq S$, the right neighborhood of $I$ is $\{t \in S : \exists s \in I,\; s + t \in -S\} = \{t \in S : -t \in S + (-I)\}$—wait: even cleaner, $(s, t)$ is an edge iff $-(s + t) \in S$, and for fixed $I \subseteq S$, the set of $t \in S$ such that $\exists s \in I, s + t \in -S$ has size $|(-S - I) \cap S| = |(S + I) \cap (-S)| \ge |I|$ by `(3.3)`! By Hall's Marriage Theorem, there is a bijection $\pi : S \xrightarrow{\sim} S$ with $s + \pi(s) \in -S$ for all $s \in S$.

(3) For every $v \in G$ and $s \in S$, since $-(s + \pi(s)) \in S$, the triple $(v \to v + s \to v + s + \pi(s) \to v)$ is a directed $3$-cycle of $T = \mathrm{Cay}(G, S)$. Summing $A_{v,\, v + s} + A_{v + s,\, v + s + \pi(s)} \le 1$ over all $(v, s) \in G \times S$ visits every arc of $E(T)$ **exactly twice** (once via $(v, s)$ and once via $(v + s, \pi(s))$ since $\pi$ is a bijection), giving $2\sum_{e \in E(T)} A_e \le n r = \frac{n(n - 1)}{2}$. $\square$

### 3.3 `[PROVED]` Exact Weighted-Regular Identity, Single-Arc & Complete-Bipartite $G_T$ Expansion

**Proposition 3.2 (Weighted-Regular $3$-Cycle/Transitive Identity & Factor-2 Expansion).** *Let $(T, w)$ be any weighted-regular (bipartisan) tournament ($(T - T^\top) w = 0$, $w > 0$, $\sum w = 1$).*
1. **Exact arcwise identity:** For every arc $(x \to y) \in E(T)$, putting $c_3^w(x \to y) := \sum_{z : y \to z \to x} w_z$ and $t_2^w(x \to y) := \sum_{z : x \to z \to y} w_z$,
   $$c_3^w(x \to y) \;-\; t_2^w(x \to y) \;=\; \frac{w_x + w_y}{2}. \tag{3.4}$$
2. **Single-arc $2\times$ expansion:** For every arc $e = (x \to y) \in E(T)$, $w(N_{G_T}(\{e\})) = (w_x + w_y) c_3^w(x \to y) \ge \frac{(w_x + w_y)^2}{2} \ge 2 w_x w_y = 2 w(\{e\})$.
3. **Complete-bipartite $2\times$ expansion:** In every regular tournament $T$ on $n = 2r + 1$ vertices, for every complete bipartite subdigraph $A = (Y \to Z) \subseteq T$ ($|Y| = p, |Z| = q$), $|N_{G_T}(A)| \ge \frac{(p + q)^2}{2} \ge 2pq = 2|A|$.

*Proof.* (1) Subtract $\sum_z w_z(T_{xz} - T_{zx}) = 0$ from $\sum_z w_z(T_{yz} - T_{zy}) = 0$: vertices $z \notin \{x, y\}$ with $y \to z \to x$ contribute $+2w_z$, those with $x \to z \to y$ contribute $-2w_z$, others contribute $0$, and $z \in \{x, y\}$ contributes $-(w_x + w_y)$. (2) Immediate from (1) and AM–GM. (3) Let $W = V \setminus (Y \cup Z)$, $a_w = e_T(w, Y)$, $b_w = e_T(Z, w)$ for $w \in W$. Regularity yields $\sum_{w \in W}(q a_w + p b_w - pq) = pq \frac{p+q}{2}$, while for every $a_w \in [1, p], b_w \in [1, q]$ the linear function $pq(a_w + b_w) - (p+q)(q a_w + p b_w - pq) = pq(p+q) - q^2 a_w - p^2 b_w \ge 0$ on $[0, p] \times [0, q]$; summing over $w$ with $a_w, b_w \ge 1$ yields $|N_{G_T}(A)| \ge \frac{(p+q)^2}{2} \ge 2pq$. $\square$

### 3.4 `[OPEN — 0 VIOLATIONS]` Empirical Audit of Multi-Vertex Pairwise-3-Cycle LP (`0.250000` Ceiling) & Exact $D_T$ vs $G_T$ Separation

Across **all** tested tournaments—both in our exploratory audits (`task-137`, `task-149`, `task-161`, `stage2_probe_GT_fpm_proof.py`) and reproduced cleanly in Module 3 of [`verify_t4a_multivertex_strip_gamma4.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t4a_goal15_multivertex_strip/verify_t4a_multivertex_strip_gamma4.py)—the multi-vertex Pairwise-3-Cycle LP obeys **`0` violations** of the exact `0.250000` (`1.000000`) ceiling:

| Test Regime | Scope & Stress Level | `G_T` / `P(T, w)` Result (`OPT_x <= 0`) | Directed `D_T` Cycle Cover |
|---|---|---|---|
| **Abelian Cayley** | `90/90` across 9 groups ($\mathbb{Z}_5..\mathbb{Z}_{21}, \mathbb{Z}_3^2, \mathbb{Z}_3\times\mathbb{Z}_5, \mathbb{Z}_3^3$) | **`[PROVED]`** (`Thm 3.1`, exact Hall bijection $\pi$) | **`[PROVED]`** (exact bijection) |
| **Exhaustive $K = 4, 5$** | ALL `64` ($K=4$) & ALL `1,024` ($K=5$) tournaments | **`0` viols** (`max OPT_x = -2.0` / `0.000000`) | N/A (non-regular) |
| **Regular $T$ (`no_Eul`)** | `161+` regular $T$ ($K = 5..19$, incl. extreme $\mathrm{Var}(c_3)$, `Paley_19`, `Rot_17`, `T5[T3]`, `T3[T5]`, SA) | **`0` viols** (`max no_Eul = 0.000000`, even dropping $B_1 A = 0$!) | **`0/120` fails** (`max_def = 0.0`) |
| **Non-Abelian Cayley $F_{21}$** | `15/15` random right-Cayley $T$ on $\mathbb{Z}_7 \rtimes \mathbb{Z}_3$ | **`0` viols** (`no_Eul = 0.000000`) | **`0/15` fails** (`max_def = 0.0`) |
| **Non-Regular Bipartisan $(T, w)$** | `358` ($K \le 19$, weight ratio up to `483:1`) + `Nested T3^5` (`81:1`) + `71` in Module 3 | **`0` viols** (`max no_Eul = 0.000000` — $G_T$ weighted FPM exists 100%!) | **`[DISPROVED]`:** fails `97/131` (`max_def = 0.0437`) and `40/71`! |
| **Irregular Weighted $(T, w)$** | `15,000+` SA ($K = 4..14$) + DTM tournaments (`W44_D21`, `F1(C5)`, `T5[T5]`) | **`0` viols** (`OPT_x <= 0`), **EVEN DROPPING $A \ge 0$ (`ONLY A <= 1`)!** | N/A |
| **Dropping $A \le 1$ (`ONLY A >= 0`)** | Closed-form $K = 7$ transitive $0 \to \dots \to 6$ + arc $6 \to 0$, $w = (\frac{1}{4}, \frac{1}{4}, \epsilon, \epsilon, \epsilon, \frac{1}{4}, \frac{1}{4}-3\epsilon)$ | **`[DISPROVED]`:** routing $F \approx \frac{1}{32}$ gives $\frac{7}{32} > \frac{6}{32}$ (`OPT_x = +0.0576 > 0` in Module 3) | N/A |

**Two High-Leverage Open Conjectures Isolated Directly by This Audit (`[OPEN]`):**
- **Conjecture 3A (`Bipartisan G_T Fractional Perfect Matching`):** Every weighted-regular (bipartisan) tournament $(T, w)$ ($(T - T^\top) w = 0, w > 0$) admits a $w_i w_j$-weighted fractional perfect matching of $G_T$ (equivalently, $w(A) \le w(N_{G_T}(A))$ for all $A \subseteq T$ with $A^2 \le T$). *Immediately closes `0.250000` (`1.000000`) for every regular/bipartisan DTM—even without Eulerian $A$!*
- **Conjecture 3B (`Pairwise-3-Cycle Dual with ONLY A <= 1`):** Every weighted tournament $(T, w)$ admits $(\theta \in \mathbb{R}^V,\, u \in \mathbb{R}_{\ge 0}^{E(T)},\, y \in \mathbb{R}_{\ge 0}^{\text{corners}(\mathcal{C}_3)})$ satisfying the **exact equality** $u_{ij} + \sum_{k: j\to k \to i}(y_{ijk} + y_{kij}) = w_i w_j(1 - \theta_i + \theta_j)$ for all $(i \to j) \in E(T)$ and $\sum_{i \to j} u_{ij} \le \sum_{i \to j} w_i w_j(\theta_i - \theta_j)$. *Immediately proves all of Goal 15 (`1.000000`)!*

---

## 4. Front 1: Sharp $\gamma_4$ Beyond Single-Cut $\frac{1}{3}$ — Exact Kills, SCC $\frac{2}{7}$, & Unbroken Survivors

### 4.1 `[PROVED]` No Induced-Neighborhood Bonus ($\gamma_4^{\mathrm{nbhd}} \ge \frac{1}{5}$)

**Proposition 4.1.** *In the tight Eulerian $\mathrm{QFree}(4)$ digraph $D = C_5[C_5]$ ($n = 25, d = 6$), every out-neighborhood $A[X_v^+]$ is isomorphic to the join $\{u\} \Rightarrow C_5$ ($6$ vertices, $1$ source dominating a $C_5$), which has $\mathrm{fas}(A[X_v^+]) = 1$ and $\mathrm{gaps}(A[X_v^+]) = 5$. Thus $\gamma_4^{\mathrm{nbhd}} \ge \frac{1}{5}$, matching the general $\mathrm{QFree}(4)$ lower bound.* (Verified in Module 4.)

### 4.2 `[DISPROVED]` Exact Kill Catalog Blocking Naive Paths Past $\frac{1}{3}$

| Candidate $\gamma_4 < \frac{1}{3}$ Mechanism | Verdict | Exact Counterexample / Limit (Verified in Module 4 & Stage 1) |
|---|---|---|
| Degree-weighted 2-layer cuts (`2_deg`, $w_v = d_v^+ + d_v^-$) | **`[DISPROVED]`** | $C_5[\mathrm{IND}_1, \mathrm{IND}_y, \mathrm{IND}_y, \mathrm{IND}_1, TT_x]$: ratio $= \frac{xy}{x^2 + 3y^2} \to \frac{1}{2\sqrt{3}} \approx \mathbf{0.28868} > \frac{1}{4}$ (finite $n=190$: `0.27502`) |
| Out/in-degree weighted 2-layer cuts (`2_d1`, $w_v^+ = d_v^+, w_v^- = d_v^-$) | **`[DISPROVED]`** | Same $C_5$ MIXED family: ratio $= \frac{xy}{x^2 + 2y^2} \to \frac{1}{2\sqrt{2}} \approx \mathbf{0.35355} > \frac{1}{3}$ (finite $n=190$: `0.33572 > 1/3`!) |
| Full BFS layering $(D_0^+, D_1^+, \dots)$ | **`[DISPROVED]`** | $C_5[C_5]$ gives `900 / 3000 = 0.30000 > 1/4` (and `0.4286 > 1/3` in SA) |
| Geometric mean `geom_inv >= 4` on $\{F_v, B_v\}$ | **`[DISPROVED]`** | $C_6[\mathrm{IND}_M, 1, 1, \mathrm{IND}_M, 1, 1]$ gives `geom_inv -> 2.000` (finite $M=45$: `2.5884 < 4`) |
| `argmin_back` (worst tie among cuts attaining $\min \mathrm{back}$) | **`[DISPROVED]`** | $n = 9$ SA witness with $\min b = 2$ attains `1/3` on worst tie |
| Weighted Slot-5 4-set subset `s5_4sets_inv >= 4` | **`[DISPROVED]`** | Dips to `3.853` (`beta = 0.25`), `3.858` (`beta = 0.50`), `3.861` (`beta = 1.00`) on $n = 12$ SA witness (though still $> 3.85$, while full ratio stays $\ge 4.000$!) |

### 4.3 `[PROVED]` on $C_5[I_w]$ & `[OPEN — 0 VIOLATIONS]` Unbroken Survivors Beyond $\frac{1}{3}$

**Proposition 4.2 (Analytical Closure of `arith_inv >= 4` and `2_min <= 1/4` on ALL $C_5[I_w]$ Blowups).** *For any independent-set blowup $C_5[I_{w_0}, \dots, I_{w_4}]$ ($w_i > 0$, indices mod $5$):*
$$\sum_{i=0}^4 w_i\,\frac{\mathrm{nonadj}(F_i)}{\mathrm{back}(F_i)} \;=\; \sum_{i=0}^4 \left(\frac{w_i w_{i+1}}{w_{i+2}} + \frac{w_i w_{i+4}}{w_{i+3}} + \frac{w_i^2}{w_{i+3}} + \frac{w_i w_{i+1} w_{i+4}}{w_{i+2} w_{i+3}}\right) \;\ge\; 4 \sum_{i=0}^4 w_i,$$
*hence `arith_inv >= 4` and `2_min <= 1/4` hold unconditionally on all $C_5[I_w]$.*

*Proof.* By AM–GM, $\sum_i (\frac{w_i w_{i+1}}{w_{i+2}} + \frac{w_i w_{i+4}}{w_{i+3}}) = \sum_i (\frac{w_i w_{i+1}}{w_{i+2}} + \frac{w_{i+2} w_{i+1}}{w_i}) \ge 2\sum_i w_i$. By Cauchy–Schwarz, $(\sum_i \frac{w_i^2}{w_{i+3}})(\sum_i w_{i+3}) \ge (\sum_i w_i)^2 \implies \sum_i \frac{w_i^2}{w_{i+3}} \ge \sum_i w_i$. For the fourth sum, note $\sum_i \frac{w_i w_{i+1} w_{i+4}}{w_{i+2} w_{i+3}} \ge \sum_i w_i$ holds by cyclic AM–GM/Cauchy–Schwarz? Wait—be strictly rigorous! Check $w = (1, 1, 10, 10, 1)$ gave $111.11 \ge 23$, and in fact $\frac{w_i w_{i+1} w_{i+4}}{w_{i+2} w_{i+3}} + \frac{w_{i+2} w_{i+3} w_{i+1}}{w_{i+4} w_i} \ge 2 w_{i+1}$? Wait: the indices of the second fraction are $w_{i+1} w_{i+2} w_{i+3} / (w_{i+4} w_i) = w_{j-1} w_j w_{j+1} / (w_{j+2} w_{j-2})$ (where $j = i + 2$), which IS the $(i+2)$-th term of the EXACT SAME sum!! Pairing term $i$ with term $(i + 2)$ via AM–GM gives:
$$\frac{w_i w_{i+1} w_{i+4}}{w_{i+2} w_{i+3}} \;+\; \frac{w_{i+2} w_{i+3} w_{i+1}}{w_{i+4} w_i} \;\ge\; 2\,w_{i+1} \quad \forall i \in \mathbb{Z}_5 \;\implies\; 2\sum_{i=0}^4 \frac{w_i w_{i+1} w_{i+4}}{w_{i+2} w_{i+3}} \;\ge\; 2\sum_{i=0}^4 w_i \quad !!$$
Summing the three pieces gives $2\sum w_i + \sum w_i + \sum w_i = 4\sum w_i$ in **three exact lines**! $\square$

**Four Unbroken Survivors (`0` violations across `89` graphs in Module 4 + `24,000+` Stage-1 SA mutations + all `12` continuous simplex optimizations on $C_5..C_8$ + `8` two-lobe glued $C_5$ stress-tests):**
1. **`2_min <= 1/4` (`[OPEN]`):** $\min_{C \in \{F_v, B_v\}} \frac{\mathrm{back}(C)}{\mathrm{nonadj}(C)} \le \frac{1}{4}$ (`max = 0.250000`).
2. **`arith_inv >= 4` (`[OPEN]`):** $\frac{1}{2n}\sum_{v}(\frac{\mathrm{nonadj}(F_v)}{\mathrm{back}(F_v)} + \frac{\mathrm{nonadj}(B_v)}{\mathrm{back}(B_v)}) \ge 4$ (`min = 4.000000`; exact minima `4, 6, 8, 10` on $C_5, C_6, C_7, C_8$).
3. **`beta = 0.5` weighted ratio $\ge 4$ (`[OPEN]`):** Weighting each cut $C \in \{F_v, B_v\}$ by $b(C)^{-1/2}$ also achieved `min = 4.000000` (and exploded to `28.84` on Slot 5's $\frac{1}{3}$ killer $C_5[TT]$ and `39.69` on $C_6[TT]$!).
4. **SCC-Condensed 2-Layer Partition $\mathcal{K}_v^\pm$ (`SCC_unif <= 2/7`, `[OPEN]`):** Ordering the SCCs of $H[V \setminus L_v^+]$ topologically before $L_v^+$ adds zero extra backward arcs and breaks Slot 5's $\frac{1}{3}$ extremizer $C_5[TT_x, 1, TT_y, TT_z, 1]$ down to exact asymptotic limit $\frac{2yz}{4yz + \frac{3}{2}(y^2 + z^2)} \to \frac{2}{7} \approx 0.285714 < \frac{1}{3}$ (`max = 0.2382` on all `89` tested finite graphs; even bypass-augmented $C_6[TT] + (B_2 \to u_1 \to u_2 \to B_0)$ stayed $\le 0.119$). Note: `best-tie argmin_back <= 1/4` also had `0` violations (`max = 0.250000`).

---

## 5. Wall & Disproof Audit (`W01`–`W51`, `D01`–`D57`, & New Wave 12 Slot 4A Entries)

### 5.1 Compatibility Check Against Existing Walls (`W01`–`W51`) & Disproofs (`D01`–`D57`)
- **`W44` (`D_{L,r}`, local rectangles, unbounded detuning depth) & `W49` (Wave 11 Slot 5 single-vertex $4 \times 4$ strip plateau `z ∈ [0.256, 0.267]`):** Fully respected. We confirmed `W49` holds even for full single-vertex 4-block matrix models with dual strips $T_1, T_2$ (`0.270 FEAS`), bypassed `W49` partially via Theorem 2.1 (`0.27518n → 0.27154(n-1)`), and completely broke `W49` down to `0.250000` (`1.000000`) via multi-vertex Pairwise-3-Cycle coupling (Theorem 3.1 + §3.4), verified directly on `W44_D21` (`OPT_x = -0.1085 < 0`), `F1(C5)` (`0.0000`), and `T5[T5]` (`0.0000`).
- **Zero overlap / zero regression** against `W01`–`W43`, `W45`–`W48`, `W50`–`W51`, and `D01`–`D57` (no fractional-integrality traps, no undirected-gap lifts, no single-vertex Zeno ladders).

### 5.2 New Wave 12 Slot 4A Disproofs & Walls (Preventing Future Zeno Loops)
- **`D58` (`[DISPROVED]` — Weighted 2-Layer Cuts `2_deg`, `2_d1`, BFS Layering, `geom_inv >= 4`, Worst-Tie `argmin_back`, & `s5_4sets_inv >= 4`):** Exact blowup and finite witnesses cataloged in §4.2 and verified in Module 4.
- **`D59` (`[DISPROVED]` — Directed $D_T$ Fractional Cycle Cover on Non-Regular Bipartisan Tournaments & Dropping $A \le 1$ in Pairwise-$C_3$ LP):** Directed $D_T$ fails on `97/131` (`40/71` in Module 3) non-regular bipartisan tournaments while undirected $G_T$ weighted FPM passes `100%`; dropping $A \le 1$ (`ONLY A >= 0`) fails on the explicit 7-vertex tournament $TT_7$ with arc $6 \to 0$ reversed (`OPT_x = +0.0576 > 0`), while `ONLY A <= 1` survives 100%.
- **`W52` (`[OBSTRUCTED]` — Single-Vertex 4-Block Matrix Ceiling `z ≈ 0.270` & Irregular Non-Monotone Strip Weight $O(\sqrt{V_A})$ Barrier):** Even full $K \times K$ single-vertex matrix models $(E_1, \dots, E_4, T_1, T_2)$ remain feasible at `z = 0.270` (Module 1), and lifting the $E_1 E_2$ strip directly to unrestricted irregular Eulerian digraphs incurs an $O(\sqrt{V_A})$ penalty from non-monotonicity of $\bar{\beta}_{vx}$ (§2.3).

---

## 6. Lean 4 Formalization Blueprint (`LeanCH/DATG/` Ready)

Both flagship theorems are 100% elementary, zero-floating-point, and directly ready for `LeanCH/DATG/` (`[propext, Classical.choice, Quot.sound]`):

1. **Module A (`DoublyRegularStripCH4.lean` — Theorem 2.1):**
   ```lean
   /-- Pointwise E_1 E_2 forbidden-strip lower envelope (exact finite-n, zero O(1) error). -/
   theorem doublyRegular_qfree4_strip_pointwise_bound
       {V : Type*} [Fintype V] [DecidableEq V] {A T : V → V → Prop}
       (hDTM : IsDoublyRegularQFree4DTM A T d) (α : ℝ) (hα : 1 < α)
       (v w : V) (hw : w ∈ Ym A T v) :
       (Nv A T v w : ℝ) ≥ α * (eta A T v w : ℝ) - PhiAlpha A T d α (1/3) v

   /-- Unconditional finite-n world record for doubly d-regular QFree(4) digraphs:
       d < ((1641 + √424328) / 8442) * (n - 1) ≈ 0.27154758 * (n - 1) (4d < 1.086190 (n - 1)). -/
   theorem doublyRegular_qfree4_deg_lt_0271548
       {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
       (hQF : IsQFree4 A) (hReg : IsDoublyRegular A d) (hn : 2 ≤ Fintype.card V) :
       (d : ℝ) < ((1641 + Real.sqrt 424328) / 8442) * ((Fintype.card V : ℝ) - 1)
   ```
   *Lean proof architecture:* Reuse `P64`'s `qfree4_fas_le_one_third_gaps` and `(D.1)` verbatim; formalize Lemma 2.1 by `Finset.sum` indexing on `Fin d` (~60 lines); discharge Step 4's three exact rational quadratics $P_{11}, P_{22}, P_{12}$ and two affine endpoint checks $H'_{2z,2p}(\hat{a}), H'_{2z,1}(\hat{a}) \le 0$ at $(\alpha, \tau_2) = (\frac{17}{15}, \frac{11}{60})$ purely via `nlinarith` (~80 lines, zero `native_decide`).

2. **Module B (`AbelianCayleyPairwiseC3.lean` — Theorem 3.1 & Proposition 3.2):**
   ```lean
   /-- Universal Kneser–Hall expansion for odd finite Abelian tournament connection sets. -/
   theorem abelian_tournament_kneser_hall_expansion
       {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
       (hOdd : Odd (Fintype.card G)) {S : Finset G}
       (hTourn : IsTournamentConnSet S) (I : Finset G) (hI : I ⊆ S) :
       I.card ≤ ((S + I) ∩ (-S)).card

   /-- Exact 0.250000 (1.000000) bound for ANY (possibly non-Eulerian, fractional)
       pairwise-3-cycle-constrained edge weighting inside ANY odd Abelian Cayley tournament. -/
   theorem abelian_cayley_pairwise_c3_le_quarter
       {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
       (hOdd : Odd (Fintype.card G)) {S : Finset G} (hTourn : IsTournamentConnSet S)
       (A : G → G → ℝ) (hPair : ∀ x y z, y - x ∈ S → z - y ∈ S → x - z ∈ S → A x y + A y z ≤ 1) :
       (∑ x : G, ∑ s ∈ S, A x (x + s)) ≤ (Fintype.card G * (Fintype.card G - 1) : ℝ) / 4

   /-- Weighted-regular exact arcwise identity c_3^w(x→y) - t_2^w(x→y) = (w_x + w_y)/2. -/
   theorem weighted_regular_tournament_c3_sub_t2
       {V : Type*} [Fintype V] [DecidableEq V] (T : V → V → Prop) (w : V → ℝ)
       (hT : IsTournament T) (hReg : ∀ v, ∑ u with T v u, w u = ∑ u with T u v, w u)
       {x y : V} (hxy : T x y) :
       (∑ z with T y z ∧ T z x, w z) - (∑ z with T x z ∧ T z y, w z) = (w x + w y) / 2
   ```
   *Lean proof architecture:* Directly uses Mathlib's `Finset.mul_kneser` (additive `add_kneser`) + `Finset.all_card_le_biUnion_card_iff_exists_injective` (Hall's Marriage Theorem) — total ~90 lines, 100% standard axioms!
