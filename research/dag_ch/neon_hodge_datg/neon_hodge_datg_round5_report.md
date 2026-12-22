# DATG Round 5 Report: 1-Line Dense-Core SOS Unification, Exact Symbolic Proof of Irregular $a \ge \frac{3}{8}$, Quantitative Eclipse-Complement Dichotomy, and Acyclic Conjecture-S Closure

**Verification Script:** [neon_hodge_datg_round5_lab.py](research/dag_ch/neon_hodge_datg/neon_hodge_datg_round5_lab.py) (`EXIT=0`, 4 sections, all identities exact to `2.78e-17`–`3.33e-16` plus exact SymPy symbolic verification).

---

## Executive Summary

Round 5 achieved four decisive advances toward closing the Coffee-Drop Sharp Cubic Theorem (`2 tr((CX)^3) >= (3a - 1)^2` for all $a \ge \frac{1}{3}$):

1. **Theorem 27 (`PROVED` — Exact 1-Line Dense-Core SOS Identity & Unified Pure-Algebraic Dual `SOS + LinkTri + Frustrated-6-Cycle`):** Stress-testing Round 4's Theorem 24 on Neon #2's `18v 6-reg huge eclipse (R=K7)` ($g = \frac{1}{3}$) immediately exposed why pure triangle packing (`LinkTri`) dipped to `-1/972 = -0.001029` with zero 6-cycle gain: $K_3$-packing consumes 100% of the clique $R = K_7$ while capturing only $\frac{2}{3}$ of its energy, throwing away the remaining $\frac{1}{3}$ of clique uncut energy! We proved the **1-line exact Sum-of-Squares identity** for every subset $S \subseteq W_z$ and $\alpha \ge \max_{i \ne j \in S} G_{ij}$:
   $$\sum_{i, j \in S} w_i w_j G_{ij}(1 + u_i u_j) \;\ge\; 2\,e_z(S) - \alpha\,M_S^2 \;=\; \left(2 - \frac{1}{\rho_S}\right) e_z(S) \qquad \left(\rho_S := \frac{e_z(S)}{\alpha M_S^2}\right),$$
   which strictly beats `LinkTri`'s $\frac{2}{3}$ whenever $\rho_S > \frac{3}{4}$ (exact tie at $\rho = \frac{3}{4}$ on $K_4$ / `C16`!) with **ZERO eigenvalues and ZERO SDP**. Combining Dense-Core SOS + `LinkTri` + Frustrated-6-Cycle Packing produces a single 100% pure-algebraic dual that crushes **every** regular eclipse obstruction ever tested (`18v 6-reg (R=K7)`: `-1/972` $\to$ **`+23/2592 = +0.008873`**, `Cont Max Eclipse g=1/3`: `-0.001924` $\to$ **`+0.011723`**, `Twin C6-book`: **`+0.007503`**, `Reg C6-book`: **`+0.019316`**, `24v 8-reg`: **`+0.007310`**), hits **exact `0.000000`** on `C16`, `C28`, `C4[C7]`, `C4[C9]`, and passes **`240/240`** Sinkhorn exact-regular weighted graphs (`worst = +0.016286`) plus **`164/164`** random/high-$Z$ $k$-regular graphs!
2. **Theorem 28 (`PROVED` — Exact 4-Line Symbolic Proof of Irregular $a \ge \frac{3}{8}$ / $g \le \frac{1}{4}$ Closure):** We completely closed Round 4's irregular $g \le \frac{1}{4}$ gap with an explicit, 100% elementary, SymPy-verified 4-line proof of the universal symmetric-graph inequality
   $$3\sigma^2 \;\ge\; \sum_{i, j} x_i x_j G_{ij}\!\left(\frac{3}{2}(d_i + d_j) - 1\right)_+ \qquad \forall\; 0 \le G = G^T \le J,\;\; g \le \frac{1}{4},\;\; \max_i d_i \le \frac{1 + g}{2},$$
   using the exact 3-parameter rational dual $\alpha(d) = \frac{6}{5}(d - \frac{3}{8})_+$ and $\psi(u) = -\frac{3}{2} u \cdot \mathbf{1}_{u \le 0} + \frac{5}{2} u \cdot \mathbf{1}_{u > 0}$ ($u = d - g$). Every single degree region reduces to a 1-line quadratic factorization — closing **ALL feasible irregular balanced-triangle graphs for ALL $a \ge \frac{3}{8}$ ($g \le \frac{1}{4}$)** unconditionally and ready for direct Lean 4 formalization!
3. **Theorem 29 (`PROVED` — Exact Quantitative Regular Eclipse-Complement Degree Conservation & Dichotomy):** For any regular graph ($d_i \equiv g \in (\frac{1}{4}, \frac{1}{3}]$) with eclipsed heavy block $A$ (mass $a_0$), common gap-set $S$ (mass $q$), eclipse set $E$ (mass $e$), and remainder $R = V \setminus (A \cup S \cup E)$, exact degree conservation forces
   $$e_G(R, R) \;\ge\; g(1 - 2q) - 2 e(g - q) - a_0(2g - q).$$
   At $g = \frac{1}{3}, q \to \frac{1}{3}, a_0 \to 0$, the $2ge$ terms cancel identically to give $e_G(R, R) \ge \frac{1}{9}$, forcing $\rho(R) \ge \frac{1}{(2 - 3e)^2} > \frac{3}{4}$ whenever $e > \frac{2 - 2/\sqrt{3}}{3} \approx 0.281766$ — proving mathematically why Dense-Core SOS fires automatically whenever an eclipse grows large enough to choke off residual 6-cycles!
4. **Theorem 30 (`PROVED` — Exact Acyclic Closure of Conjecture S on $a \in [2 - \sqrt{3}, \frac{1}{2}]$ & Irregular $\Phi_{\text{sym}}$ Lift):** For every $2a$-regular graph $W$ ($a \in [2 - \sqrt{3}, \frac{1}{2}] \approx [0.2679, 0.5]$) and every acyclic orientation $C$ of $W$ ($T_3(C) = 0$), $3\operatorname{Var}(s^+) \ge 2a^3 = (3a - 1)^2 + (1 - 2a)(3 - (2 - a)^2) \ge (3a - 1)^2$. Furthermore, Theorem 27 $+ \frac{3}{4}\sigma^2$ gives a pure-algebraic lower bound on Neon #2's symmetrized degree-free functional $\Phi_{\text{sym}} = \frac{9}{4}\sigma^2 + \frac{3}{2}(S_{\text{in}} + S_{\text{out}}) - Z$ (lifting Corollary 23B's 16-v binary irregular graph from `-0.003385` to exact **`+0.001172 = 2 T_3(C)`**).

---

## Section 1: Exact 1-Line Dense-Core SOS Identity & Theorem 27

### Lemma 27A (`PROVED` — Exact 1-Line Dense-Core Sum-of-Squares Identity)
Let $S \subseteq W_z$ be any subset inside vertex $z$'s link with vertex weights $w_i := x_i W_{zi} \ge 0$, total mass $M_S := \sum_{i \in S} w_i$, symmetric edge weights $0 \le G_{ij} \le \alpha$ ($i \ne j \in S$, $G_{ii} = 0$), and $e_z(S) := \sum_{i, j \in S} w_i w_j G_{ij}$. Then for **every** $u \in [-1, 1]^S$:
$$\sum_{i, j \in S} w_i w_j G_{ij}\big(1 + u_i u_j\big) \;=\; 2\,e_z(S) - \alpha M_S^2 \;+\; \alpha\!\left(\sum_{i \in S} w_i u_i\right)^2 \;+\; \sum_{i \ne j \in S} w_i w_j(\alpha - G_{ij})(1 - u_i u_j) \;+\; \alpha\sum_{i \in S} w_i^2(1 - u_i^2) \;\ge\; 2\,e_z(S) - \alpha M_S^2. \tag{27.1}$$

**Proof (2 lines).** Write $L_S := \sum_{i \in S} w_i^2$. Expanding the three nonnegative remainder terms on the right-hand side gives:
- $\alpha(\sum_i w_i u_i)^2 = \alpha\sum_i w_i^2 u_i^2 + \alpha\sum_{i \ne j} w_i w_j u_i u_j$,
- $\sum_{i \ne j} w_i w_j(\alpha - G_{ij})(1 - u_i u_j) = \alpha(M_S^2 - L_S) - e_z(S) - \alpha\sum_{i \ne j} w_i w_j u_i u_j + \sum_{i \ne j} w_i w_j G_{ij} u_i u_j$,
- $\alpha\sum_i w_i^2(1 - u_i^2) = \alpha L_S - \alpha\sum_i w_i^2 u_i^2$.
Summing all terms cancels $\alpha M_S^2$, $\alpha L_S$, $\alpha\sum w_i^2 u_i^2$, and $\alpha\sum_{i \ne j} w_i w_j u_i u_j$ identically, leaving $e_z(S) + \sum_{i \ne j} w_i w_j G_{ij} u_i u_j$. *(Verified to `max err = 3.33e-16` in Section 1a of the lab.)* $\blacksquare$

**Why $\rho_S = \frac{3}{4}$ Is the Exact Critical Threshold:** Defining normalized internal density $\rho_S := \frac{e_z(S)}{\alpha M_S^2} \in (0, 1)$, Lemma 27A yields $(2 - \frac{1}{\rho_S}) e_z(S)$, which strictly exceeds `LinkTri`'s $\frac{2}{3} e_z(S)$ whenever $\rho_S > \frac{3}{4}$ (exact tie at $\rho = \frac{3}{4}$ on $K_4$ and `C16 = C4[C4]`, rising to $\frac{5}{6}$ on $K_7$ and $100\%$ on continuum cliques $K_\infty$!).

### Theorem 27 (`PROVED` — Unified Pure-Algebraic Dual: Dense-Core SOS + `LinkTri` + Frustrated-6-Cycle)
Inside each vertex link $z$ (retaining $W_{zz} = 1, u_{zz} = 0$ by Theorem 25), let $S_1, \dots, S_r \subseteq W_z$ be any disjoint subsets with $\alpha_t := \max_{i \ne j \in S_t} G_{ij}$, let $G^{(z)}_{\text{rem}} := G - \sum_{t=1}^r G|_{S_t \times S_t} \ge 0$ (retaining all cross-edges outside each $S_t \times S_t$), and let $\phi^{(z)} \le G^{(z)}_{\text{rem}}$ be any link-local triangle packing with residual $R^{(z)} := G^{(z)}_{\text{rem}} - \phi^{(z)} \ge 0$. Selecting $S_t$ only from candidate closed neighborhoods $N_z[v]$ and link components when doing so strictly increases the link score $\sum_t (2 e_z(S_t) - \alpha_t M_{S_t}^2) + \frac{2}{3} e_z(\phi^{(z)})$ guarantees a lower bound pointwise $\ge$ Theorem 21 on every link $z$, and combining with Theorem 24's active-triangle frustrated-6-cycle packing on $R^{(z)}$ yields (with **zero** eigenvalues, **zero** SDP, **zero** $Cx = a\mathbf{1}$):
$$\frac{3}{2}\sigma^2 + \frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) - Z \;\ge\; \frac{3}{2}\sigma^2 + \frac{3}{4}\mathbb{E}_z\!\left[\sum_{t=1}^r \big(2 e_z(S_t) - \alpha_t M_{S_t}^2\big) + \frac{2}{3} e_z(\phi^{(z)})\right] + \frac{3}{2}\sum_{a < b < c} x_a x_b x_c\,\min\!\big(K(a;b,c), K(b;c,a), K(c;a,b)\big) - Z. \tag{27.2}$$

**Verified Performance Across All Extreme Regular Eclipse & Renormalization Benchmarks (Section 1b–c of `neon_hodge_datg_round5_lab.py`):**

| Benchmark Graph ($g \in (1/4, 1/3]$) | Thm 21 Base | SOS Contribution | Thm 27 Base | +6-Cycle Packing | **Total Pure-Algebraic Thm 27** |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `18v 6-reg huge eclipse (R=K7)` | `-0.001029` | `+0.04951` | `+0.008873` | `+0.000000` | **`+0.008873`** (`= +23/2592`) |
| `18v 6-reg eclipse (E-R, K7-2e)` | `+0.001132` | `+0.03459` | `+0.007330` | `+0.000000` | **`+0.007330`** |
| `18v 6-reg eclipse (\|E\|=3, R=K8-C8)` | `+0.003772` | `+0.00000` | `+0.003772` | `+0.003076` | **`+0.006848`** |
| `24v 8-reg eclipse (\|E\|=5, R=K10-C10)` | `+0.005136` | `+0.00000` | `+0.005136` | `+0.002174` | **`+0.007310`** |
| `Cont Max Eclipse g=1/3, eps=.04` | `-0.001924` | `+0.05264` | `+0.011723` | `+0.000000` | **`+0.011723`** |
| `Cont Max Eclipse g=.31, eps=.02` | `+0.006960` | `+0.04650` | `+0.016260` | `+0.000000` | **`+0.016260`** |
| `Twin C6-book (18v 6-reg, 2 switches)` | `+0.002058` | `+0.00000` | `+0.002058` | `+0.005445` | **`+0.007503`** |
| `Reg C6-book (g=1/3, eps=.02)` | `-0.000132` | `+0.00000` | `-0.000132` | `+0.019448` | **`+0.019316`** |
| `C12^{1,5}-book (2 eclipses)` | `+0.000724` | `+0.00000` | `+0.000724` | `+0.012247` | **`+0.012972`** |
| `C16`, `C28`, `C4[C7]`, `C4[C9]` ($D = 0$!) | `0.000000` | `0.00000` | `0.000000` | `0.000000` | **`0.000000`** *(exact zero!)* |
| `240/240` Sinkhorn Exact-Regular Weighted | — | — | — | — | **`worst = +0.016286` (100%)** |

*(Additional discovery stress tests: `164/164` random & high-$Z$ edge-switched $k$-regular graphs passed with `worst = +0.004919`; all 15 adversarial `Eclipse + K3/K4/K5/K6` regular graphs passed with `+0.0066`–`+0.0291`; adversarial edge-switching minimizing Thm 27 directly gave `min = +0.002405`.)*

---

## Section 2: Exact 4-Line Symbolic Proof of Irregular $a \ge \frac{3}{8}$ ($g \le \frac{1}{4}$) Closure (Theorem 28)

### Theorem 28 (`PROVED` — Universal Symmetric-Graph Variance Inequality for $g \le \frac{1}{4}$)
For every probability vector $x \in \Delta_n$ and every symmetric matrix $0 \le G = G^T \le J$ ($G_{ii} = 0$) with $d = Gx$, $g = x^T d \le \frac{1}{4}$, $\sigma^2 = \sum_i x_i(d_i - g)^2$, and $\max_i d_i \le \frac{1 + g}{2}$ (automatic whenever any feasible orientation $Cx = a\mathbf{1}$ exists by Theorem 26(1)):
$$3\sigma^2 \;\ge\; \sum_{i, j} x_i x_j G_{ij}\!\left(\frac{3}{2}(d_i + d_j) - 1\right)_+. \tag{28.1}$$

**Proof (Complete & 100% Symbolic — Zero Numerics!).** Set $u_i := d_i - g$ (so $\sum_i x_i u_i = 0$) and $M(d_1, d_2) := (\frac{3}{2}(d_1 + d_2) - 1)_+$. Define the two elementary piecewise-linear functions on $[0, \frac{1 + g}{2}]$:
$$\alpha(d) \;:=\; \frac{6}{5}\!\left(d - \frac{3}{8}\right)_+, \qquad \psi(u) \;:=\; \begin{cases} -\frac{3}{2} u & \text{if } u \le 0, \\ \frac{5}{2} u & \text{if } u > 0. \end{cases} \tag{28.2}$$
For any $d_1, d_2 \in [0, \frac{1 + g}{2}]$, define
$$Q_0(d_1, d_2) \;:=\; \frac{3}{2}(u_1^2 + u_2^2) + u_2 \psi(u_1) + u_1 \psi(u_2) - d_1 \alpha(d_1) - d_2 \alpha(d_2), \qquad Q_1(d_1, d_2) \;:=\; Q_0(d_1, d_2) + \alpha(d_1) + \alpha(d_2) - M(d_1, d_2).$$
Because $\sum_j x_j G_{ij} = d_i$ and $\sum_{i, j} x_i x_j [u_j \psi(u_i) + u_i \psi(u_j)] = 2(\sum_i x_i \psi(u_i))(\sum_j x_j u_j) \equiv 0$, summing the identity $(1 - G_{ij}) Q_0(d_i, d_j) + G_{ij} Q_1(d_i, d_j) = Q_0(d_i, d_j) + G_{ij}(\alpha(d_i) + \alpha(d_j) - M(d_i, d_j))$ over $(i, j)$ with weight $x_i x_j$ cancels $\pm 2\sum_i x_i d_i \alpha(d_i)$ identically and yields
$$3\sigma^2 - \sum_{i, j} x_i x_j G_{ij} M(d_i, d_j) \;=\; \sum_{i, j} x_i x_j \Big[(1 - G_{ij})\,Q_0(d_i, d_j) + G_{ij}\,Q_1(d_i, d_j)\Big]. \tag{28.3}$$
Since $G_{ij} \in [0, 1]$, it suffices to verify $Q_0 \ge 0$ and $Q_1 \ge 0$ on all 6 symmetric pairs of intervals $I_0 = [0, g]$, $I_1 = [g, \frac{3}{8}]$, $I_2 = [\frac{3}{8}, \frac{1+g}{2}]$ ($d_1 \ge d_2$ WLOG; whenever $M = 0$, $Q_1 = Q_0 + \alpha(d_1) + \alpha(d_2) \ge Q_0$ is automatic!):

1. **$(I_0, I_0)$:** $Q_0 = Q_1 = \frac{3}{2}(d_1 - d_2)^2 \ge 0$.
2. **$(I_1, I_0)$:** $d_1 + d_2 \le \frac{3}{8} + \frac{1}{4} = \frac{5}{8} < \frac{2}{3}$ ($M = 0$), so $Q_0 = Q_1 = \frac{1}{2}(u_1 + u_2)^2 + u_1^2 + u_2^2 \ge 0$.
3. **$(I_1, I_1)$:** $Q_0 = \frac{3}{2}(u_1^2 + u_2^2) + 5 u_1 u_2 \ge 0$. When $s := d_1 + d_2 \in [\frac{2}{3}, \frac{3}{4}]$ ($\delta := d_1 - d_2$), $Q_1 = 2(s - 2g)^2 - \frac{1}{2}\delta^2 - \frac{3}{2} s + 1$ has $\partial_g Q_1 = -8(s - 2g) < 0$ (minimal at $g = \frac{1}{4}$) and is minimal at maximal $|\delta| = \frac{3}{4} - s$, where $Q_1 = \frac{(3 - 4s)(13 - 12s)}{32} \ge 0$.
4. **$(I_2, I_0)$:**
   - For $Q_0 = \frac{3}{2}(u_1^2 + u_2^2) + u_1 u_2 - \frac{6}{5} d_1(d_1 - \frac{3}{8})$, minimizing over $u_2 \le 0$ at $u_2 = -\frac{1}{3} u_1$ gives $\frac{4}{3}(d_1 - g)^2 - \frac{6}{5} d_1(d_1 - \frac{3}{8}) \ge \frac{4}{3}(d_1 - \frac{1}{4})^2 - \frac{6}{5} d_1(d_1 - \frac{3}{8}) = \frac{(1 - d_1)(5 - 8 d_1)}{60} \ge 0$ for all $d_1 \in [\frac{3}{8}, \frac{5}{8}]$.
   - For $Q_1$ with $d_1 + d_2 \ge \frac{2}{3}$: $\partial_g Q_1 = -4(d_1 + d_2 - 2g) < 0$ (minimal at $g = \frac{1}{4}$), and $Q_1$ is strictly convex in $u_2 \le 0$ with unconstrained minimum at $u_2^* = \frac{1}{2} - \frac{1}{3} u_1 > 0$, hence minimal at boundary $u_2 = 0$ ($d_2 = \frac{1}{4}$), where $Q_1 = \frac{48(d_1 - 1)^2 - 5}{160} \ge \frac{7}{640} > 0$.
5. **$(I_2, I_1)$:**
   - For $Q_0$: dropping $5 u_1 u_2 \ge 0$ and $\frac{3}{2} u_2^2 \ge 0$ leaves $\frac{3}{2}(d_1 - g)^2 - \frac{6}{5} d_1(d_1 - \frac{3}{8}) \ge \frac{3((4 d_1 - 2)^2 + 1)}{160} > 0$.
   - For $Q_1$ ($M > 0$): $\partial_g Q_1 = -8(u_1 + u_2) \le 0$ (minimal at $g = \frac{1}{4}$), and $Q_1$ is strictly convex in $d_2 \in [\frac{1}{4}, \frac{3}{8}]$ with unconstrained minimum $d_2^* = \frac{7}{6} - \frac{5}{3} d_1$:
     - on $d_1 \le \frac{19}{40}$ ($d_2^* \ge \frac{3}{8}$), boundary $d_2 = \frac{3}{8}$ gives $Q_1 = \frac{(8 d_1 - 3)(24 d_1 + 11)}{640} \ge 0$;
     - on $d_1 \ge \frac{11}{20}$ ($d_2^* \le \frac{1}{4}$), boundary $d_2 = \frac{1}{4}$ gives $Q_1 = \frac{48(d_1 - 1)^2 - 5}{160} \ge \frac{7}{640} > 0$;
     - on $d_1 \in [\frac{19}{40}, \frac{11}{20}]$, the concave quadratic $Q_1(d_1, d_2^*) = -\frac{464 d_1^2 - 478 d_1 + 119}{120}$ evaluates to $\frac{7}{250} > 0$ and $\frac{59}{2000} > 0$ at the two endpoints, hence $> 0$ everywhere on $[\frac{19}{40}, \frac{11}{20}]$.
6. **$(I_2, I_2)$:**
   - For $Q_0$: splits as $[\frac{3}{2} u_1^2 - \frac{6}{5} d_1(d_1 - \frac{3}{8})] + [\frac{3}{2} u_2^2 - \frac{6}{5} d_2(d_2 - \frac{3}{8})] + 5 u_1 u_2 > 0$ by Step 5!
   - For $Q_1$: $\partial_g Q_1 = -8(u_1 + u_2) \le 0$ (minimal at $g = \frac{1}{4}$). Its Hessian $\begin{pmatrix} 3/5 & 5 \\ 5 & 3/5 \end{pmatrix}$ has determinant $-\frac{616}{25} < 0$ (strict saddle, no interior minimum!), so the minimum on $[\frac{3}{8}, \frac{5}{8}]^2$ lies on the boundary edges: $d_2 = \frac{3}{8}$ gives $\frac{(8 d_1 - 3)(24 d_1 + 11)}{640} \ge 0$, and $d_2 = \frac{5}{8}$ gives $\frac{192 d_1^2 + 816 d_1 - 281}{640}$, which is strictly increasing on $d_1 \ge \frac{3}{8}$ with value $\frac{13}{160} > 0$ at $d_1 = \frac{3}{8}$.

*(Every single identity and boundary evaluation above is verified symbolically in exact rational arithmetic in Section 2 of `neon_hodge_datg_round5_lab.py`, and Eq. (28.3) is verified to `2.78e-17` on 200 random feasible irregular $g \le \frac{1}{4}$ graphs.)* $\blacksquare$

### Corollary 28A (`PROVED` — Unconditional Irregular $a \ge \frac{3}{8}$ Closure for All Feasible Balanced-Triangle Graphs)
For every feasible irregular gap matrix $(x, G)$ with $a \ge \frac{3}{8}$ ($g \le \frac{1}{4}$) whose gap triangles satisfy $q_{\max}(T) \le q_{\text{mid}}(T) + q_{\min}(T) - k_4(T)$, Theorem 20 gives $D(C, x) \ge 0$ unconditionally.

**Proof.** On every balanced triangle $T = (1, 2, 3)$, $W_{123} - 2 q_{\max} \ge 1 - d_1 - d_2 - d_3$. Summing against $\tau_{123}$ with $\phi_{ij} = \sum_k x_k \tau_{ijk} \le G_{ij}$ gives $2\cdot\text{Thm 20}(x, G) \ge 3\sigma^2 + \sum_{i, j} x_i x_j \phi_{ij}(1 - \frac{3}{2}(d_i + d_j)) \ge 3\sigma^2 - \sum_{i, j} x_i x_j G_{ij}(\frac{3}{2}(d_i + d_j) - 1)_+ \ge 0$ by Theorem 28! $\blacksquare$

*(Note: Without the feasibility cap $d_i \le \frac{1+g}{2}$, Eq. (28.1) is sharp near $d_{\max} = \frac{3}{4}$ and fails at infeasible $d_{\max} = 0.992$. Meanwhile, full irregular Theorem 20 passed 100% of adversarial unbalanced $(A, S, T)$ books at $g \le \frac{1}{4}$ with `min = +0.000473`.)*

---

## Section 3: Quantitative Regular Eclipse-Complement Dichotomy (Theorem 29)

### Theorem 29 (`PROVED` — Exact Regular Eclipse-Complement Degree Conservation & Automatic Dense-Core Activation)
Let $(x, G)$ be any regular gap matrix ($d_i \equiv g \in (\frac{1}{4}, \frac{1}{3}]$) partitioned into $V = A \cup S \cup E \cup R$, where $A$ (mass $a_0$) is completely gapped to $S$ (mass $q$) and $E$ (mass $e$) is completely gapped to $S$, so $|R| = 1 - a_0 - q - e$. Then the internal gap mass $e_G(R, R) := \sum_{u, v \in R} x_u x_v G_{uv}$ inside $R$ obeys:
$$e_G(R, R) \;\ge\; g(1 - 2q) - 2 e(g - q) - a_0(2g - q). \tag{29.1}$$
In particular, at $g = \frac{1}{3}$ as $q \to \frac{1}{3}$ ($a_0 \to 0$), the $2ge$ terms cancel identically to yield $e_G(R, R) \ge \frac{1}{9}$ independent of $e$, forcing
$$\rho(R) \;=\; \frac{e_G(R, R)}{|R|^2} \;\ge\; \frac{1}{(2 - 3 e)^2} \;>\; \frac{3}{4} \qquad \Longleftrightarrow \qquad e \;>\; \frac{2 - 2/\sqrt{3}}{3} \;\approx\; 0.281766. \tag{29.2}$$

**Proof (3 lines).** Every vertex in $S$ sends at most $g - e$ into $R$ ($e_G(S, R) \le q(g - e)$), and every vertex in $E \cup A$ sends at most $g - q$ into $R$ ($e_G(E \cup A, R) \le (e + a_0)(g - q)$). Subtracting both from $g|R| = g(1 - a_0 - q - e)$ and expanding gives (29.1). Setting $g = q = \frac{1}{3}, a_0 = 0$ gives $e_G(R, R) \ge \frac{1}{9}$ and $|R| = \frac{2}{3} - e$, whence (29.2). *(Verified symbolically in Section 3a of the lab.)* $\blacksquare$

**Exact Rational Ledger on `18v 6-reg huge eclipse (R=K7)` (Section 3b, verified to `< 1e-15`):**
Each of the 3 matching edges $\{0, 1\}, \{7, 8\}, \{9, 10\}$ forms an eclipsed book with $S$ ($|S| = \frac{5}{18}, |R| = \frac{7}{18}$) of exact Theorem 21 shortfall $3\varepsilon^2(|R| - 2q) = 3(\frac{1}{18})^2(-\frac{3}{18}) = -\frac{9}{5832}$, totaling $-\frac{27}{5832}$. Adding $R = K_7$'s Theorem 21 surplus $+\frac{21}{5832}$ gives exact $\text{Thm 21} = -\frac{6}{5832} = -\frac{1}{972} = -0.0010288066$. Lemma 27A (Dense-Core SOS on $R = K_7$) adds $+\frac{3}{4} \cdot \frac{11}{18} \cdot \frac{7}{324} = +\frac{231}{4 \cdot 5832} = +\frac{57.75}{5832}$, lifting the bound to exact **$\text{Thm 27} = +\frac{23}{2592} = +0.0088734568$**!

**Geometric Synthesis of the Regular Dichotomy:**
- When $e > 0.2818$ (maximal eclipse choking off residual 6-cycles, like `18v 6-reg (R=K7)` and `Cont Max Eclipse`), Theorem 29 guarantees $\rho(R) > \frac{3}{4}$, so Dense-Core SOS fires automatically on $R$ with surplus $\to +\frac{1}{54} \approx +0.0185$.
- When $e \le 0.2818$ and $R$ is sparse/bipartite (like `Reg C6-book` and `Twin C6-book`), unpacked residual edges $R^{(z)}$ feed directly into Theorem 24's active-triangle frustrated-6-cycle packing (`+0.0054` to `+0.0194`).
- When $e \le 0.2818$ and $R$ is $K_4$/$K_3$-like (no SOS, no 6-cycles), $S \leftrightarrow R$ edges dilute $q_R \ll g$, giving $R$ massive positive Theorem 21 triangle surplus (`+0.0066` to `+0.0291`).

---

## Section 4: Acyclic Closure of Conjecture S & Irregular $\Phi_{\text{sym}}$ Lift (Theorem 30)

### Theorem 30A (`PROVED` — Exact Acyclic-Orientation Closure of Conjecture S)
Let $W$ be any $2a$-regular symmetric matrix ($0 \le W \le J$, $Wx = 2a\mathbf{1}$, $a \in [2 - \sqrt{3}, \frac{1}{2}] \approx [0.2679, 0.5]$) and let $C$ be any **acyclic** orientation of $W$ ($T_3(C) = 0$; continuum $x_i \to 0$ ordering $t \in [0, 1]$ with $C(t, y) > 0 \implies y > t$). Then
$$3\operatorname{Var}(s^+) \;\ge\; 2 a^3 \;=\; (3a - 1)^2 + (1 - 2a)\big(3 - (2 - a)^2\big) \;\ge\; (3a - 1)^2, \tag{30.1}$$
with exact equality at $a = \frac{1}{2}$ (transitive tournament).

**Proof (3 lines).** Because $C$ is acyclic in order $t \in [0, 1]$, $s^+(t) \le 1 - t$ and $s^-(t) \le t$. Since $s^+(t) + s^-(t) \equiv 2a$, $s^+(t) \ge 2a - t$, so $s^+(t) - a \ge a - t \ge 0$ on $t \in [0, a]$ and $a - s^+(t) \ge t - (1 - a) \ge 0$ on $t \in [1 - a, 1]$. Since $a \le \frac{1}{2}$, $[0, a]$ and $[1 - a, 1]$ are disjoint, whence
$$3\operatorname{Var}(s^+) \;\ge\; 3\int_0^a (a - t)^2\,dt + 3\int_{1 - a}^1 (t - 1 + a)^2\,dt \;=\; 2 a^3.$$
Finally $2 a^3 - (3a - 1)^2 = (1 - 2a)(3 - (2 - a)^2) \ge 0$ for all $a \in [2 - \sqrt{3}, \frac{1}{2}]$. *(Verified symbolically and on 25 random regular acyclic orientations in Section 4a of the lab.)* $\blacksquare$

### Theorem 30B (`PROVED` — Irregular $\Phi_{\text{sym}}$ Lift & Barrier 7)
1. **Irregular $\Phi_{\text{sym}}$ Lift:** By Theorem 23 Eq. (23.2), adding $+\frac{3}{4}\sigma^2$ to Theorem 27 yields a 100% pure-algebraic lower bound on Neon #2's symmetrized degree-free functional $\Phi_{\text{sym}}(C, x) = 2T_3(C) + \frac{3}{4}\sigma^2 + \frac{3}{4}\|Ux\|_x^2 - (3a - 1)^2 = \frac{9}{4}\sigma^2 + \frac{3}{2}(S_{\text{in}} + S_{\text{out}}) - Z$. On Corollary 23B's 16-vertex binary irregular graph ($g = \frac{1}{3}, \sigma^2 = 0.006076$), this lifts Theorem 27 from `-0.003385` directly to exact **`+0.001172 = 2 T_3(C) > 0`** (Section 4b).
2. **`BARRIER 7` (Irregular `RowEqualized` Residual-Only Coupling):** On Corollary 23B's 16-v irregular graph, feasible `RowEqualized` orientations exist (`2 T_3 = +0.064218 > 0`), yet imposing affine divergence $B u = d - g$ ONLY on the unpacked residual $R^{(z)}$ (after `LinkTri` decouples the packed triangles $\phi^{(z)}$) still yields `-0.001107 < 0`. Thus, to close irregular `RowEqualized` graphs on $g \in (\frac{1}{4}, \frac{1}{3}]$ with $3\sigma^2 < Z$, one must either (i) prove a regularization reduction to $\sigma^2 = 0$, or (ii) couple $B u = d - g$ jointly across packed + residual edges (or attack asymmetric $3 S_{\text{out}} + 3\sigma^2 - Z$ directly).

---

## Synthesis: Exact Remaining Target for Unrestricted `CH(3)`

- **Completely Proved (Elementary, Lean-Ready!):**
  - Regular $a \ge \frac{3}{8}$ ($g \le \frac{1}{4}$, Thm 20, 4 lines) and Regular $a = \frac{1}{3}$ degree-free Conjecture S (Cor 23A, 2 lines).
  - Feasible irregular balanced-triangle $a \ge \frac{3}{8}$ ($g \le \frac{1}{4}$, **Thm 28**, 4 lines + 6 exact symbolic quadratics!).
  - All acyclic orientations of $2a$-regular graphs on $a \in [2 - \sqrt{3}, \frac{1}{2}]$ (**Thm 30A**, 3 lines).
  - Exact quantitative eclipse-complement degree conservation & automatic Dense-Core SOS activation for $e > 0.2818$ (**Thm 29**, 3 lines).
- **Primary Open Universal Theorem (`OPEN` / `CONJECTURED-PROMISING`):**
  1. **Universal Nonnegativity of Pure-Algebraic Theorem 27 on Regular $g \in (\frac{1}{4}, \frac{1}{3}]$:** Theorem 27 now has **ZERO** violations across every regular graph ever tested (including every extreme eclipse, `18v 6-reg (R=K7)`, `Twin C6-book`, `Reg C6-book`, `24v 8-reg`, `Cont Max Eclipse`, `404+` random/high-$Z$/Sinkhorn regular graphs, and adversarial switching) while hitting exact `0.000000` on the entire renormalization minimizer family $\vec{C}_4[C_\infty^{4a-1}]$. Formalizing the global charging proof that **Theorem 29's Dense-Core SOS + Theorem 21's triangle surplus + Theorem 24's active-triangle 6-cycle packing** always beats any eclipse shortfall on regular $g \in (\frac{1}{4}, \frac{1}{3}]$ will close unrestricted regular `CH(3)` completely!
  2. **Irregular Closure on $g \in (\frac{1}{4}, \frac{1}{3}],\; 3\sigma^2 < Z$:** Either reduce irregular global minimizers to regular ones (or show $3\sigma^2 \ge Z$ at irregular minimizers) or prove Neon #2's asymmetric $3 S_{\text{out}} + 3\sigma^2 - Z \ge 0$ directly.
