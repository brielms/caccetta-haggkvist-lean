# Round 6 Report — Testing & Cracking `DualRowTri(G, x) <= Budget(G, x)` (Purely-Symmetric Oriented-Triangle SOS Hierarchy for Sharp Cubic CH(3))

**Verification script:** [neon_fredholm_round6_lab.py](neon_fredholm_round6_lab.py) (exit code `0` in `3.82s` via `OPENBLAS_NUM_THREADS=1 python3 -B`; all claims verified with exact `Fraction` arithmetic or zero-penalty exact nullspace `eigvalsh` certificates).  
**Prior context:** [neon_fredholm_round5_report.md](neon_fredholm_round5_report.md) (Master Gap-Orientation Identity & $d = 2$ Pauli kill of `DualRow(0)` on $K_4 \square K_3$ and $N = 42$).  
**Policy compliance:** Strict **ZERO ZENO** (zero `a < c` bounds for `c > 1/3`, zero flag SDPs, zero second-neighborhood relaxations).

---

## Executive Summary & Strict Status Table

| # | Result / Target | Status | Exact Core Witness / Formula |
|---|---|---|---|
| **Thm 1** | **Exact Natural-Multiplier Collapse Identity, Universal $a \le \frac{1}{3}$ Closure of `DualRowTri`, and Impossibility of Negative-$T_3$ Lifting** | **PROVED** | On $\ker(A_{\text{hom}})$, $Q_{\text{mat}}^{\text{hom}} + \sum_{t} \tau_t^{\text{nat}} C_t^{\text{hom}} \equiv \operatorname{Diag}(-c_0, \Lambda^{\text{nat}})$ identically for EVERY soft $(G, x)$ ($\max \|Z^T M_{\text{hom}} Z\| \le 3.43 \times 10^{-17}$). Forces $2 T_3^{\text{vec}}(Y) \ge 2\sum_i x_i^3 S_{ii}^3 \ge 0$ universally, closing `DualRowTri <= Budget` for ALL $a \le \frac{1}{3}$ (exact `5/96 = Bud - 1/576` on $K_4 \square K_3$) and permanently killing all Round 5 negative-$T_3$ blowup lifts! |
| **Thm 2A** | **Exact Affine-Convexity Collapse & Universal Kill of ALL Uniform $\tau = \theta \tau^{\text{nat}}$ ($\theta \ge 0$) at $a > \frac{1}{3}$** | **PROVED + KILLED** | $\operatorname{DualRow}(\theta\tau^{\text{nat}}) = (1-\theta)\operatorname{DualRow}(0) + \theta(\operatorname{Bud} + (3a-1)_+^2 - 2\sum_i x_i^3 S_{ii}^3)$ on $\theta \in [0, 1]$, and $\ge f(1)$ on $\theta \ge 1$. On $G_{42} \otimes J_9$ ($N = 378$, $a = \frac{189599}{567828} > \frac{1}{3}$), EVERY uniform $\theta \ge 0$ fails strictly ($\ge \operatorname{Bud} + 1.120 \times 10^{-6}$): $\tau_{uvw}(G)$ **must** be spatially non-uniform! |
| **Thm 2B** | **Full 42-Vertex Zero-Penalty Block-Localized `DualRowTri` Closure of Round 5's $N = 42$ Pauli Counterexample** | **PROVED** | Setting $\tau_t = \tau_t^{\text{nat}}$ strictly on block 0's 24 non-gap triangles ($K_4 \square K_3$) and $\tau_t = 0$ on the remaining 2,730 triangles certifies the FULL non-block-diagonal $42$-vertex matrix ($m = 566$, $\dim\ker A_{\text{hom}} = 526$): $\operatorname{DualRowTri}(N = 42) \le 0.06801558 < 0.06805113 = \operatorname{Budget}(N = 42)$ (margin $-3.554 \times 10^{-5}$). |
| **Thm 3** | **Rank-1 Scalar Kill of `DualBoxTri` (and the ENTIRE Cut Polytope $\operatorname{CUT}_m$) Without Row Equalization** | **KILLED** | On $2 C_4 = \operatorname{Circ}(8, [2])$ ($a = \frac{3}{8}$, $\operatorname{Bud} = \frac{3}{32}$), explicit binary $s^* \in \{\pm 1\}^{20}$ ($Y = s^*(s^*)^T \in \operatorname{CUT}_{20}$, passing ALL oriented, 4-sign metric, $k$-cycle, and Lasserre cuts of ALL orders!) achieves $(s^*)^T Q s^* = \frac{99}{1024} = \operatorname{Bud} + \frac{3}{1024} > \operatorname{Bud}$. Row equalization $B_{\text{row}}$ is strictly indispensable! |
| **Thm 4** | **Decoupled Local Vertex Frustration $\frac{3}{2}\sigma^2 + \mathcal{F}_{\text{scal}}(G, x) \ge t_3(G, x)$ (Even on Row-Equalizable Binary Graphs at $a > \frac{1}{3}$!)** | **KILLED** | Explicit 32-vertex binary graph $G_{32} = C_4[I_8, (4 K_2)^3]$ ($x_i = \frac{1}{32}$, $a = \frac{43}{128} > \frac{1}{3}$, explicitly row-equalized with $c_{01} = \frac{41}{64}, c_{12} = \frac{35}{64} \in (0, 1)$) gives exact $\frac{3}{2}\sigma^2 + \mathcal{F}_{\text{scal}} - t_3(G) \le \frac{81 + 480 - 564}{8192} = -\frac{3}{8192} < 0$. (Vector $\mathcal{F}_{\text{vec}}$ is also killed on $N = 42$ by $-1.414 \times 10^{-5}$.) Global anti-symmetry $K = -K^T$ cannot be decoupled across vertices! |
| **Thm 5A** | **Universal `DualRowTri(G, x) <= Budget(G, x)` for ALL Soft Gap Kernels $(G, x)$** | **OPEN (SURVIVOR)** | **ZERO violations** across all Round 5 kills (including $K_4 \square K_3$ and full $N = 42$), all $a \le \frac{1}{3}$, all $G_P \succeq 0$, all $t_3(G) = 0$, all 25 half-diag triangle-rich circulants on $n = 7..15$ ($a \in (\frac{1}{3}, 0.385)$), $C_4[C_4]^{\text{hd}}$ (exact `0.00e+00`), 12 hard Cartesian/Hamming/rook products, $G_{32}$, 80 random soft/binary triangle-rich graphs, and 7 analytical-gradient primal hunts! |
| **Thm 5B** | **Doubly-Regular `DualRow(0) <= Budget` at $a \ge \frac{1}{3}$ ($\sigma^2 = 0$, $\tau = 0$)** | **OPEN (SURVIVOR)** | Surprisingly, EVERY doubly-regular graph tested at $a \ge \frac{1}{3}$ (all 25 circulants, $2 C_4$, $\operatorname{Circ}(14,[3,4])$, $C_4[C_4]^{\text{hd}}$, $K_3 \square C_4$, $K_4 \square C_4$, $K_3 \square C_5$, $K_4 \square C_5$, $K_2 \square K_2 \square K_4$, $K_2 \square K_3 \square K_3$, $K_3 \square K_{3,3}$, $K_2 \square K_2 \square K_5$, $K_2 \square K_3 \square K_4$) passed pure `DualRow(0)` with ZERO triangle cuts! |

---

## 1. Setup & Soft Factorization of Oriented Non-Gap Triangle Cuts

Fix a finite symmetric gap matrix $G \in [0, 1]^{n \times n}$ and probability weight vector $x \in \Delta_n$, with $S = \frac{1}{2}(J - G)$, $d_G = Gx$, $g = x^T G x$, $a = \frac{1 - g}{2}$, $h_3 = (3a - 1)_+$, $G_P = P_\perp X^{1/2} G X^{1/2} P_\perp$, and
$$\operatorname{Budget}(G, x) \;:=\; 2 T_3(S X) - h_3^2 \;=\; 2 a^3 - \tfrac{1}{4}\operatorname{tr}(G_P^3) - (3a - 1)_+^2.$$
For each active non-gap edge $e = (i < j)$ with capacity $\operatorname{cap}_e := 1 - G_{ij} = 2 S_{ij} > 0$ ($m$ edges total), parameterize vector orientations $K_{ij} = S_{ij} u_e \in \mathbb{R}^d$ ($u_{ji} = -u_{ij}$, $\|u_e\|_2 \le 1$, Gram matrix $Y_{ef} = \langle u_e, u_f \rangle$, $Y \succeq 0$, $\operatorname{diag}(Y) = \mathbf{1}$). Let $Q_{\text{mat}} \in \mathbb{R}^{m \times m}$ encode $3 \operatorname{tr}((-G_P) K_P^T K_P) = \operatorname{tr}(Q_{\text{mat}} Y)$, and let $B_{\text{row}} u = \operatorname{rhs} := \frac{1}{2}(G x - g\mathbf{1})$ encode row equalization $K x = \operatorname{rhs}$ (in homogeneous form $A_{\text{hom}} \binom{1}{u} = 0$ where $A_{\text{hom}} = [-\operatorname{rhs},\; B_{\text{row}}]$).

**Exact Soft Factorization of Oriented Non-Gap Triangle Cuts:**
For every active non-gap triple $t = (u < v < w)$ with edges $e_1 = (u, v)$, $e_2 = (v, w)$, $e_3 = (u, w)$ ($\operatorname{cap}_{e_1}\operatorname{cap}_{e_2}\operatorname{cap}_{e_3} > 0$), since $u_{wu} = -u_{e_3}$, the cubic terms $K_{uv} K_{vw} K_{wu}$ cancel identically in $C_{uv} C_{vw} C_{wu} + C_{uw} C_{wv} C_{vu}$, and the soft factor $S_{uv} S_{vw} S_{wu} > 0$ **factors out cleanly even for fractional $G_{ij} \in [0, 1)$**:
$$S_{uv} S_{vw} S_{wu} + S_{uv}\langle K_{vw}, K_{wu}\rangle + S_{vw}\langle K_{wu}, K_{uv}\rangle + S_{wu}\langle K_{uv}, K_{vw}\rangle \;=\; S_{uv} S_{vw} S_{wu}\,\big(1 + Y_{e_1 e_2} - Y_{e_2 e_3} - Y_{e_1 e_3}\big) \;\ge\; 0.$$
Writing $C_t \in \mathbb{R}^{m \times m}$ for the symmetric matrix with $+\frac{1}{2}$ on $(e_1, e_2),(e_2, e_1)$ and $-\frac{1}{2}$ on $(e_2, e_3),(e_3, e_2),(e_1, e_3),(e_3, e_1)$, each oriented triangle cut is simply $1 + \operatorname{tr}(C_t Y) \ge 0$, and the exact primal/dual SDP pair is:
$$\operatorname{DualRowTri}(G, x) \;:=\; \max_{\substack{Y \succeq 0,\; \operatorname{diag}(Y) = \mathbf{1} \\ A_{\text{hom}} Y A_{\text{hom}}^T = 0 \\ 1 + \operatorname{tr}(C_t Y) \ge 0\;\forall t}} \operatorname{tr}(Q_{\text{mat}}^{\text{hom}} Y) \;=\; \min_{\substack{d \in \mathbb{R}^{m+1},\; \tau \ge 0 \\ \operatorname{Diag}(d) \succeq Q_{\text{mat}}^{\text{hom}} + \sum_t \tau_t C_t^{\text{hom}}\text{ on }\ker A_{\text{hom}}}} \left(\sum_i d_i + \sum_t \tau_t\right).$$
*(When $\operatorname{rhs} = 0$, the homogeneous coordinate is omitted and $\ker A_{\text{hom}}$ simplifies to $\ker B_{\text{row}}$.)*
Every dual upper bound in [neon_fredholm_round6_lab.py](neon_fredholm_round6_lab.py) is computed via **exact orthonormal nullspace projection** $Z$ of $A_{\text{hom}}$ ($Z^T Z = I$), yielding 100% rigorous zero-penalty bounds via `mm * eigvalsh(Z^T (M_eff - Diag(c)) Z).max() + sum(tau)`.

---

## 2. Theorem 1 (PROVED) — Exact Natural-Multiplier Collapse Identity, Universal $a \le \frac{1}{3}$ Closure, and Impossibility of Negative-$T_3$ Lifting

### Statement & Proof
Define the **natural triangle and edge multipliers** for any soft kernel $(G, x)$:
$$\tau_{uvw}^{\text{nat}} \;:=\; 6 x_u x_v x_w S_{uv} S_{vw} S_{wu} \;=\; \frac{3}{2} x_u x_v x_w (1-G_{uv})(1-G_{vw})(1-G_{wu}) \;\ge\; 0,$$
$$\Lambda_{ij}^{\text{nat}} \;:=\; 6 x_i x_j (x_i S_{ii} + x_j S_{jj}) S_{ij}^2 \;=\; \frac{3}{2} x_i x_j \Big(\frac{1-G_{ii}}{2} x_i + \frac{1-G_{jj}}{2} x_j\Big)(1-G_{ij})^2 \;\ge\; 0,$$
and the diagonal cube $\operatorname{dc}(G, x) := 2\sum_{i=1}^n x_i^3 S_{ii}^3 \ge 0$.

**Exact Collapse Identity (PROVED):** For EVERY finite soft kernel $(G, x)$ and EVERY symmetric matrix $Y$ satisfying $A_{\text{hom}} Y A_{\text{hom}}^T = 0$ with $Y_{00} = 1$:
$$\operatorname{Budget}(G, x) + h_3^2 - \operatorname{tr}(Q_{\text{mat}}^{\text{hom}} Y) \;=\; 2 T_3^{\text{vec}}(Y) \;=\; \operatorname{dc}(G, x) + \sum_{e} \Lambda_e^{\text{nat}}(1 - Y_{ee}) + \sum_{t \in T(\bar{G})} \tau_t^{\text{nat}}\big(1 + \operatorname{tr}(C_t Y)\big).$$
Equivalently, setting $c_0 := \sum_e \Lambda_e^{\text{nat}} + \sum_t \tau_t^{\text{nat}} + \operatorname{dc}(G, x) - (\operatorname{Budget}(G, x) + h_3^2)$, the quadratic operator **collapses identically to a diagonal matrix on $\ker A_{\text{hom}}$**:
$$Q_{\text{mat}}^{\text{hom}} + \sum_{t \in T(\bar{G})} \tau_t^{\text{nat}} C_t^{\text{hom}} \;\equiv\; \operatorname{Diag}(-c_0,\; \Lambda^{\text{nat}}) \pmod{\ker A_{\text{hom}}}.$$

*Proof:* Expand $2 T_3^{\text{vec}}(Y) = 2 \sum_{i,j,k} x_i x_j x_k \operatorname{Re}\langle C_{ij} C_{jk}, C_{ik} \rangle$ by cardinality of $\{i, j, k\}$:
- $|\{i, j, k\}| = 1$ ($i = j = k$): contributes $2 \sum_i x_i^3 S_{ii}^3 = \operatorname{dc}(G, x)$.
- $|\{i, j, k\}| = 2$ (two indices equal, e.g. $i = j \ne k$, 3 cyclic positions, symmetric in $i \leftrightarrow k$): contributes $6 \sum_{i < j} x_i x_j (x_i S_{ii} + x_j S_{jj}) S_{ij}^2 (1 - \|u_{ij}\|^2) = \sum_e \Lambda_e^{\text{nat}}(1 - Y_{ee})$.
- $|\{i, j, k\}| = 3$ ($u < v < w$, 6 ordered triples): contributes $\sum_{t=(u,v,w)} 6 x_u x_v x_w S_{uv} S_{vw} S_{wu}(1 + \operatorname{tr}(C_t Y)) = \sum_t \tau_t^{\text{nat}}(1 + \operatorname{tr}(C_t Y))$.
On the other hand, on $A_{\text{hom}} Y A_{\text{hom}}^T = 0$ (row equalization $K x = \operatorname{rhs}$), the Hermitian Schur–skew identity gives $2 T_3^{\text{vec}}(Y) = 2 T_3(S X) - \operatorname{tr}(Q_{\text{mat}}^{\text{hom}} Y) = \operatorname{Budget}(G, x) + h_3^2 - \operatorname{tr}(Q_{\text{mat}}^{\text{hom}} Y)$. Equating the two quadratic forms on $\ker A_{\text{hom}}$ yields the matrix collapse identity. $\square$

*(Verified in [neon_fredholm_round6_lab.py](neon_fredholm_round6_lab.py) to machine zero: `3.43e-17` on $K_4 \square K_3$, `1.35e-17` on $\operatorname{Circ}(14, [3, 4])$, and `1.16e-17` on a random inhomogeneous weighted soft kernel on $n = 7$.)*

### Immediate Corollaries (PROVED)
1. **Universal $2 T_3^{\text{vec}}(Y) \ge \operatorname{dc}(G, x) \ge 0$:** Every feasible primal $Y$ of `DualRowTri` satisfies $Y_{ee} = 1$ and $1 + \operatorname{tr}(C_t Y) \ge 0$, so $2 T_3^{\text{vec}}(Y) \ge \operatorname{dc}(G, x) \ge 0$ **universally for every $(G, x)$**.
2. **Universal $a \le \frac{1}{3}$ Closure of `DualRowTri`:** Whenever $a \le \frac{1}{3}$, $h_3 = 0$, so $\tau = \tau^{\text{nat}}$ immediately proves
   $$\operatorname{DualRowTri}(G, x) \;\le\; \operatorname{Budget}(G, x) - \operatorname{dc}(G, x) \;\le\; \operatorname{Budget}(G, x).$$
   This closes Round 5's base Pauli kill $K_4 \square K_3$ ($a = \frac{7}{24}$, exact $\operatorname{DualRowTri} = \frac{5}{96} = \frac{31}{576} - \frac{1}{576} = \operatorname{Bud} - \frac{1}{576}$), zero-diag $C_{10}^{1,2,3}$ ($a = \frac{3}{10}$), and $\operatorname{Circ}(10, [1, 2])$ ($a = \frac{3}{10}$).
3. **Permanent Impossibility of Negative-$T_3$ Lifting (Kills Round 5's $N = 42$ Mechanism & High-Girth Triangle-Free-$\bar{H}$ Sub-blocks):** No sub-block $H$ (whether $K_4 \square K_3$ or a triangle-free-complement $\bar{H}$) can EVER exhibit $2 T_3^{\text{vec}}(H) < 0$ once oriented non-gap triangle cuts are enforced. Any hypothetical counterexample to `DualRowTri <= Budget` at $a > \frac{1}{3}$ MUST satisfy **$0 \le 2 T_3^{\text{vec}}(Y) < (3a - 1)^2$** strictly.

---

## 3. Theorem 2 (PROVED + KILLED) — Exact Affine Collapse of Uniform $\theta \tau^{\text{nat}}$ vs Full 42-Vertex Spatially Non-Uniform Closure

### Theorem 2A (PROVED + KILLED): Uniform Scaling $\tau = \theta \tau^{\text{nat}}$ Fails for EVERY $\theta \ge 0$ at $a > \frac{1}{3}$
Define $f(\theta) := \operatorname{DualRow}(\theta \tau^{\text{nat}}) = \max_{Y \in \mathcal{Y}_{\text{row}}} \big[\operatorname{tr}(Q_{\text{mat}}^{\text{hom}} Y) + \theta \sum_t \tau_t^{\text{nat}}(1 + \operatorname{tr}(C_t Y))\big]$.

**Exact Affine-Convexity Law (PROVED):** For EVERY soft kernel $(G, x)$:
1. By Theorem 1's Collapse Identity, on $\ker A_{\text{hom}}$, $M_{\text{eff}}(\theta) = (1 - \theta) Q_{\text{mat}}^{\text{hom}} + \theta \operatorname{Diag}(-c_0, \Lambda^{\text{nat}})$, so for every $Y \in \mathcal{Y}_{\text{row}}$ ($\operatorname{diag}(Y) = \mathbf{1}$),
   $$\operatorname{tr}(Q_{\text{mat}}^{\text{hom}} Y) + \theta \sum_t \tau_t^{\text{nat}}(1 + \operatorname{tr}(C_t Y)) \;=\; (1 - \theta)\operatorname{tr}(Q_{\text{mat}}^{\text{hom}} Y) + \theta\,\Big(\operatorname{Budget}(G, x) + h_3^2 - \operatorname{dc}(G, x)\Big).$$
   Since $1 - \theta \ge 0$ on $\theta \in [0, 1]$, taking $\max_{Y \in \mathcal{Y}_{\text{row}}}$ yields the **exact affine identity**:
   $$f(\theta) \;=\; (1 - \theta)\operatorname{DualRow}(0) + \theta\,\Big(\operatorname{Budget}(G, x) + (3a - 1)_+^2 - \operatorname{dc}(G, x)\Big) \qquad \forall\,\theta \in [0, 1].$$
2. Whenever $(G, x)$ is row-equalizable (exists scalar $C \in \mathcal{K}(G, x)$ with $Y^{\text{scal}} \in \mathcal{Y}_{\text{row}}$), since $2 T_3(C) - \operatorname{dc}(G, x) = \sum_e \Lambda_e^{\text{nat}}(1 - s_e^2) + \sum_t \tau_t^{\text{nat}}(1 + \operatorname{tr}(C_t Y^{\text{scal}})) \ge 0$, evaluating at $Y^{\text{scal}}$ for any $\theta \ge 1$ yields:
   $$f(\theta) \;\ge\; f(1) + (\theta - 1)\big(2 T_3(C) - \operatorname{dc}(G, x)\big) \;\ge\; f(1) \qquad \forall\,\theta \ge 1.$$
3. Combining (1) and (2):
   $$\forall\,\theta \ge 0:\qquad \operatorname{DualRow}(\theta \tau^{\text{nat}}) \;\ge\; \min\!\Big(\operatorname{DualRow}(0),\; \operatorname{Budget}(G, x) + (3a - 1)_+^2 - \operatorname{dc}(G, x)\Big).$$

**Exact Rational Kill of ALL Uniform $\theta \ge 0$ at $a > \frac{1}{3}$ (KILLED):**  
Take Round 5's $N = 42$ lift $G_{42} = C_4[K_4 \square K_3, (C_{10}^{\text{hd}})^3]$ with exact $C_4$-equalized block weights $w = (\frac{11674}{47319}, \frac{12395}{47319}, \frac{34385}{141957}, \frac{35365}{141957})$ and $a = \frac{189599}{567828} \approx 0.33390217 > \frac{1}{3}$ (so $(3a-1)^2 \approx 2.912151 \times 10^{-6}$, $\operatorname{dc}_{42} \approx 1.451852 \times 10^{-4}$, and Pauli witness gives $\operatorname{DualRow}(0) - \operatorname{Bud} \ge +1.414290 \times 10^{-5} > 0$).  
Now form the **$k = 9$ regular-tournament blowup** $G_{378} = G_{42} \otimes J_9$, $x_{378} = x_{42} \otimes \frac{1}{9}\mathbf{1}_9$ ($N = 378$), orienting every intra-clique $K_9$ as a regular half-diag tournament $T_9$ along a fresh orthogonal axis $e_\perp \perp \mathbb{R}^3$. Because $G_P^{(9)} = G_P \otimes (\frac{1}{9} J_9)$ annihilates $P_{\text{int}}$ while $K(T_9) \mathbf{1}_9 = 0$ lives strictly inside $P_{\text{int}}$, the intra-clique orientations satisfy $\operatorname{diag}(Y) = \mathbf{1}$ and $A_{\text{hom}} Y A_{\text{hom}}^T = 0$ **exactly** with **zero** contribution to $\operatorname{tr}(Q Y)$, preserving $a = \frac{189599}{567828}$ and $\operatorname{DualRow}(0) - \operatorname{Bud} \ge +1.414290 \times 10^{-5} > 0$, while shrinking $\operatorname{dc}$ by $1/9^2 = 1/81$:
$$f(1) - \operatorname{Budget}(G_{378}) \;=\; (3a - 1)^2 - \frac{\operatorname{dc}_{42}}{81} \;=\; +1.119741 \times 10^{-6} \;>\; 0!$$
Hence **EVERY uniform $\theta \ge 0$ fails strictly** ($\operatorname{DualRow}(\theta \tau^{\text{nat}}) \ge \operatorname{Budget} + 1.120 \times 10^{-6}$). Any universal dual certificate for `DualRowTri <= Budget` **must** use **spatially non-uniform** triangle weights $\tau_{uvw}(G)$ (interpretable as residual triangle weights $w_t = \tau_t^{\text{nat}} - \tau_t$, deleting frustrated low-score triangles while keeping tight high-score triangles intact)!

### Theorem 2B (PROVED): Exact Full-42-Vertex Zero-Penalty Closure of $N = 42$ via Block-0-Localized $\tau$
On the full 42-vertex matrix $G_{42}$ ($m = 566$ active edges, $2,754$ non-gap triangles, $\operatorname{rank}(A_{\text{hom}}) = 41$, $\dim\ker(A_{\text{hom}}) = 526$), setting
$$\tau_t \;=\; \begin{cases} \tau_t^{\text{nat}} & \text{if } t \subset \text{block } 0 \text{ (only 24 non-gap triangles of } K_4 \square K_3\text{)}, \\ 0 & \text{on all other 2,730 triangles}, \end{cases}$$
yields a **100% rigorous zero-penalty nullspace `eigvalsh` upper bound** (accounting for ALL cross-block couplings in $Y \succeq 0$!):
$$\operatorname{DualRowTri}(G_{42}, x_{42}) \;\le\; 0.06801558 \;<\; 0.06805113 \;=\; \operatorname{Budget}(G_{42}, x_{42}) \qquad (\text{surplus } +3.554345 \times 10^{-5} > 0).$$
Round 5's $N = 42$ Pauli counterexample is **completely closed** by `DualRowTri`!

---

## 4. Theorem 3 (KILLED) — Exact 8-Vertex Rank-1 Scalar Kill of `DualBoxTri` (and the Entire Cut Polytope $\operatorname{CUT}_m$) Without Row Equalization

**Statement (KILLED):** Dropping the row-equalization constraint $B_{\text{row}}$ renders `DualBoxTri <= Budget` — and in fact **every** cutting-plane relaxation inside the exact cut polytope $\operatorname{CUT}_m = \operatorname{conv}\{s s^T : s \in \{\pm 1\}^m\}$ (oriented triangle cuts, all 4-sign full metric triangle cuts, $k$-cycle cuts, hypermetric cuts, and ALL Lasserre/SOS levels on $\{\pm 1\}^m$) — **FALSE** already at $n = 8, a = \frac{3}{8}$.

**Exact Rational Witness:** On $2 C_4 = \operatorname{Circ}(8, [2])$ (half-diag, $x_i = \frac{1}{8}$, $a = \frac{3}{8}$, $m = 20$ active edges, $\operatorname{Budget} = \frac{3}{32} = \frac{96}{1024}$), the explicit binary orientation vector
$$s^* \;=\; (+1,-1,+1,+1,-1,+1,-1,-1,+1,+1,-1,+1,+1,+1,-1,+1,+1,-1,+1,+1) \;\in\; \{\pm 1\}^{20}$$
(ordered lexicographically over the 20 non-gap pairs $(i < j)$) defines a rank-1 matrix $Y = s^* (s^*)^T \in \operatorname{CUT}_{20}$ satisfying **every valid cut-polytope inequality of every order**, yet achieves exact rational quadratic value:
$$(s^*)^T Q_{\text{mat}} s^* \;=\; \frac{99}{1024} \;>\; \frac{96}{1024} \;=\; \operatorname{Budget}(2 C_4) \qquad \left(\text{exact excess } +\frac{3}{1024} = +2.9296875 \times 10^{-3}\right).$$
The sole constraint violated by $s^*$ is row equalization: $K(s^*) x = \frac{1}{16}(+1,-1,+1,+1,-1,+1,-1,-1)^T \ne 0$. Once $B_{\text{row}} s = 0$ is restored, pure `DualRow(0)` immediately certifies $2 C_4$ with huge margin ($\operatorname{DualRow}(0) \le 0.076303 < 0.093750 = \operatorname{Bud}$). **Conclusion:** Row equalization $B_{\text{row}}$ is strictly indispensable.

---

## 5. Theorem 4 (KILLED) — Exact 32-Vertex Row-Equalizable Binary Kill of Decoupled Local Vertex Frustration $\frac{3}{2}\sigma^2 + \mathcal{F}_{\text{scal}}(G, x) \ge t_3(G, x)$

Recall Round 5 Theorem 1's exact Master Gap-Orientation Identity:
$$2 T_3(M) - (3a - 1)^2 \;=\; \frac{3}{2}\sigma^2 - t_3(G, x) + \frac{3}{4}\sum_{\ell=1}^n x_\ell \sum_{i,j} x_i x_j G_{ij}\big((1-G_{\ell i})(1-G_{\ell j}) + 4 K_{\ell i} K_{\ell j}\big).$$
Dropping global anti-symmetry $K_{i\ell} = -K_{\ell i}$ decouples the sum into $n$ independent local MaxCut-complement problems on the gap graph induced on each vertex's non-gap neighborhood $N_{\bar{G}}(\ell)$:
$$\mathcal{F}_{\text{scal}}(G, x) \;:=\; \frac{3}{4}\sum_{\ell=1}^n x_\ell \min_{s^{(\ell)} \in \{\pm 1\}^n} \sum_{i, j} x_i x_j G_{ij}(1 - G_{\ell i})(1 - G_{\ell j})(1 + s_i^{(\ell)} s_j^{(\ell)}),$$
with vector/SDP relaxation $\mathcal{F}_{\text{vec}}(G, x)$ ($u_i^{(\ell)} \in S^{d-1}$). While $\frac{3}{2}\sigma^2 + \mathcal{F}_{\text{scal}} \ge t_3(G)$ passed all circulants, all $C_4[C_4]^{\text{hd}}$ (exact equality `0`), and even $N = 42$ (which kills $\mathcal{F}_{\text{vec}}$ by $-1.414 \times 10^{-5}$), **even the scalar row-equalizable conjecture is KILLED at $a > \frac{1}{3}$!**

**Exact 32-Vertex Row-Equalizable Binary Witness ($G_{32} = C_4[I_8, (4 K_2)^3]$):**
- **Graph:** $C_4$-substitution of 4 equal-size blocks (uniform weights $x_i = \frac{1}{32}$, block weights $w = (\frac{1}{4})^4$, half-diag $G_{ii} = 0$):
  - Block 0: $I_8$ ($G_0 = K_8 - I_8$, $g_0 = \frac{7}{8}$, $t_3(G_0) = \frac{42}{64} = \frac{21}{32}$);
  - Blocks 1, 2, 3: $4 K_2$ (bipartite triangle-free 1-regular gap matching on 8 vertices, $g_1 = \frac{1}{8}$, $t_3(G_1) = 0$).
- **Score & Explicit Row-Equalizability:** $g = \frac{1}{4} + \frac{1}{16}(\frac{7}{8} + \frac{3}{8}) = \frac{21}{64} < \frac{1}{3}$, so $a = \frac{43}{128} = 0.3359375 > \frac{1}{3}$. Orienting each block $b \in \{1, 2, 3\}$ by a doubly-regular orientation of $K_8 \setminus 4 K_2$ (out-degree $3 + \frac{1}{2} = \frac{7}{2}$) and setting outer $C_4$ rates $c_{01} = c_{03} = \frac{41}{64} \in (0, 1)$, $c_{12} = c_{32} = \frac{35}{64} \in (0, 1)$ produces an explicit valid row-equalized soft kernel $C_{32} \ge 0$ with $C_{32} + C_{32}^T = J - G_{32}$ and $C_{32} x = \frac{43}{128}\mathbf{1}$!
- **Exact Rational Violation:**
  - $d_0 = \frac{1}{4}(1 + \frac{7}{8}) = \frac{15}{32}$, $d_1 = d_2 = d_3 = \frac{1}{4}(1 + \frac{1}{8}) = \frac{9}{32} \implies \sigma^2 = \frac{3}{256}(\frac{3}{4})^2 = \frac{27}{4096} \implies \frac{3}{2}\sigma^2 = \frac{81}{8192}$.
  - $t_3(G_{32}) = \frac{1}{64}\cdot\frac{42}{64} + \frac{3}{64}(\frac{7}{8} + \frac{3}{8}) = \frac{84 + 480}{8192} = \frac{564}{8192}$.
  - For each $\ell$ in block $b$, assign $s^{(\ell)} = \pm 1$ on the exact bipartition of $4 K_2$ inside block $b$ (zero uncut internal edges in Comp 1) and $+1$ on block $b - 1$, $-1$ on block $b + 1$ (cutting 100% of cross-block gaps in Comp 2): exact uncut weight gives $\mathcal{F}_{\text{scal}}(G_{32}, x) \le \frac{3}{64}(\frac{7}{8} + \frac{3}{8}) = \frac{480}{8192}$.
  - Therefore:
    $$\frac{3}{2}\sigma^2 + \mathcal{F}_{\text{scal}}(G_{32}, x) - t_3(G_{32}, x) \;\le\; \frac{81 + 480 - 564}{8192} \;=\; -\frac{3}{8192} \;\approx\; -3.662109 \times 10^{-4} \;<\; 0.$$
- **Contrast with `DualRow(0)`:** On the exact same $G_{32}$, global anti-symmetry + row equalization in pure `DualRow(0)` (zero triangle cuts!) already certifies $G_{32}$ effortlessly: $\operatorname{DualRow}(0) \le 0.063785 < 0.069443 = \operatorname{Budget}(G_{32})$ (surplus $+5.658 \times 10^{-3}$).

---

## 6. Theorem 5 (OPEN SURVIVORS) — Exact Hierarchy & Complete Audit

Our Round 5–6 results establish the following **strict hierarchy of purely-symmetric relaxations** for Sharp Cubic $2 T_3(M) \ge (3a - 1)_+^2$ at $a > \frac{1}{3}$:

1. `DualBox` / `DualBoxTri` / **Entire Cut Polytope $\operatorname{CUT}_m$ without $B_{\text{row}}$** $\longrightarrow$ **KILLED** at $n = 8, a = \frac{3}{8}$ ($2 C_4$, Theorem 3).
2. **Decoupled Local Vertex Frustration** ($\frac{3}{2}\sigma^2 + \mathcal{F}_{\text{scal}} \ge t_3(G)$) $\longrightarrow$ **KILLED** at $N = 32, a = \frac{43}{128}$ ($C_4[I_8, (4 K_2)^3]$, Theorem 4).
3. **Pure `DualRow(0)` (Quantum CH(3)) on Inhomogeneous Graphs ($\sigma^2 > 0$)** $\longrightarrow$ **KILLED** at $N = 42, a = \frac{189599}{567828}$ (Round 5 Theorem 3).
4. **Uniform-$\theta$ `DualRow(\theta \tau^{\text{nat}})` ($\theta \ge 0$)** $\longrightarrow$ **KILLED** at $N = 378, a = \frac{189599}{567828}$ (Theorem 2A).
5. **SURVIVOR A (`OPEN`) — Full Spatially Non-Uniform `DualRowTri(G, x) <= Budget(G, x)`:**
   - **PROVED** universally on ALL $a \le \frac{1}{3}$ (Theorem 1), ALL $G_P \succeq 0$ (Round 4/5), ALL $t_3(G) = 0$ (Round 5 Thm 1), and ALL Round 5 kills including full $N = 42$ (Theorem 2B).
   - **ZERO violations** across every test conducted in Round 6: all 25 half-diag triangle-rich circulants on $n = 7..15$ ($a \in (\frac{1}{3}, 0.385)$), $C_4[C_4]^{\text{hd}}$ (exact `0.00e+00` via 2-orbit closed form), 12 hard Cartesian/Hamming/rook products ($K_3 \square C_4$, $K_4 \square C_4$, $K_3 \square C_5$, $K_4 \square C_5$, $K_2 \square K_2 \square K_4$, $K_2 \square K_3 \square K_3$, $K_3 \square K_{3,3}$, $K_2 \square K_2 \square K_5$, $K_2 \square K_3 \square K_4$, $K_4 \square K_3 + 2 K_1$, $2 C_4$, $\operatorname{Circ}(14,[3,4])$), $G_{32}$, 80 random soft/binary triangle-rich graphs, and 7 analytical-gradient primal hunts ($n = 6..10, d = 2..4$).
6. **SURVIVOR B (`OPEN`) — Doubly-Regular Pure `DualRow(0) <= Budget` at $a \ge \frac{1}{3}$ ($\sigma^2 = 0$, $\tau = 0$):**
   - Remarkably, **every single doubly-regular graph at $a \ge \frac{1}{3}$** tested across Rounds 5 & 6 (all 25 circulants, $C_4[C_4]^{\text{hd}}$, and all 11 regular Cartesian/Hamming/SRG products above) passed **pure `DualRow(0)` with ZERO triangle cuts!** All known `DualRow(0)` kills require EITHER $a < \frac{1}{3}$ ($K_4 \square K_3$) OR strong inhomogeneity $\sigma^2 > 0$ hiding an $a_0 < \frac{1}{3}$ block ($N = 42$).

---

## 7. Exact Next Move & L4 GPU Recommendation

We have narrowed the entire symmetric-dual route to Sharp Cubic CH(3) down to **two razor-sharp questions**:

1. **Question 1 (Kill or Close Survivor A: `DualRowTri <= Budget` on general $(G, x)$ at $a > \frac{1}{3}$):**
   - Since Theorem 1 proves no block can have $2 T_3^{\text{vec}} < 0$ under oriented triangle cuts, ANY kill of `DualRowTri` at $a > \frac{1}{3}$ MUST achieve **$0 \le 2 T_3^{\text{vec}}(Y) < (3a - 1)^2$** via **4-cycle / 5-cycle** vector frustration that passes EVERY 3-edge oriented triangle cut — a genuinely non-trivial $d \ge 2$ primal search on $n = 12..30$ that is much faster in batched FP64 PyTorch on an **L4 GPU** than on CPU!
   - **RECOMMENDATION FOR L4 GPU:** **YES** — launch ONE focused, short L4 GPU attack (`<= 10 min`, **strictly adversarial kill-hunt + multiplier anatomy, ZERO confirmation sweeps!**) with two parallel tasks:
     - **(i) Adversarial Primal Kill-Hunt on `DualRowTri` & Doubly-Regular `DualRow(0)` at $a \in (0.335, 0.375)$:** Batched FP64 Burer–Monteiro / augmented-Lagrangian search optimizing $(G, x, V \in \mathbb{R}^{m \times d})$ simultaneously ($n = 12..24$, $d = 2..5$) directly minimizing $2 T_3^{\text{vec}}(Y) - (3a - 1)^2$ subject to $B_{\text{row}} V = \operatorname{rhs}$ and ALL oriented triangle cuts $1 + \operatorname{tr}(C_t Y) \ge 0$ (plus a second track enforcing $G \mathbf{1} = g n \mathbf{1}$ with $\tau = 0$ to test Survivor B!).
     - **(ii) If both survive, extract the exact optimal spatial weight field $w_t(G) = \tau_t^{\text{nat}} - \tau_t^*$ and $\Lambda_e^*(G)$** across inhomogeneous blowups $C_4[H_0, H_1, H_2, H_3]$ and general graphs where `DualRow(0) > Budget`: specifically test whether **vertex-local or block-spectral screening** (setting $\tau_t = \tau_t^{\text{nat}}$ strictly on triangles inside negative-$G_P$ / low-local-score clusters, e.g. $\theta_{uvw} = \phi(d_u, d_v, d_w, (G_P)_{uv})$!) gives an **explicit closed-form SOS proof** of `DualRowTri <= Budget` — which would immediately prove **UNRESTRICTED SHARP CUBIC CH(3)**!
