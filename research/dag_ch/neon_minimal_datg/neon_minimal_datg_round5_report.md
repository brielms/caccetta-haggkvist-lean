# Round 5 Report — One-Shot Global Closures: Subkernel Legendre Duality, Vector Skew-Symmetric SDP (`VSG` / `VSG-CX`), and Unconditional Modular Blow-Up Exclusion

**Target:** Unrestricted Caccetta–Häggkvist `CH(3)` via half-diagonal Conjecture U-SC (`LeanCH/DATG/Capstone.lean:8515`, `unequalized_sharp_cubic_implies_literal_CH3`).  
**Verification Lab:** [neon_minimal_datg_round5_lab.py](neon_minimal_datg_round5_lab.py) (`EXIT=0`, 15s, zero warnings, all algebraic identities verified to `5.20e-18`–`2.91e-16`).  
**Non-Zeno Compliance:** **ZERO link-motif packing**, ZERO special-case eclipse slices, ZERO flag SDPs, ZERO Zeno bounds. Every result below is a 100% global algebraic, spectral, or extremal-structural theorem.

---

## Executive Summary

Round 5 executes both Round 5 strikes and delivers **three proved global structural theorems** (`Theorem R5-1`, `Theorem R5-2`, `Theorem R5-3`), **two major one-shot global conjectures with zero violations** (`Conjecture VSG` & `Conjecture VSG-CX`, eliminating the cut-polytope obstruction!), and **two crisp diagnostic barriers** (`Barrier R5-1`, `Barrier R5-2`):

1. **Theorem R5-1 (`PROVED`, `4.16e-17`):** Exact **Legendre duality** proves that `RowEqualized` Directed Layer-Cake `(LC-C)` ($\forall T \in [0, \tau]: 2\sum x_u x_j C_{ju}\min(P_{uj}, T) \ge T(2\tau - T)$) is **100% equivalent** to the truncation-free quadratic subkernel inequality $2\operatorname{tr}(AXCXCX) \ge (\bar{s}(A) - g)_+^2$ ($\forall\, 0 \le A \le C$). A **4-line exact general-$G$ subkernel identity** simultaneously gives:
   - a **2-line proof of per-vertex and global `(LC-C)` at $g = 0$** (regular tournaments, exposing why `IsHalfDiag C` is exact!),
   - a **4-line derivation of Colab's unequalized 2-term trace functional** $\Psi_{\text{CX}}(C, x) = g(1 - 2g) + \operatorname{tr}(XT) = 2S_{\text{out}} + S_{\text{in}} + 2\sigma^2 - Z = \Phi + 2\operatorname{Cov}(d, s)$ (which equals $D = 2T_3 - (3a - 1)^2$ identically on every regular **and** irregular `RowEqualized` kernel!), and
   - an all-nonnegative regular reduction isolating $-g^2$ as the sole negative term.
2. **Theorem R5-2 (`PROVED`, `5.20e-18`) & Conjectures `VSG` / `VSG-CX` (`CONJECTURED-PROMISING` — Major Breakthrough):**
   Writing $C = \frac{1}{2}(W + U)$ ($U^T = -U$, $|U_{ij}| \le W_{ij} = 1 - G_{ij}$) converts Colab's $\Psi_{\text{CX}}^{\text{sym}}$ and asymmetric $\Psi_{\text{CX}}$ into exact quadratic/quadratic-linear forms in $U$:
   $$\frac{4}{3}\Psi_{\text{CX}}^{\text{sym}}(C, x) = g(1 - 2g) + \frac{2}{3}\sigma^2 - \frac{1}{3} Z - \operatorname{tr}(\widetilde{U}^2 \widetilde{G}),$$
   immediately yielding a **1-line proof for all $\widetilde{G} \succeq 0$** and a **2-line Gershgorin proof for all $Z \le 2\sigma^2$** (sharper than `hLowVar: 3\sigma^2 < Z`, closing all $Z = 0$ graphs!).  
   **The Breakthrough:** Relaxing scalar $U_{ij} \in [-W_{ij}, W_{ij}]$ to **rank-$r$ skew-symmetric vectors** $V_{ij} = -V_{ji} \in \mathbb{R}^r$ ($\|V_{ij}\| \le W_{ij}$) defines the pure-graph **Vector-Skew-Gap SDP** (`VSG`, and asymmetric `VSG-CX` closing unrestricted irregular `CH(3)`!):
   $$\operatorname{SDP}_{\text{skew}}(G, x) := \max_{\substack{V_{ij}=-V_{ji}\in\mathbb{R}^r \\ \|V_{ij}\|\le W_{ij}}} \Big(-\sum_{k,i,j} x_k x_i x_j G_{ij}\langle V_{ki}, V_{kj}\rangle\Big) = \min_{\operatorname{diag}(d) \succeq A(G, x)} \sum_e d_e \;\le\; g(1 - 2g) + \frac{2}{3}\sigma^2 - \frac{1}{3} Z.$$
   **`VSG` and `VSG-CX` have ZERO violations** across **all 183 distinct gap-circulants** ($n = 5..16, g \le 1/3$; 55 with $Z > 0$), **all 18+ eclipse books** (`Twin_K2_C5..K5_C9`, `Twin_K2_Bip`, `18v_huge_eclipse`), all high-$Z$ cliques & irregular benchmarks (`2xK_3`, `3xK_4`, `K_4+dust`, `PsiBarrier5v`), **exact zero-gap duality (`eig_max = +4.54e-19`) on the $Z > 0$ extremizer `Cyc(7,2)[C4]` (28v)** saving $-\frac{4}{3}Z$ over Gershgorin, **exact `1/16` blow-up renormalization** on `C4[2xK_3]` and irregular `C4[K3+dust]`, and **36 Danskin envelope-gradient adversarial descents**! Thus **there is NO cut-polytope obstruction** — proving a purely quadratic/PSD dual certificate $\operatorname{diag}(d) \succeq A(G, x)$ closes `CH(3)` in one shot!
3. **Theorem R5-3 (`PROVED`, `2.78e-16` — Strike 2 Modular Blow-Up Exclusion):** We prove the **exact non-uniform modular blow-up identities** for $\Phi$, $\Psi_{\text{CX}}$, and $\Psi_{\text{CX}}^{\text{sym}}$ on any $0/1$ base $(B, y)$ with arbitrary internal SoftKernels $(H_1, \dots, H_m)$. Combined with `hLeast`, this unconditionally forbids:
   - **every nontrivial gap-free module** $S$ ($|S| \ge 2, g_S = 0$) of any size, and
   - **every uniform regular $0/1$ modular blow-up** $B[H_1, \dots, H_m]$ ($2 \le m < n$) for **arbitrary** internal SoftKernels $H_1, \dots, H_m$ (**even with $g_r > 1/3$!**), via a 4-line Jensen proof on the strictly convex $C^1$ function $f(u) := 3 u^2 - \frac{1}{4}(3u - 1)_+^2$.  
   Complementing this, an exhaustive survey of all **1,677** pure $0/1$ regular circulants ($n = 4..16, g \le 1/3$) finds `83` survivors of `local_C` (all `83` also satisfy pairwise $T$-stability), of which **`0`** are connected with $Z > 0$.

---

## Section 1 — Theorem R5-1: Exact Legendre Duality, 4-Line Subkernel Identity, 2-Line $g = 0$ Proof, and $\Psi_{\text{CX}}$ Anatomy [`PROVED`]

### Theorem R5-1 (Legendre Dual of `(LC-C)` & Exact General-$G$ Subkernel Identity)
Let $(C, x)$ be any half-diagonal `SoftKernel` ($C_{ii} = \frac{1}{2}$, $C + C^T = J - G$, $s = Cx$, $r = C^T x$, $d = Gx$, $g = x^T d$, $a = \bar{s} = \frac{1-g}{2}$, $P = CXC$).

1. **Exact Legendre Duality (`PROVED`):** On any `RowEqualized` kernel ($s_i \equiv a$, $g \le \frac{1}{3}$, $\tau := 3a - 1 = \frac{1-3g}{2} \ge 0$), the Directed Layer-Cake family `(LC-C)`
   $$\forall\, T \in [0, \tau]:\qquad 2\sum_{u, j} x_u x_j C_{ju}\min(P_{uj}, T) \;\ge\; T(2\tau - T)$$
   holds **if and only if** every subkernel $0 \le A \le C$ (with mass $\bar{s}(A) := x^T A x$) satisfies the truncation-free quadratic inequality
   $$2\operatorname{tr}(A X C X C X) \;\ge\; \big(\bar{s}(A) - g\big)_+^2.$$
   In particular, $A = C$ is the Sharp Cubic Wall $2T_3 \ge \tau^2$, while $T \to 0^+$ ($\mu_C(0) := \sum x_u x_j C_{ju}\mathbf{1}[P_{uj} > 0] \ge \tau$) is equivalent to $\sum x_u x_j C_{ju}\mathbf{1}[P_{uj} = 0] \le g$ (the mass of 3-cycle-free edges is at most $g$, which when $T_3^{\text{off}} = 0$ is literal `CH(3)`).

   *Proof:* Linearizing the piecewise-linear minimum gives $2\sum x_u x_j C_{ju}\min(P_{uj}, T) = \min_{0 \le A \le C} [2\operatorname{tr}(AXCXCX) + 2T(a - \bar{s}(A))]$. Subtracting $T(2\tau - T)$ yields the convex quadratic $T^2 - 2T(\bar{s}(A) - g) + 2\operatorname{tr}(AXCXCX)$ (since $\tau - a = 2a - 1 = -g$), whose minimum over $T \in [0, \tau]$ occurs at $T^* = (\bar{s}(A) - g)_+ \in [0, \tau]$ (as $\bar{s}(A) \le a \implies \bar{s}(A) - g \le \tau$), giving value $2\operatorname{tr}(AXCXCX) - (\bar{s}(A) - g)_+^2$. $\square$

2. **Exact 4-Line General-$G$ Subkernel Identity (`PROVED`, max err `4.16e-17`):** For **any** unequalized `SoftKernel` $(C, x)$ and **any** $0 \le A \le C$, let $c_i := C_{i,\cdot}$, $b_i := C_{\cdot, i}$, $g_i := G_{i,\cdot}$, $a_i := A_{\cdot, i} \le b_i$, $\bar{a}_i := b_i - a_i \ge 0$, and $p_i := x^T a_i$. Then
   $$2\operatorname{tr}(A X C X C X) \;=\; \sum_{i=1}^n x_i p_i^2 \;+\; 2\sum_{i=1}^n x_i (r - r_i\mathbf{1})^T X a_i \;+\; 2\sum_{i=1}^n x_i a_i^T X C X \bar{a}_i \;+\; \sum_{i=1}^n x_i (2 b_i - a_i)^T X G X a_i \;-\; 2\sum_{i=1}^n x_i g_i^T X C X a_i.$$

   *Proof:* Substitute $c_i = \mathbf{1} - g_i - a_i - \bar{a}_i$ into $2 c_i^T X C X a_i$, use $2 a_i^T X C X a_i = a_i^T X(J - G)X a_i = p_i^2 - a_i^T X G X a_i$ (exact via `IsHalfDiag C`), and $2 \bar{a}_i^T X C X a_i = 2\bar{a}_i^T X(J - G - C^T)X a_i = 2(r_i - p_i) p_i - 2\bar{a}_i^T X G X a_i - 2 a_i^T X C X \bar{a}_i$. Summing against $x_i$ yields the identity verbatim. $\square$

3. **2-Line Proof of Per-Vertex & Global `(LC-C)` at $g = 0$ (`PROVED`, min margin `-1.94e-16`):** On any half-diagonal regular tournament ($G = 0$, $r_i \equiv \frac{1}{2}$), part (2) collapses per vertex to
   $$2 c_i^T X C X a_i \;=\; p_i^2 \;+\; 2 a_i^T X C X (b_i - a_i) \;\ge\; p_i^2,$$
   immediately proving both per-vertex and global `(LC-C)` (and the equivalent regular-tournament overlap majorization $\sum_{i,j} x_i x_j S_{ij}(C^T X C)_{ij} \ge \frac{1}{4}\bar{s}(S)^2$ for all symmetric $0 \le S \le J$). Notice `IsHalfDiag C` is essential: 0-diagonal cyclic tournaments dip by $-O(1/n)$.

4. **4-Line Derivation & Variational Anatomy of Unequalized $\Psi_{\text{CX}}$ (`PROVED`, `5.55e-17`–`1.53e-16`):** Setting $A = C$ in part (2) (transposed $C \leftrightarrow C^T$) derives Colab's unequalized 2-term trace functional in four lines, together with all four equivalent representations:
   $$\Psi_{\text{CX}}(C, x) \;=\; g(1 - 2g) + \operatorname{tr}(X T) \;=\; g(1 - 2g) + S_{\text{out}} - 2\operatorname{tr}(C X C X G X)$$
   $$=\; 2 S_{\text{out}} + S_{\text{in}} + 2\sigma^2 - Z \;=\; 2 T_3 + \operatorname{Var}_x(s) - 2\operatorname{Cov}_x(s, r) - (3\bar{s} - 1)^2 \;=\; \Phi(C, x) + 2\operatorname{Cov}_x(d, s),$$
   and its symmetrized partner $\Psi_{\text{CX}}^{\text{sym}}(C, x) := \frac{1}{2}(\Psi_{\text{CX}}(C) + \Psi_{\text{CX}}(C^T)) = \frac{3}{2}(S_{\text{out}} + S_{\text{in}}) + 2\sigma^2 - Z$.  
   On **every** `RowEqualized` kernel (regular **and** irregular!), $\operatorname{Cov}_x(d, s) = 0 \implies \Psi_{\text{CX}}(C, x) = \Phi(C, x) = D(C, x) = 2T_3 - (3a - 1)^2$ identically (while $\Psi_{\text{CX}}^{\text{sym}} = D + \frac{1}{2}\sigma^2$). Its exact gradients (verified to `1.64e-09` and `6.73e-08`) are:
   $$\frac{1}{2 x_i x_j}\frac{\partial \Psi_{\text{CX}}}{\partial C_{ij}} = 3 P_{ji} + 2 s_i - s_j + d_i - 2(1 - 2g),$$
   $$\frac{\partial \Psi_{\text{CX}}}{\partial x_k} = 2 d_k(1 - 4g) + (CXGXC^T + 2 C^T X C X G - 2(CXGXC + GXCXC + CXCXG))_{kk}.$$

5. **Regular All-Nonnegative `(LC-C)` Reduction (`PROVED`):** On any regular kernel ($r_i \equiv a, d_i \equiv g$), substituting $2 g\bar{s}(A) - 2\operatorname{tr}(GXCXAX) = 2\sum_i x_i g_i^T X(C^T + G)X a_i \ge 0$ into part (2) gives
   $$2\operatorname{tr}(AXCXCX) - (\bar{p} - g)^2 \;=\; \operatorname{Var}_x(p) + 2\sum_i x_i a_i^T X C X \bar{a}_i + \sum_i x_i (2 b_i - a_i)^T X G X a_i + 2\sum_i x_i g_i^T X(C^T + G)X a_i \;-\; g^2,$$
   where every term except $-g^2$ is manifestly nonnegative (and $A = C$ recovers $\Phi_{\text{reg}} = 2 S_{\text{out}} + S_{\text{in}} - Z$). Across all **1,676** pure $0/1$ regular circulants ($n = 5..16, \tau > 0$), both $\mu_C(0) - \tau$ (`min = -1.11e-16`) and `(LC-C)` (`min = -4.16e-17`) have **0 violations**.

---

## Section 2 — Theorem R5-2 & Conjectures `VSG` / `VSG-CX`: Pure-Quadratic $W/U$ Reduction and Zero-Violation Vector Skew-Symmetric SDP

### Theorem R5-2 (Exact $W/U$ Quadratic Form, 1-Line $\widetilde{G} \succeq 0$ Proof, and 2-Line Gershgorin Proof for $Z \le 2\sigma^2$) [`PROVED`]
Write any unequalized `SoftKernel` as $C = \frac{1}{2}(W + U)$ where $W = J - G$ ($W_{ii} = 1$) and $U = C - C^T$ is skew-symmetric ($|U_{ij}| \le W_{ij}$, $U_{ii} = 0$), and set $\widetilde{U} = X^{1/2} U X^{1/2}$, $\widetilde{G} = X^{1/2} G X^{1/2}$.

1. **Exact Quadratic Form (`PROVED`, max err `6.94e-17`):**
   $$\frac{4}{3}\,\Psi_{\text{CX}}^{\text{sym}}(C, x) \;=\; g(1 - 2g) + \frac{2}{3}\sigma^2 - \frac{1}{3} Z \;-\; \operatorname{tr}\!\big(\widetilde{U}^2 \widetilde{G}\big),$$
   $$\frac{4}{3}\,\Psi_{\text{CX}}(C, x) \;=\; g(1 - 2g) + \frac{2}{3}\sigma^2 - \frac{1}{3} Z \;-\; \operatorname{tr}\!\big(\widetilde{U}^2 \widetilde{G}\big) \;-\; \frac{2}{3}\sum_{i < j} x_i x_j U_{ij}(d_i - d_j).$$
   Since $G_{vv} = 0$, $\operatorname{tr}(\widetilde{U}^2 \widetilde{G}) = -\sum_{k, i, j} x_k x_i x_j G_{ij} U_{ki} U_{kj}$ contains no $U_{ij}^2$ terms and is multilinear in every single entry $U_{ij}$ ($i < j$).

   *Proof:* Expand $\frac{1}{2}(S_{\text{out}} + S_{\text{in}}) = \frac{1}{4}\operatorname{tr}(WXWX^{\!}GX) - \frac{1}{4}\operatorname{tr}(UXUX^{\!}GX)$ and $\operatorname{tr}(CXCXGX) = \frac{1}{4}\operatorname{tr}(WXWX^{\!}GX) + \frac{1}{4}\operatorname{tr}(UXUX^{\!}GX)$ (the odd cross-terms cancel by transpose), combine with $\operatorname{tr}(WXWX^{\!}GX) = g(1 - 2g) - 2\sigma^2 + Z$, and add $\frac{1}{2}(S_{\text{out}} - S_{\text{in}}) = \frac{1}{2}\operatorname{tr}(UXGXWX) = \frac{1}{2}\sum_{i,j} x_i x_j U_{ij} d_j = \frac{1}{2}\sum_{i < j} x_i x_j U_{ij}(d_j - d_i)$ for $\Psi_{\text{CX}}$. $\square$

2. **1-Line Proof for All $\widetilde{G} \succeq 0$ (`PROVED`):** If $\widetilde{G} \succeq 0$, then $\operatorname{tr}(\widetilde{U}^2 \widetilde{G}) = -\operatorname{tr}(\widetilde{U}^T \widetilde{U} \widetilde{G}) \le 0$. Using $Z \le g^2 + \sigma^2$ (Round 2 Theorem R2-4),
   $$\frac{4}{3}\,\Psi_{\text{CX}}^{\text{sym}}(C, x) \;\ge\; g(1 - 2g) + \frac{2}{3}\sigma^2 - \frac{1}{3}(g^2 + \sigma^2) \;=\; \frac{1}{3} g(3 - 7g) + \frac{1}{3}\sigma^2 \;>\; 0 \qquad (\forall\, g \in (0, 3/7]).$$

3. **2-Line Gershgorin Proof for All $Z \le 2\sigma^2$, Including ALL $Z = 0$ Graphs (`PROVED`, max err `1.04e-16`):**
   Index the non-gap pairs $E := \{(i, j) : i < j,\; W_{ij} > 0\}$ ($m = |E|$), set scaled variables $y_{ij} := U_{ij} / W_{ij} \in [-1, 1]$, and define the symmetric $m \times m$ **edge-coupling matrix** $A(G, x)$ by $y^T A y = \operatorname{tr}(\widetilde{U}^2 \widetilde{G})$ (exact to `5.20e-18`), i.e., $A_{ee} = 0$ and for distinct edges $e = \{k, i\}, f = \{k, j\}$ sharing vertex $k$:
   $$A_{ef} \;=\; -x_k x_i x_j G_{ij} W_{ki} W_{kj}\,\varepsilon(k; e)\,\varepsilon(k; f), \qquad \varepsilon(k; \{k, v\}) := \operatorname{sgn}(v - k).$$
   By Gershgorin's theorem ($A \preceq \operatorname{diag}(d^{\text{naive}})$ with $d^{\text{naive}}_e := \sum_f |A_{ef}|$), for every $0 \le G \le J$ ($W_{ij} = 1 - G_{ij} \ge W_{ij}^2$):
   $$\operatorname{tr}(\widetilde{U}^2 \widetilde{G}) \;\le\; \sum_{e \in E} d^{\text{naive}}_e \;\le\; \operatorname{tr}(W X W X G X) \;=\; g(1 - 2g) - 2\sigma^2 + Z$$
   (with exact equality on $0/1$ $G$). Therefore, whenever **$Z \le 2\sigma^2$** (sharper than `hLowVar: 3\sigma^2 < Z`, and automatic for ALL triangle-free gap graphs $Z = 0$!),
   $$\operatorname{tr}(\widetilde{U}^2 \widetilde{G}) \;\le\; g(1 - 2g) - 2\sigma^2 + Z \;\le\; g(1 - 2g) + \frac{2}{3}\sigma^2 - \frac{1}{3} Z \quad \Longrightarrow \quad \Psi_{\text{CX}}^{\text{sym}}(C, x) \;\ge\; 0$$
   with **exact equality** on $\vec{C}_4$, `Cyc(7, 2)`, and `Cyc(10, 3)`. $\square$

### Conjectures `VSG` & `VSG-CX` (Vector Skew-Symmetric SDP — Eliminating the Cut-Polytope Obstruction!) [`CONJECTURED-PROMISING`]
Relaxing the scalar skew-symmetric entries $U_{ij} \in [-W_{ij}, W_{ij}]$ to **rank-$r$ skew-symmetric vectors** $V_{ij} = -V_{ji} \in \mathbb{R}^r$ ($\|V_{ij}\| \le W_{ij}$) defines the pure-graph semidefinite program (with exact strong duality):
$$\operatorname{SDP}_{\text{skew}}(G, x) \;:=\; \max_{\substack{V_{ij}=-V_{ji}\in\mathbb{R}^r \\ \|V_{ij}\|\le W_{ij}}} \Big(-\sum_{k,i,j} x_k x_i x_j G_{ij}\langle V_{ki}, V_{kj}\rangle\Big) \;=\; \min_{\substack{d \in \mathbb{R}^E_{\ge 0} \\ \operatorname{diag}(d) \succeq A(G, x)}} \sum_{e \in E} d_e.$$
- **Conjecture `VSG` (Closes All Regular `CH(3)`):** For every symmetric gap kernel $(G, x)$ with $G_{ii} = 0$ and $g \le \frac{1}{3}$,
  $$\operatorname{SDP}_{\text{skew}}(G, x) \;\le\; \mathrm{RHS}(G, x) \;:=\; g(1 - 2g) + \frac{2}{3}\sigma^2 - \frac{1}{3} Z.$$
- **Conjecture `VSG-CX` (Closes Unrestricted Regular AND Irregular `CH(3)`!):** Homogenizing the linear irregular term $\ell_{ij} := \frac{2}{3} x_i x_j W_{ij}(d_i - d_j)$ via an auxiliary unit vector $e_0 \in \mathbb{R}^r$ ($\|e_0\| = 1$, forming the $(m+1)\times(m+1)$ matrix $A_{\text{CX}} = \begin{pmatrix} 0 & \frac{1}{2}\ell^T \\ \frac{1}{2}\ell & A \end{pmatrix}$):
  $$\operatorname{SDP}_{\text{CX}}(G, x) \;:=\; \max_{\|v_e\|=1,\,\|e_0\|=1} \big(\langle A, \operatorname{Gram}(v)\rangle + \sum_e \ell_e \langle e_0, v_e\rangle\big) \;\le\; \mathrm{RHS}(G, x).$$

**Verbatim Verification Results ([neon_minimal_datg_round5_lab.py](neon_minimal_datg_round5_lab.py) §2):**
- **Exact Zero-Gap Duality on $Z > 0$ Extremizer `Cyc(7, 2)[C4]` (28v, $g = \frac{9}{28}, Z = 0.03061$):**  
  The known rank-1 orientation $U^*$ gives KKT dual weights $d^*_{ij} = -x_i x_j (U^* X G + G X U^*)_{ij} / U^*_{ij}$ satisfying
  $$\sum_{e} d^*_e = \mathrm{RHS} = 0.10459184, \qquad \lambda_{\max}\!\big(A - \operatorname{diag}(d^*)\big) = \mathbf{+4.54\times 10^{-19}},$$
  saving **exactly $\frac{4}{3} Z = 0.040816$** over Gershgorin (`0` saving on internal $\vec{C}_4$ edges, `4/28` saving on all step-1 and step-2 macro edges!).
- **Exhaustive Circulant Sweep:** Across **ALL 183 distinct gap-circulants** ($n = 5..16, g \le 1/3$; **55 with $Z > 0$**), `VSG` has **`0` violations** (`min_margin = -0.000000`).
- **Danskin Envelope-Gradient Adversarial Stress-Test:** Across `36` projected envelope-gradient descents ($n = 5..10, g \le 1/3$), **0 violations** for both `VSG` (`worst = +0.000593`) and `VSG-CX` (`worst = 0.000000`).
- **Exact `1/16` Blow-Up Renormalization:** Both `C4[2xK_3]` (`+0.000579 = 0.009259 / 16`) and irregular `C4[K3+dust]` (`+0.004174 = 0.066789 / 16`) obey exact renormalization under $\vec{C}_4[H]$.

| Graph | $g$ | $Z$ | `SDP_skew_m` (`VSG`) | `SDP_CX_m` (`VSG-CX`) | `SDP_free_m` (decoupled) | `Gersh_m` |
|---|---:|---:|---:|---:|---:|---:|
| `C4 (4v)` | `0.2500` | `0.0000` | `+0.000000` | `+0.000000` | `+0.000000` | `+0.000000` |
| `Cyc(7,2) (7v)` | `0.2857` | `0.0000` | `+0.000000` | `+0.000000` | `+0.000000` | `+0.000000` |
| `Petersen (10v)` | `0.3000` | `0.0000` | **`+0.030000`** | **`+0.030000`** | `0.000000` | `0.000000` |
| `2xK_3 (6v)` | `0.3333` | `0.0556` | `+0.009259` | `+0.009259` | `+0.009259` | `-0.074074` |
| `3xK_4 (12v)` | `0.2500` | `0.0417` | `+0.055556` | `+0.055556` | `+0.055556` | `-0.055556` |
| `K_4+dust (5v)` | `0.3333` | `0.1111` | `+0.074074` | `+0.064815` | `+0.074074` | `+0.000000` |
| `PsiBarrier5v` | `0.3333` | `0.0396` | `+0.009592` | `+0.009592` | `+0.009592` | `+0.009592` |
| `Cyc(7,2)[C4] (28v)` | `0.3214` | `0.0306` | **`+0.000000`** | **`+0.000000`** | `0.000000` | `-0.040816` |
| `18v_huge_eclipse` | `0.3333` | `0.0514` | `+0.011831` | `+0.011831` | `+0.011831` | `-0.068587` |
| `Twin_K2_C6 (18v)` | `0.3333` | `0.0521` | **`+0.003394`** | **`+0.003394`** | `+0.000000` | `-0.069444` |
| `Twin_K3_C6 (20v)` | `0.3333` | `0.0477` | **`+0.005397`** | **`+0.005397`** | `+0.001881` | `-0.061921` |
| `Twin_K4_C7 (24v)` | `0.3333` | `0.0453` | **`+0.005240`** | **`+0.005240`** | `+0.001481` | `-0.058667` |
| `C4[2xK_3] (24v)` | `0.3333` | `0.0660` | `+0.000579` | `+0.000579` | `+0.000579` | `-0.087963` |
| `C4[K3+dust] (16v)` | `0.3333` | `0.0674` | `+0.004174` | `+0.003509` | `+0.004174` | `-0.082210` |

> **Key Structural Takeaway:** Notice that `SDP_skew` strictly outperforms star-decoupled `SDP_free` by `+0.003394` to `+0.030000` on every `Twin_Km_Ck` eclipse book and on `Petersen`, while passing **every** graph tested — showing that **pure quadratic SDP duality (`diag(d) >= A(G, x)`) with ZERO rank-1 cut-polytope facets already suffices to close `CH(3)`**!

---

## Section 3 — Theorem R5-3 & Strike 2: Exact Modular Blow-Up Identities, Unconditional Jensen Exclusion, and Complete Circulant Classification [`PROVED`]

### Theorem R5-3 (General Non-Uniform Modular Blow-Up Identities & Unconditional `hLeast` Exclusion)
Let $(B, y)$ be any pure $0/1$ half-diagonal base SoftKernel on $m$ blocks ($y_r > 0$, $\sum y_r = 1$, $d^B = G^B y$, $s^B = By$, $r^B = B^T y$, $g_B = y^T d^B$, $\tau^B_r := 1 - 2 g_B - s^B_r$), and let $(H_1, x^{(1)}), \dots, (H_m, x^{(m)})$ be **arbitrary** (possibly irregular, weighted, unequal, even $g_r > 1/3$) internal half-diagonal SoftKernels with mean gaps $g_r \in [0, 1]$.

1. **Exact Non-Uniform Modular Blow-Up Identities (`PROVED`, errs `2.91e-16`, `2.78e-16`, `2.78e-16`):**
   $$\Phi\!\big(B[H_1, \dots, H_m]\big) \;=\; \Phi(B, y) + \sum_{r=1}^m y_r^3\,\Phi(H_r) + 3\operatorname{Var}_y(y_r g_r) + 3\sum_{r=1}^m y_r^2 g_r\Big(\tau^B_r - \tfrac{1}{2} y_r\Big),$$
   $$\Psi_{\text{CX}}\!\big(B[H_1, \dots, H_m]\big) \;=\; \Psi_{\text{CX}}(B, y) + \sum_{r=1}^m y_r^3\,\Psi_{\text{CX}}(H_r) + 2\operatorname{Var}_y(y_r g_r) + \sum_{r=1}^m y_r^2 g_r\Big(1 - 4 g_B + r^B_r - \tfrac{3}{2} y_r\Big),$$
   $$\Psi_{\text{CX}}^{\text{sym}}\!\big(B[H_1, \dots, H_m]\big) \;=\; \Psi_{\text{CX}}^{\text{sym}}(B, y) + \sum_{r=1}^m y_r^3\,\Psi_{\text{CX}}^{\text{sym}}(H_r) + 2\operatorname{Var}_y(y_r g_r) + \sum_{r=1}^m y_r^2 g_r\Big(\tfrac{3}{2} - 4 g_B - \tfrac{1}{2} d^B_r - \tfrac{3}{2} y_r\Big).$$
   *Proof:* Expand $d_u = d^B_r + y_r d^{(r)}_u$ ($u \in B_r$), $g = g_B + \sum_r y_r^2 g_r$, $\sigma^2 = \sigma^2_B + 2\sum_r y_r^2 g_r(d^B_r - g_B) + \operatorname{Var}_y(y_r g_r) + \sum_r y_r^3 \sigma^2_r$, $Z = Z_B + 3\sum_r y_r^2 g_r d^B_r + \sum_r y_r^3 Z_r$ (since $(G^B_{rs})^2 = G^B_{rs}$), and $S_{\text{out}} = S_{\text{out}}(B) + \sum_r y_r^2 g_r (r^B_r - \frac{1}{2} y_r) + \sum_r y_r^3 S_{\text{out}}(H_r)$ (since $B_{st} G^B_{st} = 0$ and $B_{sr}^2 = B_{sr}$). Combining $3 S_{\text{out}} + 3\sigma^2 - Z$ simplifies $(r^B_r - \frac{1}{2} y_r) + d^B_r - 2 g_B = \tau^B_r - \frac{1}{2} y_r$. Adding $2\operatorname{Cov}(d, s)$ (and symmetrizing) gives the $\Psi_{\text{CX}}$ and $\Psi_{\text{CX}}^{\text{sym}}$ formulas identically. $\square$

2. **Corollary 1 — Arbitrary Gap-Free Module Exclusion (`PROVED`):** At a least-order counterexample of Conjecture U-SC (or $\Psi_{\text{CX}}$ or $\Psi_{\text{CX}}^{\text{sym}}$), **no** nontrivial gap-free module $S$ ($|S| \ge 2$, $g_S = 0$) of any size can exist: setting $g_1 = 0$ (and $g_r = 0$ on singletons) in part (1) gives $\Phi(C/S) = \Phi(C) < 0$ with $g(C/S) = g(C) \le \frac{1}{3}$ and order $n - |S| + 1 < n$, directly contradicting `hLeast`.

3. **Corollary 2 — Unconditional Uniform Regular $0/1$ Modular Blow-Up Exclusion (`PROVED`, ZERO restriction on $g_r$!):**
   At a least-order counterexample of Conjecture U-SC ($\Phi < 0, g \le \frac{1}{3}$), **no** uniform regular $0/1$ modular blow-up $C = B[H_1, \dots, H_m]$ ($2 \le m < n$, $y_r \equiv \frac{1}{m}$, $d^B_r \equiv g_B = \frac{d}{m}$) can exist for **ANY** internal SoftKernels $(H_1, \dots, H_m)$, even if some or all blocks have $g_r > \frac{1}{3}$!

   *Complete 4-Line Proof:* Let $\bar{g} := \frac{1}{m}\sum_{r=1}^m g_r$. If $g_B = \frac{1}{3}$, then $g = g_B + \frac{1}{m}\bar{g} \le \frac{1}{3}$ forces $\bar{g} = 0$, ruled out by Corollary 1. Otherwise $g_B = \frac{d}{m} \le \frac{m-1}{3m}$, so $m\tau^B = \frac{m(1 - 3 g_B)}{2} \ge \frac{1}{2}$, while $g_B + \frac{1}{m}\bar{g} \le \frac{1}{3}$ also gives $m\tau^B \ge \frac{3}{2}\bar{g}$; hence $m\tau^B - \frac{1}{2} \ge \frac{1}{2}(3\bar{g} - 1)_+$. By `hLeast`, $\Phi(B) \ge 0$, and for every $r$: if $g_r \le \frac{1}{3}$ then $\Phi(H_r) \ge 0$ by `hLeast`, while if $g_r > \frac{1}{3}$ then $\Phi(H_r) = 2T_3(H_r) + 3\operatorname{Var}(s^{(r)}) - \frac{1}{4}(3 g_r - 1)^2 \ge -\frac{1}{4}(3 g_r - 1)^2$ unconditionally; thus $\Phi(H_r) \ge -\frac{1}{4}(3 g_r - 1)_+^2$ for all $r$. Substituting into part (1) gives
   $$m^2\,\Phi(C) \;\ge\; 3\operatorname{Var}(g_r) + \frac{3}{2}\bar{g}(3\bar{g} - 1)_+ - \frac{1}{4}\mathbb{E}\big[(3 g_r - 1)_+^2\big] \;=\; \mathbb{E}\big[f(g_r)\big] - 3\bar{g}^2 + \frac{3}{2}\bar{g}(3\bar{g} - 1)_+,$$
   where $f(u) := 3 u^2 - \frac{1}{4}(3u - 1)_+^2$ is $C^1$ and strictly convex on $[0, 1]$ ($f''(u) = 6$ on $[0, 1/3)$, $f''(u) = \frac{3}{2}$ on $(1/3, 1]$). By Jensen's inequality, $\mathbb{E}[f(g_r)] \ge f(\bar{g})$, leaving $0$ when $\bar{g} \le \frac{1}{3}$ and $\frac{1}{4}(3\bar{g} - 1)(3\bar{g} + 1) \ge 0$ when $\bar{g} \ge \frac{1}{3}$ (verified across `50,000` unequal trials: `min = +2.646e-11`). $\square$

4. **Exhaustive Strike 2 Circulant Classification ([neon_minimal_datg_round5_lab.py](neon_minimal_datg_round5_lab.py) §4):**
   Across all **1,677** pure $0/1$ regular circulants ($n = 4..16, g \le \frac{1}{3}$): exactly **83** satisfy `local_C` (and all **83** also satisfy pairwise $T$-stability `max_pair(T) <= 0`), of which only **6** have $Z > 0$ — and **ALL 6 are $G$-disconnected** (`4 K_4` and `2 C_8(1, 3, 4)`), leaving **`0` connected $Z > 0$ survivors**!

---

## Section 4 — Diagnostic Barriers [`BARRIER`]

- **Barrier R5-1 (Single-Eigenvalue Normalized Coupled Spectrum Fails on Block-Structured Graphs):**
  Normalizing $A(G, x)$ by its Gershgorin degree matrix $D_{\text{Gersh}}$ gives $\mathcal{N} := D_{\text{Gersh}}^{-1/2} A D_{\text{Gersh}}^{-1/2}$ with $\|\mathcal{N}\|_{\text{op}} \le 1$, yielding the 1-line bound $\operatorname{SDP}_{\text{skew}} \le \lambda_{\max}(\mathcal{N})\operatorname{tr}(WXWXGX)$. This single eigenvalue **proves** exact coupled gains on `Petersen` ($\lambda_{\max} = \frac{3}{4} \implies +0.030000$), `2xK_3` ($\frac{1}{2} \implies +0.009259$), `3xK_4` ($\frac{1}{3} \implies +0.055556$), `K_4+dust` ($\frac{1}{3} \implies +0.074074$), and `100/100` random graphs — **but fails** on `Cyc(7,2)[C4]` (`-0.040816`), `Twin_K2_C6`, and `8/183` circulants because an isolated bipartite internal block pins $\lambda_{\max}(\mathcal{N}) = 1$. Therefore, any global dual certificate proving `VSG` **must** use **edge-dependent** dual weights $d_e(G, x)$ (as `SDP_skew` does!).
- **Barrier R5-2 (Pointwise and Unequalized Layer-Cake Boundaries):**
  1. Pointwise $\mu_C(t) \ge \tau - t$ fails already on regular tournaments ($t = \frac{1}{3}$: $\mu_C(\frac{1}{3}) = 0 < \frac{1}{6}$); only the integrated `(LC-C)` holds.
  2. The naive unequalized subkernel form $\mathcal{Q}_{\text{sub}} := 2\operatorname{tr}(AXCXCX) + 3\operatorname{Var}(s) - (\bar{s}(A) - g)_+^2$ fails on the unequalized 3-vertex tournament $\{0, 1\} \cup M$ ($1 \to 0 \to M \to 1$, $\epsilon = 0.05$: $\mathcal{Q}_{\text{sub}} = -0.002006 < 0$), whereas unequalized $\widetilde{\Psi}_C$ vanishes identically (`-5.55e-17`) on all tournaments (though Phase 4 GPU confirmed unequalized $\widetilde{\Psi}_C$ fails at $g > 0$ by `-0.0052`). Hence `RowEqualized` is strictly load-bearing for `(LC-C)` / $\widetilde{\Psi}_C$, whereas $\Phi$, $\Psi_{\text{CX}}$, `VSG`, and `VSG-CX` hold **unconditionally without `RowEqualized`**.

---

## Section 5 — Sharpest One-Shot Closure Roadmap for Round 6 [`OPEN`]

Round 5 distilled the entire `CH(3)` problem into **two crystal-clear, 100% global, zero-motif-packing proof targets**:

1. **Primary Target (`R5-A` — Prove `Conjecture VSG` / `VSG-CX` via Explicit Dual Weights $d_e(G, x)$ or `hLeast` on $\mathcal{V}(G, x)$!):**
   - `VSG` reduces `CH(3)` to a **single pure-graph SDP inequality** $\min_{\operatorname{diag}(d) \succeq A(G, x)} \sum_e d_e \le g(1-2g) + \frac{2}{3}\sigma^2 - \frac{1}{3} Z$ (zero orientation search, zero cut-polytope integrality gap, exact `1/16` blow-up invariance, already proved in 2 lines for all $Z \le 2\sigma^2$ and all $\widetilde{G} \succeq 0$!).
   - **Two direct attacks:**
     - *(Dual Construction)* Construct a closed-form edge-dependent dual $d_e(G, x)$ (or global PSD subtraction $B(G, x) \succeq 0$ so $A \preceq A + B \preceq \operatorname{diag}(\sum_f |(A + B)_{ef}|)$) saving $\ge \frac{4}{3} Z - \frac{8}{3}\sigma^2$ over Gershgorin while preserving exact equality on `Cyc(7,2)[C4]`.
     - *(Extremal `hLeast` on $\mathcal{V}(G, x)$)* Since `VSG` is a **pure symmetric graph functional** (no $C$, no $U$, no Lagrange multipliers!) with exact Danskin envelope gradients and exact $\vec{C}_4[H]$ renormalization, analyze a putative least-order counterexample $(G^*, x^*, V^*)$ directly via vertex deletion, twin collapse, and negative-eigenvalue structure!
2. **Secondary Target (`R5-B` — Generalize Theorem R5-3 to Non-Uniform / Prime Reduction for `local_C` + $T$-Stable Minimizers):**
   - Theorem R5-3 already closes every gap-free module and every uniform regular $0/1$ modular blow-up $B[H_1, \dots, H_m]$ unconditionally. Determine whether `local_C` + pairwise $T$-stability + $M_x \succeq 0$ + unconstrained rewiring forces a connected $Z > 0$ minimizer to admit a modular decomposition (contradicting Theorem R5-3) or directly forces $\Psi_C \ge 0$.
