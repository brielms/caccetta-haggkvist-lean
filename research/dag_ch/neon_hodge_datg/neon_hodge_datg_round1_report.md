# DATG Round 1 Report: Weighted Simplicial Hodge Theory, Subgraph 3-Vertex Correlation, and Variational Flow Machinery for the Coffee-Drop Sharp Cubic Theorem

**Target Theorem (Coffee-Drop Sharp Cubic / Unrestricted `CH(3)`):**
For every finite $n \ge 1$, probability vector $x \in \Delta_n$ ($x_i > 0$, $X = \operatorname{diag}(x)$), symmetric gap matrix $0 \le G = G^T \le J$ ($G_{ii} = 0$, $W = J - G$, $d = Gx$, $g = x^T d$, $\sigma^2 = \sum_i x_i(d_i - g)^2$), and scalar orientation $C = \frac{1}{2}(W + U) \ge 0$ ($C_{ii} = \frac{1}{2}$, $C + C^T + G = J$, $U = -U^T$, $|U_{ij}| \le W_{ij}$) with equalized out-degree $C x = a\mathbf{1}$ where $a = \frac{1 - g}{2} \ge \frac{1}{3}$ (equivalently $g \le \frac{1}{3}$):
$$D(C, x) \;:=\; 2\,\operatorname{tr}\!\big((CX)^3\big) - (3a - 1)^2 \;\ge\; 0.$$

All algebraic identities, theorems, SDP duals, and variational diagnostics in this report are verified to machine precision (`1e-17` to `1e-14`) in [`neon_hodge_datg_round1_lab.py`](neon_hodge_datg_round1_lab.py) (`EXIT=0`).

---

## Executive Summary & Status Table

| Result / Machinery | Engine | Status | Universal / Structural Scope |
| :--- | :---: | :---: | :--- |
| **Thm 1:** Exact Common-Out-Neighbor & Curvature Reductions ($D = 3 S_{\text{in}} - Z = 3\sigma^2 + 3 S_{\text{out}} - Z$) | 1 & 2 | **PROVED** | Universal; instantly closes $Z = 0$, $a = \frac{1}{3}$, $3\sigma^2 \ge Z$, and $U = 0$ (symmetric) in 1–2 lines |
| **Thm 2:** Universal Subgraph 3-Vertex Correlation Inequality ($3\mathbb{E}[H q^H m] \ge (3a-1)Z(H) + \mathbb{E}[H(q^H)^2]$) | 2 | **PROVED** | Universal identity/inequality for every $0 \le H \le G$ |
| **Cor 2A–2B:** Complete Closure of Edge-Triangle-Regular Graphs & All Clique Cartesian Products $K_{n_1} \square \dots \square K_{n_r}$ | 2 | **PROVED** | 6-line elementary proof for **all Rook graphs**, **all Hamming graphs**, **all SRGs**, **all edge-transitive $G$**, **all $\vec{C}_3$ blow-ups** |
| **Thm 3:** Complete $3$- and $4$-Partite Gap Graph Theorem ($3 S_{\text{in}} \ge \frac{3}{2} Z$) | 2 | **PROVED** | 4-line elementary proof for every $K(A_1,\dots,A_r)$ ($r \in \{3, 4\}$) with arbitrary skewed weights |
| **Thm 4:** Weighted Simplicial Bochner–Weitzenböck ($\Delta_1 = T + \mathcal{R}_G$) & Garland Link-Laplacian Identity | 1 | **PROVED** | Exact cochain complex $(C^\bullet(\Sigma(W)), \delta_0, \delta_1)$ matching divergence $\delta_0^* u = -(d - g\mathbf{1})c$ |
| **Thm 5:** Exact Hodge-Dual SDP Characterization of `DualRowTri` (Regular & Irregular $\sigma^2 > 0$) | 1 | **PROVED** | Exact strong-duality reduction to deformed Hodge operator $\mathcal{H}(\mu, \gamma) \succeq 0$ on $\ker(\delta_0^*) \oplus \operatorname{span}(\xi_0)$ |
| **Cor 5A:** Support-Restricted Vertex-Link Spectral Closure | 1 | **PROVED** | 1-line `DualRow(0)` closure for PSD $G$, line graphs, Rook $K_5 \square K_5$ ($D \ge +Z$), and $2 \times K(\frac{1}{6},\frac{1}{6},\frac{1}{6})$ ($D \ge +\frac{1}{144}$) |
| **Thm 6:** Vertex-Link Min-Uncut / Cut-Cone Bound ($D \ge \frac{3}{2}\sigma^2 + \frac{3}{2}\mathbb{E}_z[\operatorname{Uncut}(G^{(z)})] - Z$) | 1 & 2 | **PROVED** | Universal; instantly proves all $g$-regular graphs with $g \le \frac{1}{5}$ ($a \ge \frac{2}{5}$) in 3 lines |
| **Thm 7:** Mod-2 Coboundary / 2-Cycle Projection Theorem ($\delta_1 u = \varepsilon + 2\chi$, $2T_3 \ge \frac{3}{2}\|\Pi_{Z_2}\varepsilon\|^2$) | 1 | **PROVED** | Exact for binary orientations; plus **BARRIER**: $\varepsilon = \delta_1 u_{\text{trans}} \in \operatorname{im}(\delta_1)$ on $C_\infty^a$ & tournaments ($\Pi_{Z_2}\varepsilon = 0$) |
| **Thm 8:** Exact Concavity of Reduced Tournament Completion ($Q(t) = \frac{D(C + t\Delta)}{1-t} = D(C) + B t - 2T_3(\Delta) t^2$) | 2 | **PROVED** | Universal for every balanced gap orientation $\Delta$; plus strict radial concavity $\left.\frac{d^2}{ds^2}D(sC)\right|_{s=1} \le -2 < 0$ when $D \le 0$ |
| **Thm 9:** Global Edge+Weight KKT System, KKT Gap-Triangle Elimination ($a > \frac{3}{7}$), & Quadratic Test Bound | 2 | **PROVED** | Rules out regular KKT stationary points with $Z > 0$ for $a > \frac{3}{7}$ ($a > \frac{5}{12}$ if $K_4$-free), and forces $D \le ag - 2\theta(\mathbb{E}[P^2] - a^2(3a-1))$ |
| **Barrier 1:** The $C_6$-Book & $C_\infty$-Book Obstruction | 1 & 2 | **BARRIER** | Proves local subgraph $m$-LP and decoupled Min-Uncut cannot close all $G$; simultaneously **crushed** by `DualRow(0)` / `DualRowTri` ($D \ge +0.0399$) |
| **Barrier 2:** Non-Uniform Fixed-$x$ Spurious Interior KKT Point ($n=6$) | 2 | **BARRIER** | Explicit $n=6$ non-uniform $x$ with $a=0.3673, Z=3.04\times 10^{-4}$, FW-gap $= -4.3\times 10^{-18}$, $D = +0.0264$ (saved by $3\sigma^2 = 36.5 Z$) |
| **Open Target 1:** Universal Analytic Construction of $(\mu, \gamma)$ in Theorem 5 (`DualRowTri` Hodge Dual) | 1 | **CONJECTURED-PROMISING** | Closing $\mathcal{H}(\mu, \gamma) \succeq 0$ with $\mathbb{E}[\mu w] + 3\mathbb{E}[\gamma W] \le 3g(1-2g) - Z$ proves the full vector theorem |
| **Open Target 2:** Global No-Interior-Minimizer Theorem on $\{a > \frac{1}{3},\; 3\sigma^2 < Z,\; D \le 0\}$ | 2 | **CONJECTURED-PROMISING** | 0/56 trajectories across $n=6..12$ ever stalled in $\{a > \frac{1}{3}, 3\sigma^2 < Z\}$; needs $a \in (\frac{1}{3}, \frac{3}{7}]$ KKT + second-order closure |

---

## Section 1. Exact Algebraic Reformulations (Foundation of Both Engines)

Let $\mathbb{E}$ denote expectation over independent vertices $u, v, w, z \sim x$. Define:
- $m_{vw} := (CXC^T)_{vw} = \mathbb{E}_z[C_{vz} C_{wz}]$ (common out-neighborhood weight of $v, w$),
- $m^{\text{out}}_{vw} := (C^T X C)_{vw} = \mathbb{E}_z[C_{zv} C_{zw}]$ (common in-neighborhood weight of $v, w$),
- $P_{vw} := (CXC)_{vw} = \mathbb{E}_z[C_{vz} C_{zw}]$ (directed 2-path weight $v \to z \to w$),
- $q_{vw} := (GXG)_{vw} = \mathbb{E}_z[G_{vz} G_{wz}]$ (common gap-neighborhood weight of $v, w$),
- $S_{\text{in}} := \mathbb{E}[G_{vw} m_{vw}]$, $S_{\text{out}} := \mathbb{E}[G_{vw} m^{\text{out}}_{vw}]$, $P_2 := \mathbb{E}[G_{vw} P_{vw}]$, $Z := \mathbb{E}[G_{uv} G_{vw} G_{wu}] = \mathbb{E}[G_{vw} q_{vw}]$.

Note that $(C + C^T + G) x = \mathbf{1}$ with $Cx = a\mathbf{1}$ and $Gx = d$ gives the exact in-degree law $C^T x = a\mathbf{1} - (d - g\mathbf{1})$ and divergence law $Ux = (C - C^T)x = d - g\mathbf{1}$.

### Theorem 1 (Four Exact Representations of $D(C, x)$) — **PROVED**
For every feasible $(x, G, C)$ (and identity (iv) also for every vector 1-cochain $U_{ij} = W_{ij} u_{ij} \in \mathbb{R}^d$ with $Ux = (d - g\mathbf{1})c$, $\|c\|=1$):
1. **In-Star / Common-Out-Neighbor Form:**
   $$D(C, x) \;=\; 3\,S_{\text{in}} - Z \;=\; 3\,\mathbb{E}\big[G_{vw} (CXC^T)_{vw}\big] - \mathbb{E}\big[G_{uv} G_{vw} G_{wu}\big].$$
2. **Exact Variance Conservation Law & Out-Star Form:**
   $$S_{\text{in}} - S_{\text{out}} \;=\; \sigma^2, \qquad D(C, x) \;=\; 3\sigma^2 + 3\,S_{\text{out}} - Z.$$
3. **2-Path / Gap-Bridge Identity:**
   $$2 P_2 \;=\; g(1 - 2g) - \sigma^2 + \frac{1}{3} Z - \frac{2}{3} D(C, x), \qquad P_{ij} + P_{ji} + m_{ij} + m^{\text{out}}_{ij} \;=\; 1 - d_i - d_j + q_{ij}.$$
4. **Bochner–Weitzenböck Curvature Form (also for vector `DualRow`):**
   $$\mathcal{C}(u) - (3a - 1)^2 \;=\; \frac{3}{4} g(1 - 2g) - \frac{1}{4} Z + \frac{3}{4}\,\mathbb{E}\big[G_{vw} \langle U_{uv}, U_{uw}\rangle\big].$$

**Proof.** Expanding $1 = \mathbb{E}[\prod_{\text{cyc}}(C_{uv} + C_{vu} + G_{uv})]$ yields $1 = 2 T_3 + \text{Trans} + 3g - 3(g^2 + \sigma^2) + Z$. Grouping the 6 transitive triangles by source vertex gives $\text{Trans} = 3a^2 - 3 S_{\text{out}}$; grouping by sink vertex gives $\text{Trans} = 3\mathbb{E}[(C^T x)_u^2] - 3 S_{\text{in}} = 3(a^2 + \sigma^2) - 3 S_{\text{in}}$. Equating both gives $S_{\text{in}} - S_{\text{out}} = \sigma^2$. Substituting $\text{Trans} = 3a^2 + 3\sigma^2 - 3 S_{\text{in}}$ cancels $3\sigma^2$ identically, and $1 - 3a^2 - 3g + 3g^2 = (3a - 1)^2$ via $g = 1 - 2a$, yielding (1) and (2). Since $C = \frac{1}{2}(W + U)$ gives $2(C_{uv} C_{uw} + C_{vu} C_{wu}) = W_{uv}W_{uw} + U_{uv}U_{uw}$ and $\mathbb{E}[G_{vw} W_{uv} W_{uw}] = g(1 - 2g) - 2\sigma^2 + Z$, averaging (1) and (2) yields (4); direct expansion of $\mathcal{C}(u) = \frac{1}{4}\mathbb{E}[w_{ijk}(1 + 3\langle u_{ij}, u_{jk}\rangle)]$ with $W_{ki} = 1 - G_{ki}$ proves (4) for arbitrary vector 1-cochains. $\square$

**Immediate 1–2 Line Corollaries (PROVED):**
- $Z = 0 \implies D = 3 S_{\text{in}} \ge 0$ (and characterizes ALL $Z = 0$ global minimizers: $Z = 0$, $\sigma^2 = 0$, $S_{\text{in}} = S_{\text{out}} = 0$, which includes not only $C_\infty^a$ but also the **$\vec{C}_4$ blow-up** with regular tournaments inside each of 4 equal blocks, achieving $a = \frac{3}{8}$, $2T_3 = (3a-1)^2 = \frac{1}{64}$ while having **$H^1(\Sigma(W)) \cong \mathbb{R} \neq 0$**!).
- $a = \frac{1}{3} \implies D = 2 T_3 \ge 0$.
- $3\sigma^2 \ge Z \implies D = 3\sigma^2 + 3 S_{\text{out}} - Z \ge 0$.
- Symmetric $U = 0 \implies D = \frac{1}{4}(3g(1-2g) - Z) \ge \frac{1}{4}(3g(1-2g) - g^{3/2}) \ge 0$ for all $g \in [0, \frac{1}{3}]$ (using Loomis–Whitney $Z \le (\mathbb{E}[G^2])^{3/2} \le g^{3/2}$).
- **Reduction to uniform weights ($x_i = 1/n$):** Splitting any rational weight $x_i = p_i / N$ into $p_i$ clones of weight $1/N$ with internal $C_{i_1, i_2} = \frac{1}{2}, G_{i_1, i_2} = 0$ preserves $C + C^T + G = J$, $Cx = a\mathbf{1}$, $a$, $g$, $Z$, and $D$ identically.

---

## Section 2. Engine 1 — Discrete Hodge & Simplicial-Cohomology DATG on $\Sigma(W)$

### 2.1 Weighted Cochain Complex, Bochner–Weitzenböck, and Garland Identities

On the active complex $\Sigma(W)$ with vertex measure $x$ and edge weights $W_{ij} = 1 - G_{ij} \in [0, 1]$ ($W_{ii} = 1$), define the weighted cochain inner products for $\mathbb{R}^d$-valued cochains:
$$\langle \phi, \psi \rangle_0 := \sum_i x_i \langle \phi_i, \psi_i \rangle, \quad
\langle u, v \rangle_{1, W} := \frac{1}{2}\sum_{i,j} x_i x_j W_{ij}\langle u_{ij}, v_{ij}\rangle, \quad
\langle \alpha, \beta \rangle_{2, w} := \frac{1}{6}\sum_{i,j,k} x_i x_j x_k w_{ijk}\langle \alpha_{ijk}, \beta_{ijk}\rangle,$$
where $w_{ijk} := W_{ij} W_{jk} W_{ki}$, $u_{ji} = -u_{ij}$, and $\alpha, \beta$ are alternating on $V^3$. Define $(\delta_0 \phi)_{ij} := \phi_j - \phi_i$ and $(\delta_1 u)_{ijk} := u_{ij} + u_{jk} + u_{ki}$. Then $\delta_1 \circ \delta_0 = 0$, and the exact weighted adjoints require **no division by $W_{ij}$**:
$$(\delta_0^* u)_i = -\sum_j x_j W_{ij} u_{ij} = -(d_i - g)c, \qquad (\delta_1^* \beta)_{ij} = \sum_k x_k W_{jk} W_{ki} \beta_{ijk}.$$
Notice that degenerate triples $(i, i, j)$ have $(\delta_1 u)_{iij} = u_{ii} + u_{ij} + u_{ji} = 0$, so $\|\delta_1 u\|_{2,w}^2$ depends only on non-degenerate active triangles.

### Theorem 4 (Exact Weighted Bochner–Weitzenböck & Garland Formulas on $\Sigma(W)$) — **PROVED**
Define the edge triangle-degree operator $(T u)_{ij} := t_{ij} u_{ij}$ with $t_{ij} := (WXW)_{ij} = \sum_k x_k W_{ik} W_{jk}$, and the gap-wedge curvature operator $\mathcal{R}_G$ by $\langle u, \mathcal{R}_G u\rangle_{1, W} := \mathbb{E}[G_{vw}\langle U_{uv}, U_{uw}\rangle] = \sum_u x_u \langle U_u, G_x U_u\rangle_x$. For every $u \in C^1(\Sigma(W); \mathbb{R}^d)$:
1. **Weighted Bochner–Weitzenböck Identity:**
   $$\Delta_1 := \delta_1^* \delta_1 + \delta_0 \delta_0^* \;=\; T + \mathcal{R}_G, \qquad \|\delta_1 u\|_{2,w}^2 + \|\delta_0^* u\|_0^2 \;=\; \frac{1}{2}\mathbb{E}\big[W_{ij} t_{ij}\|u_{ij}\|^2\big] + \mathbb{E}\big[G_{vw}\langle U_{uv}, U_{uw}\rangle\big].$$
2. **Weighted Garland Link-Laplacian Identity:** Defining the link Dirichlet energy at vertex $v$ by $\mathcal{E}_{\operatorname{lk}(v)}(u^{(v)}) := \frac{1}{2}\sum_{i,j} x_i x_j w_{vij}\|u_{vj} - u_{vi}\|^2$,
   $$\sum_v x_v \mathcal{E}_{\operatorname{lk}(v)}(u^{(v)}) \;=\; \|\delta_1 u\|_{2,w}^2 + \langle u, T u\rangle_{1, W},$$
   $$\mathcal{C}(u) \;=\; \frac{3}{4}\sum_v x_v \mathcal{E}_{\operatorname{lk}(v)}(u^{(v)}) + \frac{1}{4}\mathbb{E}[w_{ijk}] - \frac{3}{4}\mathbb{E}\big[W_{ij} t_{ij} \|u_{ij}\|^2\big].$$

**Proof.** Expanding $\|\delta_1 u\|_{2,w}^2 = \frac{1}{2}\mathbb{E}[W_{ij} t_{ij} \|u_{ij}\|^2] + \mathbb{E}[w_{ijk}\langle u_{ij}, u_{jk}\rangle]$ and writing $W_{ki} = 1 - G_{ki}$ splits the cross-term into $\mathbb{E}[\langle U_{ij}, U_{jk}\rangle] - \mathbb{E}[G_{ki}\langle U_{ij}, U_{jk}\rangle] = -\|\delta_0^* u\|_0^2 + \mathbb{E}[G_{vw}\langle U_{uv}, U_{uw}\rangle]$, giving (1). Expanding $\sum_v x_v \mathcal{E}_{\operatorname{lk}(v)}(u^{(v)}) = \mathbb{E}[W_{vi} t_{vi}\|u_{vi}\|^2] - \mathbb{E}[w_{vij}\langle u_{vi}, u_{vj}\rangle]$ and comparing with $\|\delta_1 u\|_{2,w}^2 = \frac{1}{2}\mathbb{E}[W_{vi} t_{vi}\|u_{vi}\|^2] - \mathbb{E}[w_{vij}\langle u_{vi}, u_{vj}\rangle]$ gives (2). $\square$

### 2.2 Exact Hodge-Dual SDP Characterization of `DualRowTri`

Decompose any feasible vector 1-cochain by the Hodge decomposition on $C^1(\Sigma(W); \mathbb{R}^d)$:
$$u \;=\; u_{\text{ex}} + u_{\perp}, \qquad u_{\text{ex}} = \xi_0 \otimes c, \qquad u_\perp \in \ker(\delta_0^*) = \mathcal{H}^1(\Sigma(W)) \oplus \operatorname{im}(\delta_1^*),$$
where $\xi_0 := -\delta_0 \Delta_0^+ (d - g\mathbf{1}) \in \operatorname{im}(\delta_0)$ is uniquely determined by $(G, x)$ (and $\xi_0 = 0$ when $\sigma^2 = 0$). Let $P$ be a basis for $\ker(\delta_0^*)$ and $B = [P, \xi_0]$ when $\sigma^2 > 0$ ($B = P$ when $\sigma^2 = 0$).

### Theorem 5 (Exact Hodge-Dual Characterization of `DualRowTri`) — **PROVED**
Given $(x, G)$ with a strictly interior `DualRowTri` cochain, $\mathcal{C}(u) \ge (3a - 1)^2$ holds for all `DualRowTri` vector 1-cochains $u$ **if and only if** there exist symmetric triangle multipliers $\mu_{ijk} \ge 0$ (dual to $L_{ijk} \ge 0$), symmetric edge multipliers $\gamma_{ij} \ge 0$ (dual to $\|u_{ij}\|^2 \le 1$), and $\tau \in \mathbb{R}$ ($\tau = 0$ if $\sigma^2 = 0$, dual to $\|c\|^2 = 1$) such that the **Deformed Hodge Curvature Operator**
$$\langle u, \mathcal{H}(\mu, \gamma)\,u\rangle_{1, W} \;:=\; \sum_u x_u \Big\langle U_u,\; (G + \mu_u \circ W)_x U_u\Big\rangle_x + \mathbb{E}\big[\gamma_{ij} W_{ij} \|u_{ij}\|^2\big]$$
satisfies:
1. $B^T \mathcal{H}(\mu, \gamma) B + \tau e_c e_c^T \;\succeq\; 0$ (for regular $G$: $\mathcal{H}(\mu, \gamma)|_{\ker(\delta_0^*)} \succeq 0$), and
2. $\mathbb{E}[\mu_{ijk} w_{ijk}] + 3\,\mathbb{E}[\gamma_{ij} W_{ij}] + 3\tau \;\le\; 3g(1 - 2g) - Z$.

Equivalently (in the regular case $\sigma^2 = 0$, setting $\nu_{ijk} := 1 - \mu_{ijk} \le 1$):
$$\mathbb{E}\big[\nu_{ijk} w_{ijk} u_{ij} u_{jk}\big] + \mathbb{E}\big[\gamma_{ij} W_{ij} u_{ij}^2\big] \;\ge\; 0 \quad (\forall u \in \ker(\delta_0^*)), \qquad \mathbb{E}[\nu_{ijk} w_{ijk}] - 3\,\mathbb{E}[\gamma_{ij} W_{ij}] \;\ge\; 4(3a - 1)^2.$$

**Proof.** Forming the Lagrangian $\mathcal{L}(u; \mu, \gamma, \tau) = \mathcal{C}(u) - \frac{1}{4}\mathbb{E}[\mu_{ijk} L_{ijk}] - \frac{3}{4}\mathbb{E}[\gamma_{ij} W_{ij}(1 - \|u_{ij}\|^2)] + \frac{3}{4}\tau(\|c\|^2 - 1)$ and expanding $\frac{1}{4}\mathbb{E}[(1 - \mu_{ijk})L_{ijk}]$ via Theorem 1(4) cancels $\frac{3}{4}\sigma^2$ and leaves $\mathcal{L} - (3a - 1)^2 = \frac{1}{4}(3g(1-2g) - Z - \mathbb{E}[\mu w] - 3\mathbb{E}[\gamma W] - 3\tau) + \frac{3}{4}(\langle u, \mathcal{H}(\mu, \gamma) u\rangle_{1,W} + \tau\|c\|^2)$. Since `DualRowTri` is a convex SDP in the Gram matrix of $(u, c)$, strong duality holds. $\square$

**Geometric Mechanism of $\mu_{ijk} > 0$ (Spectral Transfer in the Vertex Link):**
In `DualRow(0)` ($\mu \equiv 0$), negative eigenvalues of $G_x$ on low-frequency modes force $\gamma_{ij}$ too large. Adding $\mu_{uvw} \ge 0$ replaces $G$ in vertex $u$'s link by $G + \mu_u \circ W$, adding positive mass on short active triangles where low-frequency modes have positive correlation $U_{uv} U_{uw} > 0$ to cancel the negative eigenvalues of $G$. Empirically on all tested circulants (`C12_{1,2}`, `C13_{4,5}`, `C16_{5,6}`, `C19_{6,7,8}`) and on the `C6-book`, optimal $\mu$ is **extremely sparse** (only 1–2 triangle orbits nonzero, concentrated on the shortest local active triangles).

### Corollary 5A (Exact Analytic Duals: Gap-Wedge & Support-Restricted Vertex-Link Spectral Bound) — **PROVED**
1. **Gap-Wedge Dual ($\mu \equiv 0$, $\gamma_{uv} = \frac{1}{2}((GXW)_{uv} + (GXW)_{vu})$):** Always satisfies $\mathcal{H}(0, \gamma) \succeq 0$ on all of $C^1$ via $\frac{1}{2}\mathbb{E}[G_{vw}W_{uv}W_{uw}\|u_{uv}+u_{uw}\|^2] \ge 0$, yielding $D \ge \frac{3}{2}\sigma^2 - Z$ (exact at $Z = 0$, shortfall $-Z$ when $Z > 0$).
2. **Support-Restricted Vertex-Link Spectral Bound ($\mu \equiv 0$):** For each vertex $u$, let $G^{(u)}_{vw} := W_{uv} G_{vw} W_{uw}$ on $\operatorname{supp}(G^{(u)}) := \{v \neq u : \sum_w x_w G^{(u)}_{vw} > 0\}$, and let $-\lambda_-(G^{(u)}_x) := \min(0, \lambda_{\min}(X^{1/2} G^{(u)} X^{1/2}|_{\operatorname{supp}(G^{(u)})}))$. Choosing $\gamma_{uv} = \frac{1}{2}(\lambda_-(G^{(u)}_x)\mathbf{1}_{v \in \operatorname{supp}(G^{(u)})} W_{uv} + \text{sym})$ yields
   $$\mathcal{C}(u) - (3a - 1)^2 \;\ge\; \frac{3}{4} g(1 - 2g) - \frac{1}{4} Z - \frac{3}{4}\sum_u x_u\,\lambda_-(G^{(u)}_x)\sum_{v \in \operatorname{supp}(G^{(u)})} x_v W_{uv}^2.$$
   - On **Rook $K_5 \square K_5$** ($\lambda_- = \frac{2}{25}$, mass $\frac{16}{25}$): gives $D \ge +0.038400 = +Z$ (matching exact `DualRow(0)`).
   - On **$2 \times K(\frac{1}{6}, \frac{1}{6}, \frac{1}{6})$** ($g = \frac{1}{3}$, $\lambda_- = \frac{1}{6}$, restricted support mass $\frac{1}{2}$ vs unrestricted $\frac{2}{3}$): gives $D \ge +\frac{1}{144} = +0.006944$ (matching exact `DualRow(0)` and `DualRowTri`!).
   - Closes all PSD gap kernels ($\lambda_- = 0$), all large line graphs ($\lambda_- \le 2/n$), and all Rook/Turán-block graphs where $\lambda_-(G^{(u)})$ is small.

### Theorem 7 (Mod-2 Coboundary / 2-Cycle Projection Theorem & Cohomological Barrier) — **PROVED + BARRIER**
For any binary scalar orientation $u_{ij} \in \{\pm 1\}$ on active edges ($W_{ij} \in \{0, 1\}$), $(\delta_1 u)_{ijk} \in \{\pm 1, \pm 3\}$ is odd. Setting $\varepsilon_{ijk} := \operatorname{sgn}((\delta_1 u)_{ijk}) \in \{\pm 1\}$ and $\chi_{ijk} := \frac{1}{2}((\delta_1 u)_{ijk} - \varepsilon_{ijk}) \in \{0, \pm 1\}$ (supported strictly on directed 3-cycles), we have $\delta_1 u = \varepsilon + 2\chi \perp Z_2(\Sigma(W)) = \ker(\delta_1^*)$, hence:
$$\Pi_{\ker(\delta_1^*)}(\chi) \;=\; -\frac{1}{2}\Pi_{\ker(\delta_1^*)}(\varepsilon), \qquad 2 T_3 \;=\; 6\|\chi\|_{2, w}^2 \;\ge\; \frac{3}{2}\big\|\Pi_{\ker(\delta_1^*)}(\varepsilon)\big\|_{2, w}^2.$$

**BARRIER (Exactness of $\varepsilon$ on $C_\infty^a$ and Regular Tournaments):**
For $C_\infty^a$ ($a > \frac{1}{3}$, where Vietoris–Rips complex $\Sigma(W) \simeq S^3$ has $H^1(\Sigma(W)) = 0$ and $u$ is 100% co-exact) and for every circulant regular tournament $K_n$, the sign 2-cochain $\varepsilon$ satisfies $\varepsilon_{ijk} = +1$ for all $i < j < k$, hence $\varepsilon = \delta_1(u_{\text{trans}}) \in \operatorname{im}(\delta_1)$ is **exact**, giving $\Pi_{\ker(\delta_1^*)}(\varepsilon) = 0$ identically (verified in Section 2 of the lab: `Z2_lb = 0.00000` on `C_infty(15)`, `C3_blowup`, `Circ13_step45`, and `RegTourn(9)`, whereas `Z2_lb = 0.00926 > 0` on `C4_blowup` where $H^1 = \mathbb{R} \neq 0$). Consequently, pure 2-cycle projection of $\varepsilon$ alone cannot yield a universal lower bound; any cohomological proof must couple the coboundary norm $\|\delta_1 u\|$ to the **box/divergence** constraints (precisely as Theorem 5 does!).

---

## Section 3. Engine 2 — Nonnegative-Kernel Correlation, Cut-Cone, & Variational Flow DATG

### 3.1 The Universal Subgraph 3-Vertex Correlation Theorem (Closes All Rook & Edge-Regular Graphs in 6 Lines!)

### Theorem 2 (Universal Subgraph 3-Vertex Correlation Theorem) — **PROVED**
For every feasible $(x, G, C)$ and every symmetric matrix $0 \le H = H^T \le G$, writing $q^H_{vw} := (HXH)_{vw}$, $Z(H) := \mathbb{E}[H_{vw} q^H_{vw}]$, and $K_4(H; G) := \mathbb{E}[H_{u_2 u_3} H_{u_1 u_2} H_{u_1 u_3} H_{z u_2} H_{z u_3} G_{u_1 z}] \le \mathbb{E}[H_{vw}(q^H_{vw})^2]$:
$$3\,\mathbb{E}\big[H_{vw}\,q^H_{vw}\,m_{vw}\big] \;\ge\; (3a - 1)\,Z(H) \;+\; \frac{3}{2}\,\mathbb{E}\big[H_{vw}\,(q^H_{vw})^2\big] \;-\; \frac{1}{2}\,K_4(H; G) \;\ge\; (3a - 1)\,Z(H) \;+\; \mathbb{E}\big[H_{vw}\,(q^H_{vw})^2\big],$$
with exact equality when $H = G$ upon adding the nonnegative terms $3\mathbb{E}[G_{u_1u_2}G_{u_2u_3}G_{u_3u_1}G_{u_3 z}C_{z u_1}C_{z u_2}] + \mathbb{E}[G_{u_1u_2}G_{u_2u_3}G_{u_3u_1}(C_{z u_1}C_{z u_2}C_{z u_3} + C_{u_1 z}C_{u_2 z}C_{u_3 z})]$.

**Proof (6 Lines).** For any $p_1, p_2, p_3 \in [0, 1]$, expanding $(1 - p_1)(1 - p_2)(1 - p_3)$ yields the exact multilinear cut-cone identity:
$$p_1 p_2 + p_2 p_3 + p_3 p_1 \;=\; (p_1 + p_2 + p_3 - 1) \;+\; (1 - p_1)(1 - p_2)(1 - p_3) \;+\; p_1 p_2 p_3.$$
Substitute $p_i = C_{u_i z}$ and $1 - C_{u_i z} = C_{z u_i} + G_{u_i z} \ge C_{z u_i} + H_{u_i z}$ (keeping $G_{u_1 z}$ in the 0-$C$ term so $G_{u_1 z} G_{u_2 z} G_{u_3 z} \ge G_{u_1 z} H_{u_2 z} H_{u_3 z}$):
$$C_{u_1 z}C_{u_2 z} + C_{u_2 z}C_{u_3 z} + C_{u_3 z}C_{u_1 z} \;\ge\; (C_{u_1 z} + C_{u_2 z} + C_{u_3 z} - 1) + G_{u_1 z} H_{u_2 z} H_{u_3 z} + \sum_{\text{cyc}} C_{z u_1} H_{u_2 z} H_{u_3 z}.$$
Multiply by $H_{u_1 u_2} H_{u_2 u_3} H_{u_3 u_1}$ and take $\mathbb{E}_{u_1, u_2, u_3, z}$:
- LHS $= 3\,\mathbb{E}[H_{vw} q^H_{vw} m_{vw}]$ by symmetry of $(u_1, u_2, u_3)$.
- First RHS term $= (3a - 1)\,Z(H)$ by $Cx = a\mathbf{1}$.
- Second RHS term $= K_4(H; G)$.
- Third RHS term $= 3\,\mathbb{E}[H_{u_2 u_3}(H_{u_1 u_2} H_{u_1 u_3})(H_{z u_2} H_{z u_3}) C_{z u_1}]$. Since the prefactor is **100% symmetric in $(u_1, z)$**, symmetrizing $u_1 \leftrightarrow z$ replaces $C_{z u_1}$ by $\frac{1}{2}(C_{z u_1} + C_{u_1 z}) = \frac{1}{2}(1 - G_{u_1 z})$ (which holds even on the diagonal $u_1 = z$ since $C_{ii} = \frac{1}{2}, G_{ii} = 0$!). This equals $\frac{3}{2}\mathbb{E}[H_{vw}(q^H_{vw})^2] - \frac{3}{2}K_4(H; G)$.
Combining $+K_4(H; G) - \frac{3}{2}K_4(H; G) = -\frac{1}{2}K_4(H; G) \ge -\frac{1}{2}\mathbb{E}[H_{vw}(q^H_{vw})^2]$ completes the proof. $\square$

### Corollary 2A & 2B (Instant Closure of Edge-Triangle-Regular Graphs & All Clique Cartesian Products) — **PROVED**
- **Corollary 2A (Edge-Triangle-Regular $G$):** If $q_{vw} = q_0 > 0$ is constant on all gap edges $G_{vw} > 0$, taking $H = G$ in Theorem 2 and dividing by $q_0$ gives
  $$3 S_{\text{in}} \;\ge\; \frac{3a - 1}{q_0} Z + Z \quad\Longrightarrow\quad D(C, x) \;\ge\; \frac{3a - 1}{q_0} Z \;\ge\; 0.$$
  This unconditionally proves the Coffee-Drop Cubic Theorem in 6 lines for **every Rook graph $K_m \square K_m$**, **every strongly regular graph**, **every edge-transitive graph**, **every $\vec{C}_3$ blow-up**, and **every symmetric complete tripartite graph $K(\delta, \delta, \delta)$**.
- **Corollary 2B (All Clique Cartesian Products / Hamming Graphs $K_{n_1} \square \dots \square K_{n_r}$):** Even when factor sizes $n_1, \dots, n_r$ are unequal (so $q_{vw}$ varies across edges!), every triangle of $G = K_{n_1} \square \dots \square K_{n_r}$ lies entirely within one coordinate fiber $H_\ell$. Partitioning $G = \sum_{\ell=1}^r H_\ell$ into edge-disjoint edge-triangle-regular fibers $H_\ell$ (with constant $q^{H_\ell} = q_\ell$) and summing Corollary 2A over $\ell = 1, \dots, r$ proves $3 S_{\text{in}} = \sum_\ell 3\mathbb{E}[H_\ell m] \ge \sum_\ell Z(H_\ell) = Z(G) \implies D \ge 0$!

### Theorem 3 (Complete $3$- and $4$-Partite Gap Graph Theorem) — **PROVED**
Let $G = K(A_1, \dots, A_r)$ be any complete $r$-partite gap graph with $r \in \{3, 4\}$, part measures $x_1, \dots, x_r > 0$, $S = \sum_{i=1}^r x_i \le 1$, complement $R$ of measure $1 - S$, and $g = S^2 - \sum_{i=1}^r x_i^2 \le \frac{1}{3}$ ($a = \frac{1-g}{2}$). Then for every feasible $C$:
$$3 S_{\text{in}} \;\ge\; \frac{3}{2}\,Z \quad\Longrightarrow\quad D(C, x) \;\ge\; \frac{1}{2}\,Z \;\ge\; 0.$$

**Proof (4 Lines).** First, $S \ge 2g$: indeed $g = S^2 - \sum_{i=1}^r x_i^2 \le \frac{r-1}{r} S^2 \le \frac{3}{4} S^2$ (for $r \le 4$), so $S < 2g$ would imply $S < \frac{3}{2} S^2 \implies S > \frac{2}{3} \implies g > \frac{S}{2} > \frac{1}{3}$, contradiction. Second, since $G = 0$ on $A_i \times A_i$, the average internal out-weight of $A_i$ is $\frac{1}{2} x_i$, so the average out-profile $p_i(z) := \mathbb{E}_{u \in A_i}[C_{uz}]$ on $R$ satisfies $\int_R p_i\,dx = a - \frac{x_i}{2}$. Third, by pairwise inclusion-exclusion $p_i p_j \ge p_i + p_j - 1$ on $R$ (measure $1 - S$):
$$m_{ij} \;\ge\; \int_R (p_i + p_j - 1)\,dx \;=\; 2a - \frac{x_i + x_j}{2} - (1 - S) \;=\; \left(\frac{S}{2} - g\right) + \frac{1}{2}\sum_{k \notin \{i, j\}} x_k \;\ge\; \frac{1}{2}\sum_{k \notin \{i, j\}} x_k.$$
Multiplying by $3 x_i x_j$ and summing over all ordered pairs $i \ne j$ gives $3 S_{\text{in}} \ge \frac{3}{2}\sum_{i \ne j}\sum_{k \notin \{i, j\}} x_i x_j x_k = \frac{3}{2} Z$. $\square$

### Theorem 6 (Exact Vertex-Link Min-Uncut / Cut-Cone Bound) — **PROVED**
For every feasible $(x, G, C)$, let $\operatorname{Uncut}(G^{(z)}) := \min_{a \in \{-1, +1\}^V} \frac{1}{2}\sum_{v, w} x_v x_w G_{vw} W_{zv} W_{zw}(1 + a_v a_w)$ be the minimum ordered uncut edge weight of $G^{(z)}$. Then:
$$D(C, x) \;\ge\; \frac{3}{2}\sigma^2 + \frac{3}{2}\,\mathbb{E}_z\big[\operatorname{Uncut}(G^{(z)})\big] - Z.$$
**Corollary 6A (PROVED):** For every $g$-regular graph $G$ with $g \le \frac{1}{5}$ ($a \ge \frac{2}{5}$) — or any $g$-regular graph satisfying $2\mathbb{E}[G q^2] \ge (5g - 1) Z$ — we have $D(C, x) \ge 0$.
*Proof:* Every triangle of $H = G^{(z)}$ contains at least one uncut edge, so $Z(H) \le 3\Delta(H)\operatorname{Uncut}(H) \le 3g\operatorname{Uncut}(H)$. Averaging over $z$ gives $\frac{3}{2}\mathbb{E}_z[\operatorname{Uncut}(G^{(z)})] \ge \frac{1}{2g}\mathbb{E}_z[Z(G^{(z)})] = \frac{1}{2g}((1 - 3g)Z + 3\mathbb{E}[Gq^2] - K_4(G)) \ge \frac{1 - 3g}{2g}Z + \frac{1}{g}\mathbb{E}[G q^2] \ge Z$ whenever $g \le \frac{1}{5}$ (or $2\mathbb{E}[Gq^2] \ge (5g - 1) Z$). $\square$

### BARRIER 1 — The $C_6$-Book Obstruction to Purely Local / Decoupled Bounds
Consider the **$C_6$-book graph**: a 6-cycle blow-up $A_0 - A_1 - \dots - A_5 - A_0$ (each $|A_i| = \frac{1-2\epsilon}{6}$, edge weight $0.96$ so $a \approx 0.34 > \frac{1}{3}$) plus two vertices $U_1, U_2$ of mass $\epsilon$ with a gap edge $U_1 U_2$ and gap edges from $U_1, U_2$ to $A_0 \cup A_2$.
1. On the book subgraph $B = K(A_0 \cup A_2, U_1, U_2)$ alone, a real partial digraph with a regular tournament on $A_0 \cup A_2$ achieves $3 S_{\text{in}}(B) < Z(B)$ (e.g. $1.20\epsilon^2 < 1.80\epsilon^2$ at $a = 0.35$). Hence local subgraph $m$-inequalities alone cannot prove $3 S_{\text{in}}(H) \ge Z(H)$ edge-by-edge on arbitrary subgraphs $H$.
2. Because $G \setminus \{U_1 U_2\}$ is bipartite, at $g = \frac{1}{3}$ we have $\frac{3}{2}\mathbb{E}_z[\operatorname{Uncut}(G^{(z)})] = 1.5\epsilon^2 < 2.0\epsilon^2 = Z$. Hence decoupled vertex-by-vertex Min-Uncut also fails.
3. **What crushes the $C_6$-book:** Global skew-symmetry + divergence coupling! In Section 3 of the lab, the exact Hodge dual of **both** `DualRow(0)` ($D \ge +0.03966$) and `DualRowTri` ($D \ge +0.03993$, only 2 active $\mu_{ijk} > 0$) crushes the $C_6$-book by $> 50 \times Z$! (On the $C_\infty$-book, Moon's tournament variance formula $2 T_3(S) = \frac{1}{4} - 3\operatorname{Var}_{s \in S}(d_S)$ additionally forces a direct tradeoff between small $T_3(S)$ and expanding $\bigcup_{s \in S} N^+(s)$.)

---

### 3.2 Variational Concavity, Global KKT System, and Free-$G$ Monotone Flows

Let $\mathcal{F}(x) := \{C \in [0, 1]^{n\times n} : C_{ii} = \frac{1}{2},\; C + C^T \le J,\; Cx = a(C)\mathbf{1},\; a(C) \ge \frac{1}{3}\}$.

### Theorem 8 (Exact Concavity of Tournament Completion & Radial Scaling) — **PROVED**
1. **Reduced Tournament-Completion Concavity:** Let $\Delta \ge 0$ be any balanced orientation of the gap graph $G$ ($\Delta + \Delta^T = G$, $\Delta x = \frac{g}{2}\mathbf{1}$; e.g. $\Delta = \frac{1}{2} G$ whenever $G$ is regular). Along the feasible straight-line completion $C(t) = C + t\Delta$ ($t \in [0, 1]$), the reduced Coffee-Drop functional $Q(t) := \frac{D(C + t\Delta)}{1 - t}$ is an **exact concave quadratic**:
   $$Q(t) \;=\; D(C) \;+\; B(\Delta)\,t \;-\; 2\,T_3(\Delta)\,t^2,$$
   where $B(\Delta) = 6\,\mathbb{E}[G_{vw} C_{vu} \Delta_{wu}] + 2Z$, $Q(1) = 3\,\mathbb{E}[G_{vw}((C+\Delta)X(C+\Delta)^T)_{vw}] \ge 0$, and $Q''(t) = -4\,T_3(\Delta) \le 0$.
2. **Strict Radial Concavity:** In the continuum / split-vertex limit ($x_i \to 0$), at every point with $D(C) \le 0$ and $a \in [\frac{1}{3}, \frac{1}{2}]$, radial scaling $C(s) = s\,C$ satisfies
   $$\left.\frac{d^2}{ds^2} D(s\,C)\right|_{s = 1} \;=\; 12\,T_3 - 18\,a^2 \;\le\; 6(6a^2 - 6a + 1) \;\le\; -2 \;<\; 0.$$

**Proof.** For $C(t) = C + t\Delta$, $G(t) = (1 - t)G$ and $Z(t) = (1 - t)^3 Z$, so Theorem 1(1) gives $Q(t) = 3 S_{\text{in}} + 6t\mathbb{E}[G_{vw} C_{vu}\Delta_{wu}] + 3t^2\mathbb{E}[G_{vw}\Delta_{vu}\Delta_{wu}] - (1 - 2t + t^2)Z$. Expanding $G_{uv} G_{vw} G_{wu} = \prod_{\text{cyc}}(\Delta_{uv} + \Delta_{vu})$ and grouping transitive triangles by sink gives the exact identity $Z = 2 T_3(\Delta) + 3\mathbb{E}[G_{vw}\Delta_{vu}\Delta_{wu}]$, so the $t^2$ coefficient is $3\mathbb{E}[G_{vw}\Delta_{vu}\Delta_{wu}] - Z = -2 T_3(\Delta) \le 0$. Statement (2) is direct differentiation of $2s^3 T_3 - (3as - 1)^2$. $\square$

### Theorem 9 (Global KKT System, Gap-Triangle Elimination for $a > \frac{3}{7}$, and Quadratic Test Bound) — **PROVED**
At any local minimizer $(x, C)$ of $D$ on $\mathcal{K}_n$ with $x_i > 0$ and $a \in (\frac{1}{3}, \frac{1}{2})$:
1. **Exact Edge & Vertex-Weight KKT Equations:** There exist $\lambda \in \mathbb{R}^n$ ($\sum_i x_i \lambda_i = 0$) and multipliers $\alpha_{ij} \ge 0$, $\beta_{ij} = \beta_{ji} \ge 0$ ($\alpha_{ij} C_{ij} = 0$, $\beta_{ij} G_{ij} = 0$) such that:
   $$P_{ji} + \lambda_i - (3a - 1) + \beta_{ij} - \alpha_{ij} = 0 \quad (\forall i \neq j), \qquad t_3(k) - T_3 + (C^T X \lambda)_k + (3a - 1)(d_k - g) = 0 \quad (\forall k),$$
   where $t_3(k) := (CXCXC)_{kk}$. In particular, $P_{ji} + \lambda_i \le 3a - 1$ on every edge $C_{ij} > 0$, and $P_{ji} + \lambda_i \ge 3a - 1$ on every gap $G_{ij} > 0$.
2. **KKT Gap-Triangle Elimination ($a > \frac{3}{7}$):** Summing $P_{ij} + P_{ji} + \lambda_i + \lambda_j \ge 2(3a - 1)$ over gap triangles $G_{uv} G_{vw} G_{wu}$, substituting Theorem 1(3) ($P_{ij} + P_{ji} = 1 - d_i - d_j + q_{ij} - m_{ij} - m^{\text{out}}_{ij}$), and applying Theorem 2 to **both** $m$ and $m^{\text{out}}$ cancels $3\mathbb{E}[G q^2]$ identically and yields
   $$\big(3 - 8(3a - 1) - 3g\big)Z - 3\,\mathbb{E}[G_{uv}G_{vw}G_{wu} d_u] + K_4(G) + 6\,\mathbb{E}[G_{uv}G_{vw}G_{wu}\lambda_u] \;\ge\; 0.$$
   For any regular KKT point ($d_u = g, \lambda_u = 0$), this reduces to $(5 - 12a)Z + K_4(G) \ge 0$; since $K_4(G) \le g Z = (1 - 2a)Z$, this gives $(6 - 14a)Z \ge 0$, forcing **$Z = 0$ for all $a > \frac{3}{7}$** (and all $a > \frac{5}{12}$ when $K_4(G) = 0$).
3. **Quadratic Feasible-Test Bound:** For any regular KKT point on $\mathcal{F}(x)$ (in the split-vertex limit), $C'_{ij} := \frac{1}{2} - \theta P_{ji}$ is feasible in $\mathcal{F}(x)$ for every $\theta \in [0, \min(1, \frac{1}{6a^2})]$. Testing $\langle \nabla D(C), C' - C\rangle \ge 0$ yields:
   $$D(C) \;\le\; a g - 2\theta\Big(\mathbb{E}[P_{ji}^2] - a^2(3a - 1)\Big) \;=\; a g - 2\theta\Big(\operatorname{Var}(P) + a^2(a^2 - 3a + 1)\Big).$$
   (Setting $\theta = 0$, i.e. $C' = \frac{1}{2} J$, holds even without regularity and gives $D(C) \le a g$, which already rules out the $\vec{C}_3$ blow-up since $D = \frac{2}{9} > \frac{1}{9} = ag$!)

### BARRIER 2 — Spurious Non-Uniform Interior KKT Point & Empirical Landscape
Running exact cubic-line-search Frank-Wolfe on $\mathcal{F}(x)$ ($a \ge \frac{1}{3}$) across 56 starts ($n = 6, 8, 10, 12$; 32 in preliminary sweeps + 24 in Section 4 of the lab) revealed:
- **Zero** uniform-$x$ starts ever stopped in the interior $\{a > \frac{1}{3}, Z > 0\}$: 100% exited directly to the two trivial boundaries $Z = 0$ or $a = \frac{1}{3}$.
- **BARRIER (Non-Uniform Fixed-$x$ KKT Point):** On fixed non-uniform $x = [0.0946, 0.1234, 0.0396, 0.1811, 0.1821, 0.3791]$ ($n=6$), Frank-Wolfe converged to an exact KKT stationary point (`FW gap = -4.26e-18`) with $a = 0.367312$, $Z = 3.04 \times 10^{-4} > 0$, $D = +0.026379 > 0$. However, this point has $\sigma^2 = 0.003704$, so **$3\sigma^2 = 36.5\,Z$** (closed in 1 line by Theorem 1(2)!). Across all 56 runs, **0/56** stalled in the unclosed interior $\{a > \frac{1}{3},\; 3\sigma^2 < Z\}$.

---

## Section 4. Roadmap to a Complete Universal Proof (Round 2 Priorities)

Everything now narrows to **two razor-sharp universal proof targets** — either one alone closes unrestricted `CH(3)`:

1. **OPEN TARGET 1 (Engine 1 — Universal Analytic Hodge Dual for Theorem 5) — CONJECTURED-PROMISING:**
   We have already proved `DualRow(0)` + `DualRowTri` exact duality (Theorem 5), exact closure at $Z = 0$ (Gap-Wedge Dual, $\mu = 0$), exact closure for low-$\lambda_-$ graphs (Support-Restricted Spectral Dual, $\mu = 0$), and empirical closure with sparse short-triangle $\mu$ on every non-trivial obstacle including the $C_6$-book.
   *Round 2 Goal:* Construct an **explicit analytic interpolation** $(\mu(G, W), \gamma(G, W))$ combining the Gap-Wedge operator (bipartite/antipodal part of $G$) with short active-triangle transfer $\mu_{uvw} > 0$ (or PSD/Spectral splitting $G = G_+ - G_-$ coupled with $\mu_u \circ W$) to prove $\mathcal{H}(\mu, \gamma)|_{\ker(\delta_0^*)} \succeq 0$ with cost $\le 3g(1-2g) - Z$ universally.

2. **OPEN TARGET 2 (Engine 2 — Closing $a \in (\frac{1}{3}, \frac{3}{7}]$ in Global KKT / Variational Elimination) — CONJECTURED-PROMISING:**
   By uniform vertex-splitting, it suffices to rule out a **global minimizer** $(x^*, C^*)$ of $D$ on the uniform continuum space with $a \in (\frac{1}{3}, \frac{3}{7}]$, $Z > 0$, $3\sigma^2 < Z$, and $D < 0$ (hence $2 T_3 < (3a - 1)^2$).
   *Round 2 Goal:* Theorem 9(2) only used $P_{ji} + \lambda_i \ge 3a - 1$ on gaps and ignored (a) the active-edge bound $P_{ji} + \lambda_i \le 3a - 1$ on $C_{ij} > 0$, (b) the assumption $D < 0$, (c) the vertex-weight KKT equation $t_3(k) - T_3 + (C^T X \lambda)_k + (3a-1)(d_k - g) = 0$, and (d) the second-order Hessian condition $\operatorname{tr}(\dot{C}X\dot{C}XCX) \ge \frac{3}{2}\dot{a}^2$ (which by Theorem 8(2) already has a **negative eigenvalue** along $\dot{C} = C$ whenever $D \le 0$!). Exploiting (a)–(d) together on a global minimizer with $Z > 0$ and $D < 0$ is the cleanest direct variational path to closing $a \in (\frac{1}{3}, \frac{3}{7}]$ and completing the full theorem.
