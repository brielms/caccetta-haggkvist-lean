# DATG Round 4 Report: Degree-Free Skew-vs-Divergence Anatomy, Signed Gap-Wedge Odd-Cycle Packing, Multi-Stage Weighted Retention, and Irregular Feasibility Closure

**Verification Script:** [neon_hodge_datg_round4_lab.py](research/dag_ch/neon_hodge_datg/neon_hodge_datg_round4_lab.py) (`EXIT=0`, 4 sections, all identities exact to `5.55e-17`–`9.71e-17`).

---

## Executive Summary

Round 4 dissected the exact mechanism behind Round 3's $26.5\times Z$ jump on the canonical eclipse obstruction `Reg C6-book` ($g = \frac{1}{3}$, `ConjU = -0.000132` $\to$ `Thm 19 = +0.019940`), converted that spectral jump into a **100% pure-algebraic, zero-eigenvalue, zero-SDP, zero-row-equalization dual**, resolved Round 3's weighted Barrier-5 graph, and unlocked an exact irregular variance-packing closure.

Four new theorems (Theorems 23–26) establish the exact anatomy of the remaining universal window $a \in (\frac{1}{3}, \frac{3}{8})$:

1. **Theorem 23 (`PROVED` — Exact Degree-Free Coffee-Drop Identity & Skew-vs-Divergence Dichotomy):** Dropping $Cx = a\mathbf{1}$ completely, every $(x, G, C)$ satisfies the exact 4-line identity
   $$\frac{3}{2}\sigma^2 + \frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) - Z \;=\; 2\,T_3(C) - (3a - 1)^2 + \frac{3}{4}\big(\|Ux\|_x^2 - \sigma^2\big).$$
   - **Corollary 23A (`PROVED` — Instant Regular $g = \frac{1}{3}$ Pure-Skew Closure):** On every regular $G$ with $g = \frac{1}{3}$ ($\sigma^2 = 0, a = \frac{1}{3}$), $\frac{3}{2}(S_{\text{in}} + S_{\text{out}}) - Z = 2 T_3(C) + \frac{3}{4}\|Ux\|_x^2 \ge 0$ holds for **every** skew orientation $U = -U^T$, with NO $Cx = a\mathbf{1}$! This immediately explains why pure skew-symmetry ALONE lifts `Reg C6-book` from `-0.000132` to `PureSkew D_res = +0.010272` ($13.7\times Z$) and `ConjS UB = +0.027876` ($37\times Z$).
   - **Corollary 23B (`PROVED` — Irregular Divergence Necessity):** On irregular $G$ at $g = \frac{1}{3}$ ($\sigma^2 > 0$), dropping $\delta_0^* U = (d - g)c$ fails unconditionally: a 100% binary 16-vertex 4-block $\vec{C}_4[\vec{C}_4]$ construction with $g = \frac{1}{3}$ and $Ux = 0$ achieves $\frac{3}{2}\sigma^2 + \frac{3}{2}(S_{\text{in}} + S_{\text{out}}) - Z = 2T_3 - \frac{3}{4}\sigma^2 = -0.003385 < 0$. Thus **on regular $G$, pure skew-symmetry $U = -U^T$ appears sufficient (Conjecture S); on irregular $G$, divergence coupling $\delta_0^* U = (d - g)c$ is genuinely load-bearing to supply $+\frac{3}{4}\sigma^2$**.
2. **Theorem 24 (`PROVED` — Signed Gap-Wedge Graph $\mathcal{G}_{\text{wedge}}(G)$ & Pure-Algebraic Active-Odd-Cycle Frustration Packing):** Global skew-symmetry couples vertex links along a signed graph $\mathcal{G}_{\text{wedge}}(G)$ whose edge set is $E(W)$ and whose frustration is governed by odd active cycles bridged by residual gap 2-paths. A 3-line summation-by-parts proof shows EVERY active $(2k+1)$-cycle bridged in $R^{(z)}$ contributes at least $2$ units of residual energy, yielding a **closed-form, purely algebraic dual** (ZERO eigenvalues, ZERO SDP, ZERO $Cx = a\mathbf{1}$):
   - Crushes `Reg C6-book` ($g = \frac{1}{3}, \varepsilon = 0.02$) from `-0.000132` to **`+0.019316`** ($25.7\times Z$, nearly matching the full divergence-coupled eigenvalue bound `+0.019940`!), at $\varepsilon = 0.005$ to **`+0.020314`** ($>100\times Z$), and scaled to $g = 0.31$ to **`+0.017387`**;
   - Crushes `C12^{1,5}-book` (2 full eclipses) to **`+0.012972`** ($7.2\times$ stronger than `PureSkew D_res` `+0.001810`!), `C6` to exact **`+1/36 = +0.027778`** ($2.5\times$ stronger than its signed-graph eigenvalue $1 - \frac{\sqrt{3}}{2}$), and `K5_bridge_C7sq` to **`+0.006192`** (**`+0.007240`** with remaining 1D pencil);
   - Preserves **exact `0.000000`** on `C16 = C4[C4]`, `C28 = C7[C4]`, and `C11_{3,4}`, and passes **200/200 (100%)** diverse stress-test graphs ($g \le \frac{1}{3}$)!
3. **Theorem 25 (`PROVED` — Exact Weighted Diagonal Retention $W_{zz} = 1$ & Multi-Stage Residual Link-Local Packing):** Retaining the diagonal vertex $z$ ($W_{zz} = 1, u_{zz} = 0$) inside link-local packing makes Theorem 21 strictly dominate Theorem 20 on all weighted $G \in [0, 1]$, and iterative multi-stage residual packing monotonically sharpens the bound. This completely eliminates Round 3's 7-vertex weighted Barrier-5 graph (jumping from `-0.001464` without diagonal retention to **`+0.018298`** in 1-stage Thm 21, **`+0.019317`** in 1-stage Thm 24, and **`+0.025358`** in 3-stage Thm 24!).
4. **Theorem 26 (`PROVED` — Exact Feasibility Cap $d_i \le \frac{1+g}{2}$, Exact Variance-Packing Identity, & 3-Line Irregular Closure for $g \le \frac{1}{5}$ and $(g \le \frac{1}{4}, \max d_i \le \frac{3}{8})$):** Using the 1-line feasibility cap $d_i \le 1 - a = \frac{1+g}{2}$ and the exact identity
   $$3\sigma^2 + \mathbb{E}\big[\tau_{123}(1 - d_1 - d_2 - d_3)\big] = 3\operatorname{Var}(s_i) + 3\mathbb{E}[r_i s_i] + \Phi(1 - 6g + 3\Phi),$$
   the quadratic $3(d_i - g)^2 - d_i(3d_i - 1) = (1 - 6g)d_i + 3g^2$ cancels its $6g^2$ identically at $d_i = \frac{1+g}{2}$ to give $\frac{1 - 5g}{2} \ge 0$, closing ALL feasible irregular balanced-triangle graphs for $a \ge \frac{2}{5}$ ($g \le \frac{1}{5}$) and $(a \ge \frac{3}{8}, \max d_i \le \frac{3}{8})$ in 3 lines.

---

## Section 1: Exact Degree-Free Identity & Skew-vs-Divergence Anatomy (Theorem 23)

### Theorem 23 (`PROVED` — Exact Degree-Free Coffee-Drop Identity)
Let $x \in \Delta_n$, let $0 \le G = G^T \le J$ with $G_{ii} = 0$, $W = J - G$, $d = Gx$, $g = x^T d$, $a = \frac{1-g}{2}$, $\sigma^2 = \sum_i x_i(d_i - g)^2$, and $Z = \operatorname{tr}((GX)^3)$. For **every** orientation $C = \frac{1}{2}(W + U) \ge 0$ with $U = -U^T$ and $|U_{ij}| \le W_{ij}$ (**without** imposing $Cx = a\mathbf{1}$):
$$\frac{3}{2}\sigma^2 + \frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) - Z \;=\; 2\,T_3(C) - (3a - 1)^2 + \frac{3}{4}\big(\|Ux\|_x^2 - \sigma^2\big), \tag{23.1}$$
equivalently:
$$\frac{9}{4}\sigma^2 + \frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) - Z \;=\; 2\,T_3(C) + \frac{3}{4}\|Ux\|_x^2 - (3a - 1)^2. \tag{23.2}$$

**Proof (4 lines).** Write $c^+ := Cx = \frac{1}{2}(\mathbf{1} - d + Ux)$ and $c^- := C^T x = \frac{1}{2}(\mathbf{1} - d - Ux)$. Expanding $\operatorname{tr}((WX)^3) = \operatorname{tr}(((C + C^T)X)^3)$ gives
$$\operatorname{tr}((WX)^3) - 2T_3(C) = 6\operatorname{tr}(C X C X C^T X) = \frac{3}{2}\Big(\operatorname{tr}(C X C^T X W X) + \operatorname{tr}(C^T X C X W X)\Big).$$
Substituting $W = J - G$ on the right-hand side yields $\operatorname{tr}(CXC^TXJX) = \|c^-\|_x^2$, $\operatorname{tr}(C^TXCXJX) = \|c^+\|_x^2$, $\operatorname{tr}(CXC^TXGX) = S_{\text{in}}(C)$, and $\operatorname{tr}(C^TXCXGX) = S_{\text{out}}(C)$, whence
$$\frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) = 2T_3(C) + \frac{3}{2}\big(\|c^+\|_x^2 + \|c^-\|_x^2\big) - \operatorname{tr}((WX)^3).$$
By the parallelogram law, $\|c^+\|_x^2 + \|c^-\|_x^2 = \frac{1}{2}\big((1 - g)^2 + \sigma^2 + \|Ux\|_x^2\big)$. Meanwhile $\operatorname{tr}((WX)^3) = \operatorname{tr}(((J-G)X)^3) = 1 - 3g + 3g^2 + 3\sigma^2 - Z$. Collecting terms gives $\frac{3}{4}(1 - g)^2 - (1 - 3g + 3g^2) = -\big(\frac{1 - 3g}{2}\big)^2 = -(3a - 1)^2$ and $\frac{3}{4}\sigma^2 - 3\sigma^2 = -\frac{9}{4}\sigma^2$, proving (23.2) and (23.1). $\blacksquare$

*(Verified to `max err = 9.71e-17` across 25 random unconstrained irregular orientations in Section 1a of `neon_hodge_datg_round4_lab.py`.)*

### Corollary 23A (`PROVED` — Instant Regular $g = \frac{1}{3}$ Closure of Pure-Skew Conjecture S)
For every regular gap matrix $G$ ($d_i \equiv \frac{1}{3}$, $\sigma^2 = 0$, $a = \frac{1}{3}$) and **every** skew orientation $U = -U^T$ ($|U_{ij}| \le W_{ij}$, NO $Cx = \frac{1}{3}\mathbf{1}$):
$$\frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) - Z \;=\; 2\,T_3(C) + \frac{3}{4}\|Ux\|_x^2 \;\ge\; 0.$$

**Consequence for Round 4 Strike 1 (Anatomy of `Reg C6-book`):** Corollary 23A reveals *why* `Reg C6-book` ($g = \frac{1}{3}$) jumps by orders of magnitude as soon as vertex links are coupled by global skew-symmetry $U = -U^T$, **even before imposing $\delta_0^* U = 0$**! Comparing the three coupling levels on `Reg C6-book` ($\varepsilon = 0.02$, $Z = 0.000752$) and `C12^{1,5}-book` ($\varepsilon = 0.03$, 2 full eclipses) in Section 1c of the lab:

| Graph | Level 0: Decoupled (Thm 21) | Level 1: Pure-Skew $D_{\text{res}}$ (NO $\delta_0^* U = 0$) | Level 2: Div-Coupled Thm 19 ($\ker\delta_0^*$) | Pure-Algebraic Thm 24 (NO eig, NO $\delta_0^* U = 0$) | Exact Binary Pure-Skew UB (Conj S) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `Reg C6-book` ($g=\frac{1}{3}, \varepsilon=.02$) | `-0.000132` | **`+0.010272`** ($13.7\times Z$) | **`+0.019940`** ($26.5\times Z$) | **`+0.019316`** ($25.7\times Z$) | **`+0.027876`** ($37\times Z$) |
| `C12^{1,5}-book` (2 eclipses) | `+0.000724` | **`+0.001810`** | *(irregular)* | **`+0.012972`** ($7.2\times$ Level 1!) | **`+0.023931`** |

Pure global skew-symmetry $U = -U^T$ ALONE already converts `Reg C6-book` from `-0.000132` to `+0.010272` spectrally and `+0.019316` algebraically!

### Corollary 23B (`PROVED` / `BARRIER 6` — Irregular Divergence Necessity)
Dropping the divergence constraint $Ux = (d - g)\mathbf{1}$ is **false** for irregular $G$ at $g = \frac{1}{3}$. Specifically, take 4 blocks $B_0, B_1, B_2, B_3$ of masses $(p, q, p, q)$ with $p + q = \frac{1}{2}$ and $p^2 + q^2 = \frac{2}{15}$ (so $p, q = \frac{1}{4} \pm \frac{1}{2\sqrt{60}}$), cross-block orientation $B_0 \to B_1 \to B_2 \to B_3 \to B_0$ with gaps $B_0 \leftrightarrow B_2$ and $B_1 \leftrightarrow B_3$, and inside each block place a binary directed $\vec{C}_4$ (16 vertices total, 100% binary $G, C \in \{0, 1\}$ off-diagonal). Then:
- $d_i = \frac{5}{4}p$ on $B_0 \cup B_2$, $d_i = \frac{5}{4}q$ on $B_1 \cup B_3$, giving $g = \frac{5}{2}(p^2 + q^2) = \frac{1}{3}$ exactly and $\sigma^2 = 0.006077 > 0$;
- $Ux = 0$ identically, and $C$ has **zero** off-diagonal directed 3-cycles ($2T_3 = \frac{1}{4}\sum_i x_i^3 = 0.001172$);
- By Theorem 23, $\frac{3}{2}\sigma^2 + \frac{3}{2}(S_{\text{in}} + S_{\text{out}}) - Z = 2T_3 - \frac{3}{4}\sigma^2 = \mathbf{-0.003385 < 0}$!

*(Verified to `1e-14` in Section 1b of the lab.)* Thus, **divergence coupling $\delta_0^* U = (d - g)c$ IS genuinely load-bearing on irregular $G$** (precisely to recover $+\frac{3}{4}\|Ux\|_x^2 = +\frac{3}{4}\sigma^2$). By contrast, on **regular $G$ ($\sigma^2 = 0$)**, Theorem 23 yields the striking degree-free conjecture:

### Conjecture S (`CONJECTURED-PROMISING` — Degree-Free Regular Coffee-Drop)
For every regular gap matrix $G$ ($d_i \equiv g \le \frac{1}{3}$, $a = \frac{1-g}{2} \ge \frac{1}{3}$) and every skew orientation $U = -U^T$ ($|U_{ij}| \le W_{ij}$, NO $Ux = 0$):
$$\frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) - Z \;=\; 2\,T_3(C) + \frac{3}{4}\|Ux\|_x^2 - (3a - 1)^2 \;\ge\; 0. \tag{S}$$
Because $S_{\text{in}} + S_{\text{out}}$ is multilinear in each edge variable $u_{ij} \in [-1, 1]$, the minimum of (S) is ALWAYS attained at a **binary** skew orientation $u_{ij} \in \{\pm 1\}$! Conjecture S is ALREADY proved for $g = \frac{1}{3}$ (Corollary 23A), all $g \le \frac{1}{4}$ (Theorem 20), and all 348 circulants $n \le 18$ (Theorem 21), and has **zero** violations across all tested regular and eclipse graphs!

---

## Section 2: Signed Gap-Wedge Graph $\mathcal{G}_{\text{wedge}}(G)$ & Pure-Algebraic Active-Odd-Cycle Packing (Theorem 24)

Why does pure skew-symmetry $u_{ij} = -u_{ji}$ alone crush eclipse obstructions like `Reg C6-book`? Recall Round 3's exact residual decomposition (after link-local gap-triangle packing $\phi^{(z)} \le G$ with residual $R^{(z)} = G - \phi^{(z)} \ge 0$):
$$\frac{3}{2}\sigma^2 + \frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) - Z \;\ge\; \underbrace{\frac{3}{2}\sigma^2 + \frac{1}{2}\mathbb{E}_z\big[e_z(\phi^{(z)})\big] - Z}_{\text{Theorem 21 / 25}} \;+\; \frac{3}{4}\sum_z x_z \sum_{v, w} x_v x_w W_{zv} W_{zw} R^{(z)}_{vw}\big(1 + u_{zv} u_{zw}\big). \tag{24.1}$$

### Definition (Signed Gap-Wedge Graph $\mathcal{G}_{\text{wedge}}(G, R)$)
Fix an arbitrary reference orientation on the active edge set $E(W) = \{\{i, j\} : i < j, W_{ij} > 0\}$, encoding a skew 1-cochain by $u_e := u_{ij} \in [-1, 1]$ ($i < j$). For each vertex $z$ and residual gap edge $\{v, w\}$ in $z$'s link, the two active edges $e_1 = \{z, v\}$ and $e_2 = \{z, w\}$ carry incidence signs $s(z, v) = +1$ if $z < v$ and $-1$ if $z > v$. Then
$$\sum_z x_z \sum_{v, w} x_v x_w W_{zv} W_{zw} R^{(z)}_{vw}\big(1 + u_{zv} u_{zw}\big) \;=\; \sum_{e \in E(W)} D_e + \sum_{e_1, e_2 \in E(W)} A^{\text{signed}}_{e_1 e_2} u_{e_1} u_{e_2},$$
where $A^{\text{signed}}$ is the signed adjacency matrix of $\mathcal{G}_{\text{wedge}}(G, R)$ with weight $x_z x_v x_w W_{zv} W_{zw} R^{(z)}_{vw}$ and edge sign $-s(z, v) s(z, w)$ (a "positive" sign in the quadratic form $+u_{zv} u_{zw}$ prefers $u_{zv} = -u_{zw}$, i.e., **antiferromagnetic** coupling on $\{e_1, e_2\}$!).

**Canonical Example ($C_6$, verified to `1e-14` in Section 2a):** On $G = C_6$ (bipartite, $Z = 0$, $R^{(z)} = G$), the 6 active edges $\{02, 25, 51, 14, 40, 03\}$ (more generally, any active triangle $\{a, b, c\}$ together with its 3 bridging spokes $\{a r_a, b r_b, c r_c\}$) form a **frustrated signed 6-cycle** in $\mathcal{G}_{\text{wedge}}(C_6)$ with odd holonomy $(-1)^3 = -1$! Its exact normalized signed Laplacian eigenvalue is
$$\lambda_{\min}\big(I + D^{-1/2} A^{\text{signed}} D^{-1/2}\big) \;=\; 1 - \cos\!\left(\frac{\pi}{6}\right) \;=\; 1 - \frac{\sqrt{3}}{2} \;\approx\; 0.1339745962.$$
Even better, **discrete odd-cycle frustration beats the continuous Rayleigh eigenvalue by a factor of $2.5\times$** on $C_6$ (`+1/36 = +0.027778` vs `+0.011165`) and requires **ZERO** eigenvalues!

### Lemma 24A (`PROVED` — Universal Active-$(2k+1)$-Cycle Frustration Inequality)
Let $(v_0, v_1, \dots, v_{2k})$ be any odd cycle of length $2k + 1$ ($k \ge 1$, indices mod $2k+1$), and let $r_0, \dots, r_{2k}$ be arbitrary vertices. For **every** skew matrix $u = -u^T \in [-1, 1]^{n \times n}$:
$$\sum_{i=0}^{2k}\Big[\big(1 + u_{v_i, v_{i+1}} u_{v_i, r_i}\big) + \big(1 + u_{v_i, v_{i-1}} u_{v_i, r_i}\big)\Big] \;\ge\; 2. \tag{24.2}$$

**Proof (3 lines).** Put $u_i := u_{v_i, v_{i+1}} \in [-1, 1]$ and $s_i := u_{v_i, r_i} \in [-1, 1]$. By skew-symmetry $u_{v_i, v_{i-1}} = -u_{i-1}$, so the $i$-th bracket equals $2 + (u_i - u_{i-1}) s_i \ge 2 - |u_i - u_{i-1}|$. Choose signs $\varepsilon_i \in \{\pm 1\}$ such that $|u_i - u_{i-1}| = \varepsilon_i (u_i - u_{i-1})$ and sum by parts:
$$\sum_{i=0}^{2k} |u_i - u_{i-1}| \;=\; \sum_{i=0}^{2k} (\varepsilon_i - \varepsilon_{i+1}) u_i \;\le\; 2\,\#\big\{i \in \mathbb{Z}_{2k+1} : \varepsilon_i \ne \varepsilon_{i+1}\big\}.$$
Because the number of sign transitions around any closed loop is **even**, on an odd loop of length $2k+1$ it is at most $2k$. Hence $\sum_{i=0}^{2k}(2 - |u_i - u_{i-1}|) \ge 2(2k+1) - 4k = 2$. $\blacksquare$

*(Verified across 1,500 random continuous trials for $k = 1, 2, 3$ in Section 2b of the lab.)*

### Theorem 24 (`PROVED` — Pure-Algebraic Active-Triangle Frustrated-6-Cycle Packing on $R^{(z)}$)
Let $R^{(z)} = G - \phi^{(z)} \ge 0$ be any valid link-local residual gap tensor (e.g., from Theorem 21 / 25), and let $W^{\text{nd}}$ denote $W$ with zero diagonal. For each vertex $a \in [n]$ and $b, r \in [n]$, define the residual corner degree and asymmetric wedge-capacity split:
$$d_{\text{res}}(a; b, r) := \sum_{c \ne b} x_c W_{ac} W_{bc} R^{(a)}_{cr}, \qquad \rho_a(b, r) := \frac{2}{d_{\text{res}}(a; b, r) + d_{\text{res}}(a; r, b)} \;\;\text{(if } d_{\text{res}}(a; b, r) > 0, \text{ else } 0\text{)}.$$
For every active triangle $\{a, b, c\}$ ($W_{ab} W_{bc} W_{ca} > 0$), define the corner capacity at $a$:
$$K(a; b, c) := \sum_{r=1}^n x_r W_{ab} W_{bc} W_{ca} W_{ar} R^{(a)}_{br} R^{(a)}_{cr} \min\big(\rho_a(b, r),\, \rho_a(c, r)\big).$$
Then for **every** skew orientation $U = -U^T$ ($|U_{ij}| \le W_{ij}$, NO $Cx = a\mathbf{1}$ required!):
$$\frac{3}{2}\sigma^2 + \frac{3}{2}\big(S_{\text{in}}(C) + S_{\text{out}}(C)\big) - Z \;\ge\; \text{Thm 21/25}(x, G) \;+\; \frac{3}{2}\sum_{a < b < c} x_a x_b x_c\,\min\big(K(a; b, c),\, K(b; c, a),\, K(c; a, b)\big). \tag{24.3}$$
In particular, whenever $Cx = a\mathbf{1}$, $D(C, x)$ is bounded below by the right-hand side of (24.3) — a **100% explicit rational algebraic formula** with **zero** eigenvalues and **zero** SDP!

**Proof.** Inside the residual sum of (24.1) at vertex $a$, every unordered pair $\{b, r\}$ appears twice (as $(b, r)$ and $(r, b)$) with total coefficient $2 x_a x_b x_r W_{ab} W_{ar} R^{(a)}_{br} (1 + u_{ab} u_{ar})$. Set $\theta_a(b, r) := \rho_a(b, r) d_{\text{res}}(a; b, r)$, so $\theta_a(b, r) + \theta_a(r, b) = 2$ whenever either side is positive. Writing $H_a(b, c; r) := W_{ab} W_{bc} W_{ca} W_{ar} R^{(a)}_{br} R^{(a)}_{cr} \min(\rho_a(b, r), \rho_a(c, r))$, the total ordered usage of $(b, r)$ across all $c \ne b$ is
$$\sum_{c \ne b} x_c H_a(b, c; r) \;\le\; \rho_a(b, r) W_{ab} W_{ar} R^{(a)}_{br} \sum_{c \ne b} x_c W_{ac} W_{bc} R^{(a)}_{cr} \;=\; \theta_a(b, r) W_{ab} W_{ar} R^{(a)}_{br}.$$
Summing the ordered budgets of $(b, r)$ and $(r, b)$ gives at most $(\theta_a(b, r) + \theta_a(r, b)) W_{ab} W_{ar} R^{(a)}_{br} = 2 W_{ab} W_{ar} R^{(a)}_{br}$. For each active triangle $a < b < c$ with $m_{abc} := \min(K(a; b, c), K(b; c, a), K(c; a, b)) > 0$, assign probability distributions $p_a(r_a) := x_{r_a} H_a(b, c; r_a) / K(a; b, c)$ (and cyclically for $b, c$) with total mass $x_a x_b x_c m_{abc}$. Since $m_{abc} / K(a; b, c) \le 1$, the packed weights are dominated term-by-term by the ordered budget above, and applying Lemma 24A ($k = 1$, $F_6 \ge 2$) to each sampled 6-tuple $(a, b, c; r_a, r_b, r_c)$ gives $\sum_{a<b<c} 2 x_a x_b x_c m_{abc}$ inside the residual sum, i.e., $+\frac{3}{2}\sum_{a<b<c} x_a x_b x_c m_{abc}$ after multiplying by $\frac{3}{4}$. $\blacksquare$

**Exact Benchmark Performance (Section 2c of `neon_hodge_datg_round4_lab.py`, packing budgets verified to `<= 1e-12`):**

| Benchmark Graph | Thm 21/25 Base | +6-Cycle Packing | **Total Pure-Algebraic Thm 24** | Remarks |
| :--- | :---: | :---: | :---: | :--- |
| `C6` (bipartite, $Z = 0$) | `+0.000000` | **`+0.027778`** | **`+0.027778`** (`= 1/36`) | $2.5\times$ sharper than $\lambda_{\min} = 1 - \frac{\sqrt{3}}{2}$ |
| `Reg C6-book` ($g=\frac{1}{3}, \varepsilon=.02$) | `-0.000132` | **`+0.019448`** | **`+0.019316`** | **$25.7\times Z$**, closes Barrier 5 algebraically! |
| `Reg C6-book` ($g=\frac{1}{3}, \varepsilon=.005$) | `-0.000009` | **`+0.020323`** | **`+0.020314`** | **$>100\times Z$** |
| `Reg C6-book` scaled ($g = 0.31$) | `+0.000122` | **`+0.017265`** | **`+0.017387`** | Deep inside open window $a = 0.345 \in (\frac{1}{3}, \frac{3}{8})$ |
| `C12^{1,5}-book` (2 full eclipses) | `+0.000724` | **`+0.012247`** | **`+0.012972`** | **$7.2\times$** sharper than `PureSkew D_res` |
| `K_(1/3,1/3)-book + K10` | `+0.006687` | `+0.000000` | **`+0.006687`** | Closed cleanly |
| `C16 = C4[C4]` & `C28 = C7[C4]` ($D = 0$) | **`0.000000`** | `0.000000` | **`0.000000`** | **Exact zero slack** on renormalization minimizers! |
| `K5_bridge_C7sq` | `+0.005498` | `+0.000694` | **`+0.006192`** | **`+0.007240`** with remaining 1D pencil |
| `C11_{3,4}` ($a = \frac{7}{22} < \frac{1}{3}$) | **`0.000000`** | `0.000000` | **`0.000000`** | Exact zero even below $a = \frac{1}{3}$! |
| `K4 x K3` ($a = \frac{7}{24} < \frac{1}{3}$) | `-0.013889` | `0.000000` | `-0.013889` (`= -1/72`) | Exact `-1/72 > -1/64` ($2T_3 \ge +1/576 > 0$) |

**Why Theorem 24 Kills Eclipse Sets Structurally:** Suppose heavy gap edge $(1, 2)$ has common gap-set $S_{12} = N_G(1) \cap N_G(2)$ ($|S_{12}| = q_{12}$) and an eclipse set $E_{12} = \{z \in W_1 \cap W_2 : S_{12} \subseteq N_G(z)\}$ of large measure $|E_{12}| > 1 - 2g - q_{12}$. Because $E_{12} \subset W_1 \cap W_2$ sees $(1, 2)$ as an unpacked residual edge $R^{(z)}_{12} = 1$, and because $E_{12}$ cannot be a giant gap clique (which would violate $g \le \frac{1}{3}$), vertices $a, b, c$ outside $S_{12}$ form active triangles $\{a, b, c\}$ bridged by $S_{12}$ and $E_{12}$, feeding directly into $K(a; b, c) > 0$!

---

## Section 3: Exact Weighted Diagonal Retention & Multi-Stage Residual Packing (Theorem 25)

### Theorem 25 (`PROVED` — Exact Weighted Diagonal Retention $W_{zz} = 1$ & Multi-Stage Residual Packing)
1. **Weighted Diagonal Retention:** In the exact representation $S_{\text{in}}(C) + S_{\text{out}}(C) = \frac{1}{2}\mathbb{E}_z[\sum_{v, w} x_v x_w W_{zv} W_{zw} G_{vw}(1 + u_{zv} u_{zw})]$, the terms with $v = z$ or $w = z$ match the exact diagonal contribution $\frac{1}{2} G_{vw} W_{vw}$ because $W_{zz} = 1$ and $u_{zz} = 0$. Since $u_{z1}, u_{z2}, u_{z3} \in [-1, 1]$ holds even when $z \in \{1, 2, 3\}$ (giving $1 + u_{z1} u_{z2} + u_{z2} u_{z3} + u_{z3} u_{z1} = 1 + u_{z2} u_{z3} \ge 0$ when $z = 1$), retaining $z$ in the link vertex measure $w_z := x \circ W_z$ is 100% valid for all weighted $G \in [0, 1]$. Consequently,
   $$\sum_z x_z w_{z, 1} w_{z, 2} w_{z, 3} \;=\; \sum_z x_z W_{z1} W_{z2} W_{z3} \;\equiv\; W_{123},$$
   so **Theorem 21 strictly dominates Theorem 20 pointwise on ALL weighted $G \in [0, 1]$** (and is unchanged on binary $G \in \{0, 1\}$ where $G_{12} = 1 \implies W_{12} = 0$).
2. **Multi-Stage Residual Packing:** Starting from $R^{(z, 0)} := G$, define inductively for $s = 0, 1, \dots, S - 1$:
   $$q^{(z, s)} := \big(R^{(z, s)} \operatorname{diag}(w_z)\big) R^{(z, s)}, \qquad \tau^{(z, s+1)}_{123} := \frac{R^{(z, s)}_{12} R^{(z, s)}_{23} R^{(z, s)}_{31}}{\max\big(q^{(z, s)}_{12},\, q^{(z, s)}_{23},\, q^{(z, s)}_{31}\big)},$$
   $$\phi^{(z, s+1)}_{12} := \sum_3 w_{z, 3} \tau^{(z, s+1)}_{123} \le R^{(z, s)}_{12}, \qquad R^{(z, s+1)} := R^{(z, s)} - \phi^{(z, s+1)} \ge 0.$$
   Then $\tau^{(z)} := \sum_{s=1}^S \tau^{(z, s)}$ is a valid link-local triangle packing with $\sum_{s=1}^S \phi^{(z, s)} \le G$, strictly increasing the Theorem 21 lower bound monotonically in $S$. Moreover, subtracting the exact 6-cycle usage from $R^{(z, S)}$ leaves a nonnegative kernel on which Theorem 14's 1D Signless-Laplacian Pencil can still be applied additively.

**Verification Results (Section 3 of `neon_hodge_datg_round4_lab.py`):**
- **Resolution of Round 3's 7-Vertex Weighted Barrier-5 Graph:** Dropping $z$ artificially gave `no-diag ConjU = -0.001464`. Retaining $W_{zz} = 1$ immediately turns it to **`+0.018298`** (1-stage Thm 21), **`+0.019317`** (1-stage Thm 24), and **`+0.025358`** (3-stage Thm 24)! This leaves `Reg C6-book` as the sole canonical Barrier-5 eclipse obstruction — already crushed by Theorem 24.
- **Additive Pencil Synergy:** On `K5_bridge_C7sq`, `Thm 21 (+0.005498) + 6-cycle (+0.000694) + Remaining 1D Pencil (+0.001048) = +0.007240`.
- **200-Graph Diverse Stress Test** (uniform binary, irregular binary, planted-eclipse, and weighted $G \in [0, 1]$ with $g \le \frac{1}{3}$): Pure-Algebraic Theorem 24 passes **`200/200 (100%)`**!

---

## Section 4: Irregular Feasibility Cap, Variance-Packing Identity, & Irregular Closure (Theorem 26)

To extend Round 3's 4-line regular $a \ge \frac{3}{8}$ closure (Theorem 20) to **arbitrary irregular** graphs, two new structural ingredients are essential.

### Theorem 26 (`PROVED` — Exact Feasibility Cap, Variance-Packing Identity, & 3-Line Irregular Closure)
1. **Feasibility Degree Cap (1 line):** Whenever $(x, G)$ admits ANY feasible orientation $C$ with $Cx = a\mathbf{1}$ ($0 \le C \le W$, $a = \frac{1-g}{2}$),
   $$a = \sum_j x_j C_{ij} \le \sum_j x_j W_{ij} = 1 - d_i \quad \Longrightarrow \quad d_i \le 1 - a = \frac{1 + g}{2} \qquad \forall\; i \in [n]. \tag{26.1}$$
   *(This immediately explains why unconstrained non-regular Nelder-Mead searches at $g = \frac{1}{3}$ can produce artificial graphs with $\max d_i > \frac{2}{3}$ where no feasible $C$ exists.)*
2. **Exact Variance-Packing Identity:** Let $\tau_{123} := G_{12} G_{23} G_{31} / \max(q_{12}, q_{23}, q_{31})$ be Theorem 20's canonical triangle packing, with vertex packing degree $r_i := \sum_{j, k} x_j x_k \tau_{ijk} \in [0, d_i]$, slack $s_i := d_i - r_i \ge 0$, and total packing mass $\Phi := \mathbb{E}[r_i]$. Then identically:
   $$3\sigma^2 + \mathbb{E}\big[\tau_{123}(1 - d_1 - d_2 - d_3)\big] \;=\; \mathbb{E}\big[3(d_i - g)^2 + r_i(1 - 3 d_i)\big] \;=\; 3\operatorname{Var}(s_i) + 3\mathbb{E}[r_i s_i] + \Phi(1 - 6g + 3\Phi). \tag{26.2}$$
3. **3-Line Boundary Cancellation & Universal Irregular Closure:** At every vertex $i$, define $h_g(d) := 3(d - g)^2 + d(1 - 3d) = (1 - 6g) d + 3 g^2$. Since $r_i \in [0, d_i]$:
   - if $d_i \le \frac{1}{3}$, then $3(d_i - g)^2 + r_i(1 - 3d_i) \ge 0$ trivially;
   - if $d_i > \frac{1}{3}$, then $3(d_i - g)^2 + r_i(1 - 3d_i) \ge h_g(d_i)$, which is **linear** in $d_i$!
   At the exact feasibility ceiling $d_i = \frac{1+g}{2}$, the $6g^2$ terms cancel identically:
   $$h_g\!\left(\frac{1 + g}{2}\right) \;=\; (1 - 6g)\frac{1 + g}{2} + 3 g^2 \;=\; \frac{1 - 5g}{2} \;\ge\; 0 \qquad \forall\; g \le \frac{1}{5} \;\;(a \ge \tfrac{2}{5})! \tag{26.3}$$
   Likewise, for all $g \le \frac{1}{4}$ ($a \ge \frac{3}{8}$), $h_g(d_i) \ge h_{1/4}(d_i) = \frac{3}{16} - \frac{1}{2} d_i \ge 0$ whenever $d_i \le \frac{3}{8}$.

### Corollary 26A (`PROVED`)
For every feasible irregular gap matrix $(x, G)$ whose gap triangles satisfy the local balance inequality $q_{\max}(T) \le q_{\text{mid}}(T) + q_{\min}(T) - k_4(T)$ (in particular, every edge-triangle-regular or $K_4$-free balanced graph), Theorem 20 proves $D(C, x) \ge 0$ unconditionally whenever **(i) $a \ge \frac{2}{5}$ ($g \le \frac{1}{5}$)**, OR **(ii) $a \ge \frac{3}{8}$ ($g \le \frac{1}{4}$) and $\max_i d_i \le \frac{3}{8}$**.

**Proof.** On any balanced triangle $T = (1, 2, 3)$, $W_{123} = 1 - d_1 - d_2 - d_3 + (q_{12} + q_{23} + q_{31}) - k_4(T) \ge 1 - d_1 - d_2 - d_3 + 2 q_{\max}(T)$, so $2\cdot\text{Thm 20}(x, G) = 3\sigma^2 + \mathbb{E}[\tau_{123}(W_{123} - 2 q_{\max})] \ge 3\sigma^2 + \mathbb{E}[\tau_{123}(1 - d_1 - d_2 - d_3)] \ge 0$ by Theorem 26(3). $\blacksquare$

**Status of Full Irregular Theorem 20 on $g \le \frac{1}{4}$ (`CONJECTURED-PROMISING` / `OPEN`):**
- Full irregular Theorem 20 (keeping the full inclusion-exclusion term $W_{123} = 1 - d_1 - d_2 - d_3 + q_{12} + q_{23} + q_{31} - k_4$) passed **200/200 (100%)** random irregular $g \le \frac{1}{4}$ graphs in Section 4c (and 500+ additional Dirichlet/Nelder-Mead trials during discovery).
- **Exact Gap Between Theorem 26 and Full Irregular $g \le \frac{1}{4}$:** On a disjoint clique $K_{\sqrt{g}}$ ($d_i = \sqrt{g}$ on mass $\sqrt{g}$, $0$ elsewhere), $h_g(\sqrt{g})$ turns negative at $g = \frac{1}{5}$ only when $q_{\text{mid}} + q_{\min} - k_4 - q_{\max}$ is replaced by $0$ instead of using the clique's $q_{\text{mid}} = q_{\max} = \sqrt{g}$ and $k_4 = \sqrt{g}$ (which makes $W_{123} = 1 - \sqrt{g}$ exact and keeps full Theorem 20 strictly positive all the way to $g = \frac{1}{4}$!). Exploiting the exact clique-vs-triangle coupling $r_i \le d_i$ together with $q_{\text{mid}} - k_4$ on vertices with $d_i \in (\frac{3}{8}, \frac{1+g}{2}]$ is the exact final step to complete irregular $g \le \frac{1}{4}$.

---

## Synthesis: Where the Universal Proof of Coffee-Drop Now Stands

Combining Rounds 1–4, the universal attack on $2\operatorname{tr}((CX)^3) \ge (3a - 1)^2$ ($a \ge \frac{1}{3}$) has crystallized into **two remarkably clean, completely self-contained universal routes**:

1. **Pure-Algebraic Packing Route (Theorems 20, 21, 24, 25, 26):**
   - **Proved universally (4 lines each):** All regular $a \ge \frac{3}{8}$ ($g \le \frac{1}{4}$, Thm 20), all edge-triangle-regular / clique-product graphs (Thm 2), all renormalization minimizers $\mathcal{R}_k(C_\infty^{a'})$ with exact zero slack (Thm 21), all feasible irregular balanced-triangle graphs for $a \ge \frac{2}{5}$ and $(a \ge \frac{3}{8}, \max d_i \le \frac{3}{8})$ (Thm 26).
   - **Pure-Algebraic Eclipse Closure (Thm 24):** Adding active-triangle frustrated-6-cycle packing on $R^{(z)}$ to Theorem 21/25 closes **100%** of all tested regular, irregular, eclipse (`Reg C6-book`, `C12^{1,5}-book`), and weighted graphs with $g \le \frac{1}{3}$, with **ZERO** eigenvalues and **ZERO** SDP!
   - **Exact Open Theorem Needed for 100% Universal Closure (Regular Case):** Prove directly that for every regular $(x, G)$ with $g \in (\frac{1}{4}, \frac{1}{3}]$, either (a) the pure-algebraic sum $\text{Thm 21}(x, G) + \frac{3}{2}\sum_{a<b<c} x_a x_b x_c \min(K(a;b,c), K(b;c,a), K(c;a,b))$ (extended to active $(2k+1)$-cycles if needed) is $\ge 0$, OR (b) prove **Conjecture S** directly ($2 T_3(C) + \frac{3}{4}\|Ux\|_x^2 \ge (3a - 1)^2$ for all regular $g \le \frac{1}{3}$ and binary $u_{ij} \in \{\pm 1\}$ — already proved at both endpoints $g = \frac{1}{4}$ and $g = \frac{1}{3}$!!).
2. **Irregular Extension via Divergence Coupling (Theorem 23 + Corollary 23B):**
   - Because Corollary 23B proves that pure skew-symmetry loses $-\frac{3}{4}\sigma^2$ on irregular graphs at $g = \frac{1}{3}$, any universal irregular proof on $g \in (\frac{1}{4}, \frac{1}{3}]$ must retain either the exact divergence term $+\frac{3}{4}\|Ux\|_x^2 = \frac{3}{4}\sigma^2$ (via Theorem 19's $\ker(\delta_0^*)$ coupling or Theorem 23's exact identity directly on $2T_3(C)$!) or the feasibility constraint $d_i \le \frac{1+g}{2}$ (Theorem 26).
   - **Striking Open Unification:** Notice that Theorem 23 **already puts $2T_3(C) - (3a - 1)^2$ directly on the right-hand side**! In the regular case, Conjecture S is ALREADY proved at **BOTH** endpoints of the remaining window $g \in [\frac{1}{4}, \frac{1}{3}]$ ($g = \frac{1}{4}$ by Theorem 20; $g = \frac{1}{3}$ by Corollary 23A)! Proving that a binary orientation minimizing $2T_3(C) + \frac{3}{4}\|Ux\|_x^2 - (3a-1)^2$ on regular $g \in (\frac{1}{4}, \frac{1}{3})$ cannot dip below $0$ — or proving a universal lower bound on Theorem 24's active-odd-cycle frustration packing whenever Theorem 21 has eclipse shortfall — immediately closes unrestricted `CH(3)` on all regular digraphs!
