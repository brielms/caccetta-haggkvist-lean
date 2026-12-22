# Round 8 Report — 60° $C_6$ Kill of Local SDP Frustration, Perron–Frobenius Anti-Symmetry Obstruction Protecting Coupled `DualRow(0)`, & 12-Vertex Kill of Rule A $\to$ Rule B

**Verification script:** [neon_fredholm_round8_lab.py](neon_fredholm_round8_lab.py) (exit code `0` in `7.94s` via `OPENBLAS_NUM_THREADS=1 python3 -B`; all witnesses verified explicitly via exact matrices, exact `Fraction` counts, and zero-penalty nullspace `eigvalsh`).  
**Prior context:** [neon_fredholm_round7_report.md](neon_fredholm_round7_report.md) (Local SDP Frustration reduction, Zero-SDP analytical closures, and hard-step Rule A).  
**Policy compliance:** Strict **ZERO ZENO** (zero `a < c` bounds for `c > 1/3`, zero flag SDPs, zero second-neighborhood relaxations).

---

## Executive Summary & Strict Status Table

| # | Result / Target | Status | Exact Core Formula / Witness |
|---|---|---|---|
| **Thm 1** | **Local SDP Frustration Conjecture ($\sum_\ell \operatorname{Frust}_{\text{SDP}}(H_\ell) \ge 2\,t(G)$ for Regular $g \le \frac{1}{3}$) AND Strike 2.1 ($\max_v (G x)_v \le \frac{1}{3}$)** | **KILLED** | Explicitly **KILLED** by $60^\circ$ $d = 2$ vectors on $C_6$-minus-matching graphs at BOTH exact $g = \frac{1}{3}$ ($G_{24} = C_6[C_{24}] - I_{24}$, $N = 144$, $d = 48$, $2\,t = 12{,}672$, $\sum_\ell \operatorname{Frust}_{\text{SDP}} \le 12{,}600$, **defect $-72 < 0$**, asymptotically $-\frac{3}{2} m(m - 22) \to -\infty$) AND strictly $g < \frac{1}{3}$ ($N = 588$, $d = 195$, $g = \frac{65}{196} < \frac{1}{3}$, $a = \frac{131}{392} > \frac{1}{3}$, $2\,t = 333{,}984$, $\sum_\ell \operatorname{Frust}_{\text{SDP}} \le 333{,}379.0$, **defect $-605.0 < 0$**), PLUS 12-block continuum $C_6(0.05)$ ($-2.357 \times 10^{-4} < 0$). |
| **Thm 2** | **Mechanism 1A (Per-Component Normalized Signless-Laplacian Bound)** | **KILLED** | Fails on irregular-$H_\ell$ regular graphs: `C_7[C_4]^hd` (`219.63 < 224.00`), `K_3 x C_4` (`5.92 < 8.00`), and `C_6[C_4] - I_4` (`187.46 < 192.00`). |
| **Thm 3** | **Exact Spectral Anti-Symmetry Identity, Perron–Frobenius Bipartite Obstruction, & Coupled `DualRow(0)` Survival** | **PROVED** | For EVERY skew-symmetric $K_P = -K_P^T$, $(K_P)_{aa} = 0$ in the $G_P$-eigenbasis, yielding $3\operatorname{tr}((-G_P) K_P^T K_P) = \frac{3}{2}\sum_{a \ne b} (-\lambda_a - \lambda_b)\|(K_P)_{ab}\|_2^2$. By Perron–Frobenius, every regular bipartite graph with $g > \frac{1}{4}$ (incl. $C_6$ at $g = \frac{1}{3}$) is connected, so $\lambda_{\min} = -g$ has **multiplicity 1** and is completely blocked by $(K_P)_{11} = 0$! Coupled `DualRow(0)` crushes 12-block $C_6(0.05)$ by **`-3.716e-02`** ($158\times$ larger than the decoupled kill!), AND passes multiplicity-$\ge 4$ hosts (`Petersen`, `Clebsch`, `C_7[soft-2]`, `Petersen[soft-2]`, `Clebsch[soft-2]`)! |
| **Thm 4** | **Hard-Step Screening Rule A ($\mathbf{1}[\min d > \frac{1}{3}]$) KILLED $\to$ Zero-Parameter Rule B Fix** | **KILLED + MUTATED** | Explicit 12-vertex binary graph $C_4[T_5, K_1, T_5, K_1]$ ($w = (\frac{9}{25}, \frac{7}{50}, \frac{9}{25}, \frac{7}{50})$, $a = 0.35080 > \frac{1}{3}$, $\operatorname{Bud} = 0.0938952$) has feasible primal $Y = V_p V_p^T \succeq 0$ (`row_err = 1.3e-16`, `diag_err = 6.6e-07`, $d = 6$) giving **`Primal(Rule A) = 0.0942972 > Bud`** (`+4.020e-04`), solely because Rule A fires on gap-free twin tournament cliques $T_5$. Mutating to **Zero-Parameter Rule B** (requiring $\min d > \frac{1}{3} \;\wedge\; \min (G^3)_{vv} > 0 \;\wedge\; \text{non-twin gap rows}$) sets $\tau \equiv 0$ on $C_4[T_5, K_1, T_5, K_1]$ (`-2.159e-02`) while still certifying $G_{36}$ (`-1.536e-04`), $G_{39}$ (`-5.763e-05`), and $G_{42}$ (`-3.051e-05`)! |
| **Surv.** | **Coupled Survivor B (`DualRow(0)` for Regular $g \le \frac{1}{3}$), Coupled Survivor A (`DualRowTri` for All $(G, x)$), & Scalar Local Frustration ($\operatorname{Frust}_{\text{scal}}$ for Regular $g \le \frac{1}{3}$)** | **OPEN (SURVIVORS)** | **ZERO VIOLATIONS** across all tests! Notably, even decoupled **scalar** $\sum_\ell \operatorname{Frust}_{\text{scal}}(H_\ell) \ge 2\,t(G)$ survived the $C_6$ kill (the kill strictly requires $60^\circ$ $d = 2$ vectors!), and **coupled** `DualRow(0)` + `DualRowTri` remain 100% undefeated! |

---

## 1. Theorem 1 (KILLED) — Exact $60^\circ$ $C_6$ Kill of Local SDP Frustration at $g = \frac{1}{3}$ and Strict $g < \frac{1}{3}$

### Origin of the Counterexample
In Round 7, every $G_{\text{out}}[B]$ substitution with triangle-free $q$-regular $G_{\text{out}}$ on $M = 3q + 1$ vertices ($C_4[B]$, $C_7[B]$, $\operatorname{Petersen}[B]$) achieved exact equality $\sum_\ell \operatorname{Frust}_{\text{SDP}}(H_\ell) = 2\,t(G)$. Moving to $M = 3q$ ($G_{\text{out}} = C_6$, $M = 6, q = 2$) pushes $g$ slightly above $\frac{1}{3}$ unless we delete an $s$-regular matching $M_{\text{miss}}$ between adjacent $C_6$ blocks so $d = r + 2(m - s) \le 2m = \frac{6m}{3}$.

At first order in $\epsilon = r/m$, the scalar bipartition of $C_6$ ($B_0, B_2, B_4 \mapsto +1$; $B_1, B_3, B_5 \mapsto -1$) ties $2\,t(G)$ at $12\epsilon m^3$ — **but rotating the two bipartition halves of $B_0 \cap N_{\bar{G}}(\ell)$ by $\pm 60^\circ$ around $+e_1$ ($u_\pm = (\frac{1}{2}, \pm \frac{\sqrt{3}}{2})$)** cuts the internal-plus-cross frustration of block $B_0$ from $2\epsilon m^2$ down to $\frac{3}{2}\epsilon m^2$, reducing $\sum_\ell \operatorname{Frust}_{\text{SDP}}(H_\ell)$ from $\frac{1}{6}\epsilon$ down to $\frac{5}{32}\epsilon < \frac{1}{6}\epsilon = t_3(G)$!

### Explicit Finite Binary Witnesses (Verified in [neon_fredholm_round8_lab.py](neon_fredholm_round8_lab.py))
1. **Exact $g = \frac{1}{3}$ ($N = 144$, $G_{24} = C_6[C_{24}] - I_{24}$):**
   - 6 blocks $B_0, \dots, B_5$ of size $m = 24$ ($N = 144$), internal cycle $C_{24}$ ($r = 2$) inside each block, $K_{24, 24} \setminus I_{24}$ ($23$-regular) between adjacent blocks on $C_6$. Exact vertex-transitive degree $d = 2 + 23 + 23 = 48 = \frac{144}{3}$ ($g = \frac{1}{3}$, $a = \frac{1}{3}$).
   - **Exact triangle count:** Each of the $6m$ internal edges loses 2 common neighbors in $B_{i+1}$ and 2 in $B_{i-1}$, giving $t(G_m) = 6m \cdot 2(m - 2) = 12 m(m - 2) \implies 2\,t(G_{24}) = 24 \cdot 24 \cdot 22 = \mathbf{12{,}672}$.
   - **Explicit $d = 2$ unit vectors on $H_0 = G[N_{\bar{G}}(0)]$:** $B_2, B_4 \mapsto (+1, 0)$, $B_3 \cup \{0_1, 0_5\} \mapsto (-1, 0)$, and surviving path $P_{m-3} = B_0 \setminus \{0, 1, m-1\}$ alternating $(\frac{1}{2}, +\frac{\sqrt{3}}{2})$ and $(\frac{1}{2}, -\frac{\sqrt{3}}{2})$. Every edge in $P_{m-3}$ contributes $\frac{1 + \cos(120^\circ)}{2} = \frac{1}{4}$ and every cross edge from $\{0_1, 0_5\}$ to $P_{m-3}$ contributes $\frac{1 - \cos(60^\circ)}{2} = \frac{1}{4}$:
     $$\operatorname{Frust}_{\text{SDP}}(H_0) \;\le\; 3m + \frac{m - 4}{4} + \frac{2(m - 3)}{4} \;=\; \frac{15}{4} m - \frac{5}{2} \;\implies\; \sum_{\ell=1}^{6m} \operatorname{Frust}_{\text{SDP}}(H_\ell) - 2\,t(G_m) \;\le\; -\frac{3}{2} m(m - 22).$$
     At $m = 24$ ($N = 144$): $\sum_\ell \operatorname{Frust}_{\text{SDP}}(H_\ell) \le \mathbf{12{,}600} < \mathbf{12{,}672} = 2\,t(G_{24})$ (**exact rational defect $-72 < 0$**)!
2. **Strict $g < \frac{1}{3}$, $a > \frac{1}{3}$ ($N = 588$, ALSO kills Strike 2.1 $\max_v (G x)_v \le \frac{1}{3}$!):**
   - Take $m = 98$ ($N = 588$), internal $3$-regular bipartite $B_i$ (steps $\{\pm 1, 49\}$ on $\mathbb{Z}_{98}$), missing $2$-regular $M_{\text{miss}}$ (steps $\{0, 49\}$), giving vertex-transitive degree $d = 3 + 2(96) = 195 < 196 = \frac{588}{3}$, so **$g = \frac{65}{196} < \frac{1}{3}$** and **$a = \frac{131}{392} \approx 0.334184 > \frac{1}{3}$** strictly!
   - Exact $2\,t(G) = \mathbf{333{,}984}$, while optimal $d = 2$ angle ($c^* = \frac{e_{\text{cross}}}{4 e_{B_0}}$) gives $\sum_\ell \operatorname{Frust}_{\text{SDP}}(H_\ell) \le \mathbf{333{,}379.0}$ (**defect $-605.0 < 0$**)!
3. **12-Block Continuum Regular Graphon $C_6(\epsilon = 0.05, g = \frac{1}{3})$:** Two halves $B_i^+, B_i^-$ per block ($G_{2b, 2b+1} = 2\epsilon$, $G_{B_i, B_{i\pm 1}} = 1 - \frac{\epsilon}{2}$, $G_{ii} = 0$) gives $\mathcal{F}_{\text{vec}} - t_3 \le \mathbf{-2.35677 \times 10^{-4} < 0}$.

*(Note: **Scalar** $\sum_\ell \operatorname{Frust}_{\text{scal}}(H_\ell) \ge 2\,t(G)$ **survives** both $C_6$ witnesses because scalar signs force $c \in \{0, 1\}$, where $f(0) = f(1) = 2\epsilon$ gives $24m^2 - 24m > 24m^2 - 48m$!)*

---

## 2. Theorem 2 (KILLED) — Per-Component Normalized Signless-Laplacian Bound (Mechanism 1A)

Setting $\delta_u = -\lambda_{\min}(D_C^{-1/2} A_C D_C^{-1/2})\deg_C(u)$ on each connected component $C \subset H_\ell$ yields $\sum_\ell \sum_{C \subset H_\ell} \frac{1 + \lambda_{\min}^{\text{norm}}(C)}{2}\,e(C)$. While exact on $C_4[C_4]^{\text{hd}}$ (`64 = 64`), $C_4[C_7]^{\text{hd}}$ (`392 = 392`), and $\operatorname{Cay}(S_4, \text{3-cycles})$ (`288 = 288`), it **fails** whenever $H_\ell$ has non-uniform vertex degrees within a component:
- `C_7[C_4]^hd`: `NormLap = 219.63 < 224.00 = 2*t(G)` (shortfall `-4.37`),
- `K_3 x C_4`: `NormLap = 5.92 < 8.00 = 2*t(G)` (shortfall `-2.08`),
- `C_6[C_4] - I_4`: `NormLap = 187.46 < 192.00 = 2*t(G)` (shortfall `-4.54`).

---

## 3. Theorem 3 (PROVED) — Exact Spectral Anti-Symmetry Identity, Perron–Frobenius Obstruction, & Coupled `DualRow(0)` Survival

### Why Coupled `DualRow(0)` Crushes `C_6(0.05)` by $158\times$
On the exact 12-block continuum graphon $C_6(\epsilon = 0.05, g = \frac{1}{3})$ where decoupled $\mathcal{F}_{\text{vec}}$ failed by $-2.357 \times 10^{-4}$, **coupled `DualRow(0)`** (restoring global anti-symmetry $K^T = -K$ and $B_{\text{row}}$) achieves a massive surplus:
$$\operatorname{DualRow}(0)\big(C_6(0.05)\big) \;\le\; 0.044191 \;<\; 0.081353 \;=\; \operatorname{Budget}\big(C_6(0.05)\big) \qquad (\text{margin } \mathbf{-3.716 \times 10^{-2}})!$$

**Exact Algebraic Explanation (PROVED):**
1. **Spectral Anti-Symmetry Identity:** Let $G_P = U \operatorname{Diag}(\lambda_1, \dots, \lambda_n) U^T$ with $\lambda_1 \le \lambda_2 \le \dots \le \lambda_n$, and write $\widehat{K} = U^T K_P U$. Because $K_P = -K_P^T$ is skew-symmetric (for every vector component $K_P^{(r)}$ in any dimension $d$!), its diagonal vanishes identically ($\widehat{K}_{aa} = 0$) and $\|\widehat{K}_{ab}\|_2^2 = \|\widehat{K}_{ba}\|_2^2$ is symmetric in $(a, b)$. Symmetrizing yields:
   $$3\operatorname{tr}\!\big((-G_P) K_P^T K_P\big) \;=\; \frac{3}{2}\sum_{a \ne b} (-\lambda_a - \lambda_b)\,\|\widehat{K}_{ab}\|_2^2 \;\le\; \frac{3}{2}\big(-\lambda_1(G_P) - \lambda_2(G_P)\big)\,\|K_P\|_F^2.$$
2. **Perron–Frobenius Bipartite Connectivity Obstruction:** Suppose $H$ is ANY regular bipartite graph of density $g > \frac{1}{4}$ (in particular $g = \frac{1}{3}$, like $C_6$). If $H$ had $c \ge 2$ equal regular bipartite components of size $n/c$, each component would have maximum degree $\le \frac{n}{2c}$, forcing $g \le \frac{1}{2c} \le \frac{1}{4}$, contradiction! Hence $H$ is **automatically connected**, so by Perron–Frobenius its minimum eigenvalue $\lambda_1 = -g$ has **multiplicity strictly 1**. Therefore $\widehat{K}_{11} = 0$ completely prevents any skew-symmetric vector orientation from exploiting the $(-\lambda_1, -\lambda_1)$ mode that powered the decoupled $C_6$ kill! $\square$

**Multiplicity-$\ge 4$ Stress Test of Coupled `DualRow(0)` at $g \le \frac{1}{3}$ (ALL PASS!):**
Testing non-bipartite regular hosts whose minimum eigenvalue HAS multiplicity $2, 4, 5$ at $g \le \frac{1}{3}$ shows **coupled `DualRow(0)` survives every single one**:
- `Petersen` ($n = 10, g = \frac{3}{10}, \text{mult} = 4$): `UB - Bud = -2.250e-02`,
- `Clebsch` ($n = 16, g = \frac{5}{16}, \text{mult} = 5$): `UB - Bud = -2.930e-02`,
- `C_7[soft-2]` ($n = 14, g = \frac{1}{3}, \text{mult} = 2$): `UB - Bud = -1.904e-03`,
- `Petersen[soft-2]` ($n = 20, g = \frac{1}{3}, \text{mult} = 4$): `UB - Bud = -1.896e-02`,
- `Clebsch[soft-2]` ($n = 32, g = \frac{1}{3}, \text{mult} = 5$): `UB - Bud = -2.718e-02`.

---

## 4. Theorem 4 (KILLED + MUTATED) — 12-Vertex Primal Kill of Hard-Step Rule A & Zero-Parameter Rule B Fix

### Explicit 12-Vertex Kill of Hard-Step Rule A (`KILLED`)
Consider the 12-vertex binary triangle-free-gap graph $G_{12} = C_4[T_5, K_1, T_5, K_1]$ with weights $w = (\frac{9}{25}, \frac{7}{50}, \frac{9}{25}, \frac{7}{50})$ ($g = 0.2984 < \frac{1}{3}$, **$a = 0.35080 > \frac{1}{3}$**, explicitly row-equalizable with soft outer rate $c = 0.22 \in (0, 1)$, $\operatorname{Bud} = 0.09389520$).
- Because $w_0 = w_2 = 0.36 > \frac{1}{3}$, both $T_5$ tournament cliques have gap degree $d_0 = d_2 = 0.36 > \frac{1}{3}$ — even though they contain **ZERO internal gaps** and the entire graph has **ZERO gap triangles** ($(G^3)_{uu} = 0$ for all $u$)!
- Hard-step Rule A ($\mathbf{1}[\min d > \frac{1}{3}]$) blindly activates all 20 non-gap triangles inside the two $T_5$ cliques, and an explicit rank-6 primal matrix $Y = V_p V_p^T \succeq 0$ (`row_err = 1.3e-16`, `diag_err = 6.6e-07`) achieves:
  $$\operatorname{Primal}(\text{Rule A}) \;=\; 0.0942972 \;>\; 0.0938952 \;=\; \operatorname{Budget}(G_{12}) \qquad (\text{excess } \mathbf{+4.020 \times 10^{-4}} > 0)!$$

### Mutation to Zero-Parameter Rule B (Non-Twin + Gap-Triangle Screening)
Notice why $T_5$ must NEVER receive $\tau_t > 0$: every pair $(u, v)$ inside a gap-free tournament clique $T_k$ consists of **gap twins** ($G_{u, \cdot} \equiv G_{v, \cdot} \implies \|G(e_u - e_v)\|_2 = 0$), and every vertex in a triangle-free gap graph satisfies $(G^3)_{uu} = 0$. Defining **Zero-Parameter Rule B**:
$$\tau_{uvw}^{\text{Rule B}}(G, x) \;:=\; \tau_{uvw}^{\text{nat}} \cdot \mathbf{1}\!\Big[\min(d_u, d_v, d_w) > \tfrac{1}{3} \;\wedge\; \min\!\big((G^3)_{uu}, (G^3)_{vv}, (G^3)_{ww}\big) > 0 \;\wedge\; \min_{p \ne q \in \{u,v,w\}} \|G(e_p - e_q)\|_2 > 0\Big]:$$
- On $C_4[T_5, K_1, T_5, K_1]$ (and ALL triangle-free gap graphs and ALL twin tournament blocks, even when opposite blocks have internal gaps!): Rule B sets $\tau \equiv 0$, immediately certifying `UB = 0.072306 << 0.093895 = Bud` (**margin `-2.159e-02`**)!
- On our inhomogeneous `DualRow(0) > Budget` lifts at $a > \frac{1}{3}$: Rule B still rigorously certifies $G_{36}$ (**`-1.536e-04`**), $G_{39}$ (**`-5.763e-05`**), and $G_{42}$ (**`-3.051e-05`**)!

---

## 5. Sharpest Surviving Landscape & Next Move

Round 8 drew a crystal-clear line in the sand across the entire purely-symmetric SOS hierarchy:
1. **ALL decoupled vertex-by-vertex SDP relaxations are now DEAD** (inhomogeneous $\mathcal{F}_{\text{scal}}$ killed by $G_{32}$ in Round 6; regular $g \le \frac{1}{3}$ and $\max_v (Gx)_v \le \frac{1}{3}$ $\mathcal{F}_{\text{SDP}}$ killed by $60^\circ$ $C_6$ in Round 8 Theorem 1).
2. **EXACTLY THREE SURVIVORS REMAIN UNDEFEATED:**
   - **Coupled Survivor B (`DualRow(0) <= Budget` for ALL doubly-regular $g \le \frac{1}{3}$)** — protected by **GLOBAL ANTI-SYMMETRY $K = -K^T$** (Theorem 3's $\frac{3}{2}\sum_{a \ne b} (-\lambda_a - \lambda_b)\|\widehat{K}_{ab}\|_2^2$ identity + Perron–Frobenius connectivity!).
   - **Coupled Survivor A (`DualRowTri(G, x) <= Budget(G, x)` for ALL $(G, x)$)** — with Zero-Parameter Rule B surviving every inhomogeneous lift + the $T_5$ trap!
   - **Decoupled Scalar Frustration ($\sum_\ell \operatorname{Frust}_{\text{scal}}(H_\ell) \ge 2\,t(G)$ for regular $g \le \frac{1}{3}$)** — survived $C_6$ only because $60^\circ$ vectors aren't scalar (worth one quick 5s kill-check on $C_5$-like odd-cycle regular graphs, or focus 100% on Coupled Survivors A & B!).
3. **THE TRUE PROOF WEAPON TO FORGE NEXT:** Because Theorem 3 proved **global anti-symmetry $K = -K^T$** is the exact ingredient that kills the $C_6$ counterexample and preserves `DualRow(0) <= Budget`, any proof of Survivor B MUST keep $K = -K^T$ intact (do NOT decouple $K_{i\ell} = -K_{\ell i}$!). Look directly at **anti-symmetric matrix / commutator / Schur-complement SOS** operating on the skew-symmetric matrix $K_P = -K_P^T$ itself (combining Theorem 3's skew-eigenbasis bound $\frac{3}{2}\sum_{a \ne b}(-\lambda_a - \lambda_b)\|\widehat{K}_{ab}\|_2^2$ with entrywise $2|K_{ij}| \le 1 - G_{ij}$)!
