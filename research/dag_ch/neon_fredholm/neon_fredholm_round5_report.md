# Round 5 Report: Purely Symmetric Duals of the Hermitian Split, Exact Pauli Kill of Quantum CH(3), All-$R$ Trace Kill, and Resolvent KKT Sign Structure

**Status summary.** Unrestricted closure of $2 T_3(M) \ge (3a - 1)^2$ and $F_M(R) \ge (1 - a R) E_1(R, a)$ on $a \in (1/3, 3/8)$ remains **OPEN** (zero Zeno $a < c$ constant-polishing appears in this report). Attacking Strikes 1 and 2 yields **five decisive results** that completely map the fixed-$G$ dual hierarchy and pinpoint the exact missing scalar constraint separating $d = 1$ CH(3) from Shor/Goemans–Williamson SDP relaxations:

1. **PROVED (Theorem 1 — Exact 3-Line Master Gap-Orientation Identity & Universal Closure of All Triangle-Free Gap Graphs $\alpha(D) \le 2$):** For every row-equalized soft kernel $(C, x)$ (arbitrary order, weights, and unequal indegrees $\sigma^2 \ge 0$),
   $$2 T_3(M) - (3a - 1)^2 \;=\; \frac{3}{2}\sigma^2 \;-\; t_3(G) \;+\; \frac{3}{4}\sum_{\ell, i, j} x_\ell x_i x_j\, G_{ij}\Big((1 - G_{\ell i})(1 - G_{\ell j}) + 4 K_{\ell i} K_{\ell j}\Big),$$
   proving sharp cubic $2 T_3(M) - (3a - 1)^2 \ge \frac{3}{2}\sigma^2 \ge 0$ in 3 lines for **every** triangle-free gap kernel ($t_3(G) = \operatorname{tr}(\widetilde{G}^3) = 0$, including every oriented graph with $\alpha(D) \le 2$), with exact equality $0$ on all $C_{3k+1}^{\text{hd}}$.
2. **PROVED + KILLED (Theorem 2 — Complete Fixed-$G$ Quadratic Dual Hierarchy):** Subspace-restricted operator norm is **KILLED** on $C_7^{\text{hd}}$ ($a = \frac{5}{14}$); unconstrained box $\Lambda$-dual (`DualBox <= Budget`) is **KILLED** at $a = \frac{3}{8}$ ($2 C_4 = \operatorname{Circ}(8, [2])$), $a = \frac{5}{14}$ ($\operatorname{Circ}(14, [3, 4])$), and $a = \frac{3}{10}$ (zero-diag $C_{10}^{1,2,3}$); yet complementary-slackness tightness $\operatorname{Diag}(\Lambda_{\text{cs}}) - Q \succeq 0$ holds with **exact zero gap** on all $C_{3k+1}^{\text{hd}}$, $C_4[C_4]^{\text{hd}}$ ($t_3(G) = \frac{3}{64} > 0$), $C_4[C_7]^{\text{hd}}$, and on $\ker(B_{\text{row}})$ for all zero-diagonal $C_{3k+1}^{1..k}$.
3. **KILLED (Theorem 3 — Exact $d = 2$ Pauli Block-PSD Kills of Row-Constrained Shor Dual `DualRow <= Budget` $\iff$ Vector-Valued / Quantum CH(3), Both at $a = 7/24$ and Strictly Above $a = 1/3$!):**
   - Base doubly-regular kill on the rook's graph $G = K_4 \square K_3$ ($n = 12, a = \frac{7}{24}$): an explicit $24 \times 24$ block-PSD Pauli kernel $C_{\text{Pauli}} = S \otimes I_2 + K^{(1)} \otimes \sigma_x + K^{(2)} \otimes \sigma_z$ achieves **exact negative cubic trace** $\frac{1}{2}\operatorname{tr}(M_{\text{Pauli}}^3) = -\frac{5}{1152} < 0$ ($\operatorname{DualRow} = \frac{1}{16} > \operatorname{Budget} = \frac{31}{576}$).
   - **Lifted $a > \frac{1}{3}$ kill ($N = 42$, exact rational $a = \frac{189599}{567828} \approx 0.333902 > \frac{1}{3}$):** $C_4\big[K_4 \square K_3^{\text{Pauli}}, C_{10}^{\text{hd}}, C_{10}^{\text{hd}}, C_{10}^{\text{hd}}\big]$ is a 100% feasible $d = 2$ `DualRow` primal witness with exact negative cubic trace $2 T_3^{\text{Pauli}} = -\frac{171347531525}{15257000701837296} \approx -1.123 \times 10^{-5} < 0$ and exact violation $\operatorname{Budget} - \operatorname{DualRow} \le -1.414290 \times 10^{-5} < 0$.
   - **Exact Geometric Diagnosis:** Every quadratic-in-$K$ / Shor-SDP proof fails strictly because $d = 2$ Pauli blocks allow $120^\circ$ Mercedes-Benz triples with $\langle u_1, u_2 \rangle + \langle u_2, u_3 \rangle + \langle u_3, u_1 \rangle = -\frac{3}{2} < -1$ and $\frac{1}{2}\operatorname{tr}(C_1 C_2 C_3) = -\frac{1}{16} < 0$ on all 24 non-gap triangles of $K_4 \square K_3$, violating the scalar 3-edge triangle-cut inequality $Y_{e_1 e_2} + Y_{e_2 e_3} + Y_{e_3 e_1} \ge -1$ ($\iff C_{ij} C_{jk} C_{ki} + C_{ik} C_{kj} C_{ji} \ge 0$).
4. **KILLED (Theorem 4 — Linearized All-$R$ Trace Relaxation):** $\frac{R^2}{2}\langle K, \mathcal{L}_{G, R}(K)\rangle \le F_{SX}(R) - (1 - a R) E_1(R, a)$ is **KILLED** already on $C_4^{\text{hd}}$ ($u = 0.1, 0.3$) and $C_7^{\text{hd}}$ ($u = 0.1, 0.3, 0.5$) at their own exact interval orientations $K^*$, proving that the nonlinear concavity of $\log\det(I + R^2 A_P(R)^T A_P(R))$ is indispensable for $R > 0$.
5. **PROVED + BARRIER (Theorem 5 — Strike 2 $R_4$/Jacobi Link & Resolvent KKT Sign Barrier):** Exact link $4 R_4 + \frac{4}{3} a(T_3^{(1)} - T_3) = [R^3](F_M' - ((1-aR)E_1)')$; exact global sign identities $1 - R(1 - a R) = \frac{a - 1/4 + (u - 1/2)^2}{a} > 0$ ($a > \frac{1}{4}$) and $\frac{e^{-R}}{1-u} - e^{-2u} > 0$ ($a \ge \frac{1}{3}$); and exact barrier proving Theorem 4's scalar KKT trace average cannot alone rule out $\Delta\Psi_M < 0$ on $u \in (0, u^*(a))$.

Every symbolic identity, rational witness, primal SDP lower bound, and matrix check is verified with exit code `0` in `0.24s` by [neon_fredholm_round5_lab.py](neon_fredholm_round5_lab.py).

---

## 1. PROVED · Exact 3-Line Master Gap-Orientation Identity & Universal Closure of Triangle-Free Gap Graphs ($\alpha(D) \le 2$)

### Theorem 1 (PROVED · Exact Master Gap-Orientation Identity & $\alpha(D) \le 2$ Sharp Cubic Closure)
Let $(C, x)$ be any row-equalized soft kernel ($C = S + K$, $S = \frac{1}{2}(J - G)$, $G \in [0, 1]^{n \times n}$, $2|K_{ij}| \le 1 - G_{ij}$, $Cx = a\mathbf{1}$), with $g = x^T G x = 1 - 2a$, $\sigma^2 = \sum_i x_i ((Gx)_i - g)^2$, $\widetilde{G} = X^{1/2} G X^{1/2}$, and gap-triangle density $t_3(G) := \operatorname{tr}(\widetilde{G}^3) = \sum_{i, j, \ell} x_i x_j x_\ell G_{ij} G_{j\ell} G_{\ell i} \ge 0$. Then:
$$\boxed{\;2 T_3(M) - (3a - 1)^2 \;=\; \frac{3}{2}\sigma^2 \;-\; t_3(G) \;+\; \frac{3}{4}\sum_{\ell, i, j} x_\ell x_i x_j\, G_{ij}\Big((1 - G_{\ell i})(1 - G_{\ell j}) + 4 K_{\ell i} K_{\ell j}\Big).\;}$$
Consequently:
1. **3-Line Closure of All Triangle-Free Gap Kernels ($t_3(G) = 0$):** For **every** soft kernel whose gap graph $G$ is triangle-free ($t_3(G) = 0$ — in particular, **every oriented graph with independence number $\alpha(D) \le 2$**, arbitrary order $n$, arbitrary probability weights $x$, arbitrary unequal indegrees $\sigma^2 \ge 0$, and even every $d$-dimensional vector/quantum orientation $4\sum_{r=1}^d (K^{(r)}_{ij})^2 \le (1 - G_{ij})^2$!),
   $$2 T_3(M) - (3a - 1)^2 \;\ge\; \frac{3}{2}\sigma^2 \;\ge\; 0,$$
   with exact equality $0$ on every half-diagonal circular interval $C_{3k+1}^{\text{hd}}$ ($k \ge 1$).
2. **Gap-Triangle Necessity:** Any counterexample to $2 T_3(M) \ge (3a - 1)^2$ must satisfy $t_3(G) > \frac{3}{2}\sigma^2$ (hence $\alpha(D) \ge 3$).

*Proof.* Since $M = (S + K) X$ and odd powers of $K$ vanish in the trace, $2 T_3(M) = 2 T_3(SX) - 6\operatorname{tr}(\widetilde{S} \widetilde{K}^T \widetilde{K})$. Substituting $\widetilde{S} = \frac{1}{2}(v v^T - \widetilde{G})$ and $\|\widetilde{K} v\|_2^2 = \frac{1}{4}\|P_\perp \widetilde{G} v\|_2^2 = \frac{1}{4}\sigma^2$ gives
$$2 T_3(M) = 2 T_3(SX) - \frac{3}{4}\sigma^2 + 3\operatorname{tr}(\widetilde{G} \widetilde{K}^T \widetilde{K}).$$
Let $t_0 := \sum x_i x_j x_\ell (1 - G_{ij})(1 - G_{j\ell})(1 - G_{\ell i}) = 8 T_3(S X)$ and $t_1 := 3\sum x_\ell x_i x_j G_{ij}(1 - G_{\ell i})(1 - G_{\ell j})$. Expanding the products yields $t_0 = 1 - 3g + 3(g^2 + \sigma^2) - t_3(G)$ and $t_1 = 3g - 6(g^2 + \sigma^2) + 3 t_3(G)$, whence
$$\frac{1}{4} t_0 - \frac{3}{4}\sigma^2 - \frac{1}{4} t_1 \;=\; \frac{1}{4}(1 - 3g)^2 + \frac{3}{2}\sigma^2 - t_3(G) \;=\; (3a - 1)^2 + \frac{3}{2}\sigma^2 - t_3(G).$$
Adding $\frac{1}{4} t_1 + 3\operatorname{tr}(\widetilde{G}\widetilde{K}^T\widetilde{K}) = \frac{3}{4}\sum_{\ell, i, j} x_\ell x_i x_j G_{ij}((1 - G_{\ell i})(1 - G_{\ell j}) + 4 K_{\ell i} K_{\ell j})$ proves the identity. Each summand is nonnegative because $4|K_{\ell i} K_{\ell j}| \le (1 - G_{\ell i})(1 - G_{\ell j})$ (and likewise by Cauchy–Schwarz for vector orientations $\sum_r K_{\ell i}^{(r)} K_{\ell j}^{(r)}$). $\square$

---

## 2. PROVED + KILLED · Complete Fixed-$G$ Quadratic Dual Hierarchy

Hold $(G, x)$ fixed ($a = \frac{1 - x^T G x}{2}$), set $\operatorname{Budget}(G, x) := 2\big(a^3 - \frac{1}{8}\operatorname{tr}(G_P^3)\big) - (3a - 1)_+^2$, parameterize active skew pairs $e = (i < j)$ with $1 - G_{ij} > 0$ by $K_{ij} = \frac{1 - G_{ij}}{2} s_e$ ($s_e \in [-1, 1]$), and write $3\operatorname{tr}((-G_P) K_P^T K_P) = s^T Q_{\text{mat}}(G, x) s$ and $K(s) x = B_{\text{row}} s = \frac{1}{2}(Gx - g\mathbf{1})$.

### Theorem 2 (PROVED + KILLED · Operator Norm Kill, `DualBox` Kill, & Exact Iterated-Interval Tightness)
1. **KILLED · Subspace-Restricted Operator Norm:** $3\lambda_{\max}(\mathcal{L}_G|_{\mathcal{A}(\bar{G})})\max \|K_P\|_F^2 \le \operatorname{Budget}(G, x)$ fails already on $C_7^{\text{hd}}$ ($n = 7, a = \frac{5}{14}$): $0.099063 > \operatorname{Budget} = 0.091837$.
2. **KILLED · Unconstrained Box $\Lambda$-Dual (`DualBox <= Budget`):** $\operatorname{DualBox}(G, x) := \min\{\sum_e \Lambda_e : \operatorname{Diag}(\Lambda) \succeq Q_{\text{mat}}\} = \max\{\operatorname{tr}(Q_{\text{mat}} Y) : Y \succeq 0,\, Y_{ee} = 1\}$ fails on doubly-regular gap graphs even at $a = \frac{3}{8}$ and $a = \frac{5}{14}$ (certified by explicit unit-row-norm primal witnesses $Y = V V^T$ in [neon_fredholm_round5_lab.py](neon_fredholm_round5_lab.py)):
   - **$G = 2 C_4 = \operatorname{Circ}(8, [2])$ (half-diag, $a = \frac{3}{8}$):** primal $\text{LB} = 0.097265$ (dual $\text{UB} = 0.097292$) $> \operatorname{Budget} = 0.093750$.
   - **$G = \operatorname{Circ}(14, [3, 4])$ (half-diag, $a = \frac{5}{14} \in (\frac{1}{3}, \frac{3}{8})$):** primal $\text{LB} = 0.093416$ (dual $\text{UB} = 0.093460$) $> \operatorname{Budget} = 0.091837$.
   - **$C_{10}^{1,2,3}$ (zero-diag, $a = \frac{3}{10}$):** primal $\text{LB} = 0.045548$ (dual $\text{UB} = 0.045577$) $> \operatorname{Budget} = 0.045000$.
3. **PROVED · Exact Zero-Gap Tightness on All Iterated Intervals:** Despite the kills above, on $C_{3k+1}^{\text{hd}}$ ($k = 1..6$), $C_4[C_4]^{\text{hd}}$ ($n = 16, a = \frac{11}{32}$, which *has* gap triangles $t_3(G) = \frac{3}{64} > 0$!), $C_4[C_7]^{\text{hd}}$, and $C_7[C_4]^{\text{hd}}$, the complementary-slackness multiplier $\Lambda_{\text{cs}, e} := (Q_{\text{mat}} s^*)_e / s^*_e$ satisfies $\operatorname{Diag}(\Lambda_{\text{cs}}) - Q_{\text{mat}} \succeq 0$ ($\lambda_{\min} = 0$ to $10^{-18}$) and $\sum_e \Lambda_{\text{cs}, e} = \operatorname{Budget}(G, x)$ exactly. On zero-diagonal $C_{3k+1}^{1..k}$ ($k = 1..6$), restricting to $\ker(B_{\text{row}})$ restores exact zero-gap tightness $N_{\ker}^T(\operatorname{Diag}(\Lambda_{\text{cs}}) - Q_{\text{mat}}) N_{\ker} \succeq 0$.

---

## 3. KILLED · Exact $d = 2$ Pauli Block-PSD Kills of `DualRow <= Budget` ($\iff$ Quantum CH(3))

Adding the linear row constraint $K(s) x = \frac{1}{2}(Gx - g\mathbf{1})$ gives the exact **Row-Constrained Shor SDP Dual** $\operatorname{DualRow}(G, x)$, whose primal is **Vector-Valued / Quantum CH(3)**:
$$\operatorname{DualRow}(G, x) \;=\; \max_{\substack{K^{(1)}, \dots, K^{(d)} \text{ skew} \\ 4\sum_{r=1}^d (K^{(r)}_{ij})^2 \le (1 - G_{ij})^2 \\ K^{(r)} x = \frac{1}{2} c_r(Gx - g\mathbf{1}),\; \sum c_r^2 = 1}} \; 3\sum_{r=1}^d \operatorname{tr}\!\Big((-G_P)(K_P^{(r)})^T K_P^{(r)}\Big).$$
For $d = 2$ with Pauli matrices $\sigma_x, \sigma_z$, every feasible pair $(K^{(1)}, K^{(2)})$ defines a $2n \times 2n$ **block-PSD kernel** $C_{\text{Pauli}} = S \otimes I_2 + K^{(1)} \otimes \sigma_x + K^{(2)} \otimes \sigma_z$ with $0 \preceq C_{uv} \preceq I_2$, $C_{uv} + C_{vu} = (1 - G_{uv}) I_2 \preceq I_2$, and $\frac{1}{2}\operatorname{tr}((C_{\text{Pauli}} X)^3) = T_3(S X) + \frac{3}{2}\sum_{r=1}^2 \operatorname{tr}(G_P (K_P^{(r)})^T K_P^{(r)})$.

### Theorem 3 (KILLED · Exact $d = 2$ Pauli Counterexamples to `DualRow <= Budget` at $a = 7/24$ and Strictly Above $a = 1/3$)
The row-constrained Shor dual inequality $\operatorname{DualRow}(G, x) \le \operatorname{Budget}(G, x)$ — and hence **every quadratic-in-$K$ / vector-valued / quantum CH(3) relaxation** — is **KILLED** by explicit closed-form $d = 2$ Pauli block-PSD witnesses:

1. **Base Doubly-Regular Kill ($G = K_4 \square K_3$, $n = 12$, $a = \frac{7}{24}$, $K^{(r)}\mathbf{1} = 0$):** Let $M_1, M_2, M_3$ be the three perfect matchings of $K_4$, set $A_1 = \frac{\sqrt{3}}{2}(M_1 - M_2)$ and $A_2 = \frac{1}{2}(M_1 + M_2 - 2 M_3)$ (so $A_1, A_2$ are zero-diagonal symmetric, $A_r \mathbf{1} = 0$, and $A_1^{\circ 2} + A_2^{\circ 2} = J_4 - I_4$ entrywise!), and let $B_3 = \operatorname{circ}(0, 1, -1)$ be the $3 \times 3$ cyclic skew matrix. Setting $K^{(r)} := \frac{1}{2} A_r \otimes B_3$ ($r = 1, 2$) yields a doubly-regular $24 \times 24$ block-PSD Pauli kernel ($0 \preceq C_{uv} \preceq I_2$, $\frac{1}{12}\sum_v C_{uv} = \frac{7}{24} I_2$) lying 100% in the $-\frac{2}{12}$ eigenspace of $G_P$, with **exact negative cubic trace**:
   $$\frac{1}{2}\operatorname{tr}\!\big(M_{\text{Pauli}}^3\big) \;=\; -\frac{5}{1152} \;<\; 0, \qquad \operatorname{DualRow}(K_4 \square K_3) \;=\; \frac{1}{16} \;>\; \operatorname{Budget}(K_4 \square K_3) \;=\; \frac{31}{576}.$$
2. **Lifted Kill Strictly Inside $a \in (\frac{1}{3}, \frac{3}{8})$ ($N = 42$, $a = \frac{189599}{567828} \approx 0.333902 > \frac{1}{3}$):** Form the lexicographic substitution $C_4\big[K_4 \square K_3^{\text{Pauli}},\; C_{10}^{\text{hd}},\; C_{10}^{\text{hd}},\; C_{10}^{\text{hd}}\big]$ with exact rational equalized block weights $(w_0, w_1, w_2, w_3)$ solving $a_0 w_0 + w_1 = a_1 w_1 + w_2 = a_1 w_2 + w_3 = a_1 w_3 + w_0 = a$ ($a_0 = \frac{7}{24}, a_1 = \frac{7}{20}$). Placing the scalar orientations of the outer $C_4$ and inner $C_{10}^{\text{hd}}$ blocks in $K^{(1)}$ (with $K^{(2)} = 0$ outside block 0) satisfies $G_{ii} = 0$, $4((K^{(1)}_{ij})^2 + (K^{(2)}_{ij})^2) = (1 - G_{ij})^2$ on all $i \ne j$, $(S + K^{(1)}) x = a \mathbf{1}$, and $K^{(2)} x = 0$ identically, yet yields **exact negative cubic trace and strict `DualRow` violation**:
   $$2 T_3^{\text{Pauli}} \;=\; -\frac{171347531525}{15257000701837296} \;\approx\; -1.123075 \times 10^{-5} \;<\; 0, \qquad \operatorname{Budget}(G, x) - \operatorname{DualRow}(G, x) \;\le\; -1.414290 \times 10^{-5} \;<\; 0.$$
3. **Exact Geometric Diagnosis (Mercedes-Benz $120^\circ$ Triangle-Cut Obstruction):** On **every single one of the 24 non-gap triangles** $\{u, v, w\}$ of $K_4 \square K_3$, the three unit orientation vectors $u_e = 2(K^{(1)}_e, K^{(2)}_e) \in S^1$ form a $120^\circ$ Mercedes-Benz star with
   $$\langle u_{uv}, u_{vw} \rangle + \langle u_{vw}, u_{wu} \rangle + \langle u_{wu}, u_{uv} \rangle \;=\; -\frac{3}{2} \;<\; -1, \qquad \frac{1}{2}\operatorname{tr}\!\big(C_{uv} C_{vw} C_{wu}\big) \;=\; -\frac{1}{16} \;<\; 0.$$
   For scalar ($d = 1$) orientations $s_e \in [-1, 1]$, every triple obeys the **metric triangle-cut inequality** $s_{uv} s_{vw} + s_{vw} s_{wu} + s_{wu} s_{uv} \ge -1$ ($\iff C_{uv} C_{vw} C_{wu} + C_{uw} C_{wv} C_{vu} \ge 0$). Adding the non-gap triangle cuts $Y_{e_1 e_2} + Y_{e_2 e_3} + Y_{e_3 e_1} \ge -1$ to `DualRow(G, x)` immediately enforces $T_3 \ge 0$ and kills every negative-$T_3$ Pauli counterexample (including both $K_4 \square K_3$ and our $N = 42$ lift)!

---

## 4. KILLED · Linearized All-$R$ Trace Relaxation of Theorem 3's Hermitian Split

### Theorem 4 (KILLED · Linearized All-$R$ Trace Bound Fails Already on $C_4^{\text{hd}}$ and $C_7^{\text{hd}}$)
In Round 4 Theorem 3 ([neon_fredholm_round4_report.md](neon_fredholm_round4_report.md#L73-L81)), replacing $\log\det(I + R^2 A_P(R)^T A_P(R))$ by its first-order trace upper bound $R^2 \operatorname{tr}(A_P(R)^T A_P(R))$ yields the linearized all-$R$ relaxation
$$\frac{R^2}{2}\langle K, \mathcal{L}_{G, R}(K) \rangle_X \;=\; \frac{R^2}{2}\Big(\operatorname{tr}(A_P(R)^T A_P(R)) - \|K_P\|_F^2\Big) \;\le\; F_{S X}(R) - (1 - a R) E_1(R, a).$$
This linearized bound is **KILLED** already at the actual interval orientation $K^*$ (even without maximizing over $K$!) on:
- **$C_4^{\text{hd}}$ ($n = 4, a = \frac{3}{8}$):** at $u = 0.3$, exact $-\mathcal{E}_{G, K} = 0.008202 < \operatorname{Bud}_R = 0.009093 < \text{lin\_trace} = 0.009383$ (and likewise at $u = 0.1$: $0.000312 > 0.000304$).
- **$C_7^{\text{hd}}$ ($n = 7, a = \frac{5}{14}$):** at $u = 0.5$, exact $-\mathcal{E}_{G, K} = 0.043133 < \operatorname{Bud}_R = 0.056809 < \text{lin\_trace} = 0.058241$.
- **$C_{10}^{\text{hd}}$ ($n = 10, a = \frac{7}{20}$):** at $u = 0.5$, exact $-\mathcal{E}_{G, K} = 0.045583 < \operatorname{Bud}_R = 0.058691 < \text{lin\_trace} = 0.061996$.

Thus any all-$R$ proof of $F_M(R) \ge (1 - a R) E_1(R, a)$ must retain the nonlinear concavity of $\log\det(I + R^2 A_P^T A_P)$ (i.e. at least the $+\frac{R^4}{4}\operatorname{tr}((A_P^T A_P)^2)$ quartic saturation).

---

## 5. PROVED + BARRIER · Strike 2: Exact $R_4$/Jacobi Link & Resolvent KKT Sign Structure

### Theorem 5 (PROVED + BARRIER · $R_4$–Jacobi Equivalence, Global KKT Positivity, & Scalar Trace-Average Barrier)
1. **PROVED · Exact $R_4$ / Jacobi-Derivative Identity:** Comparing the geometric $R$-series $R_4(M) = a\frac{T_3}{3} + \frac{T_4}{4} - \frac{T_4^{(1)}(C_\infty^a)}{4}$ with the $[R^3]$ coefficient of $F_M'(R) - \frac{d}{dR}((1 - a R) E_1(R, a))$ gives the exact identity
   $$4 R_4(M) + \frac{4}{3} a\big(T_3^{(1)}(C_\infty^a) - T_3(M)\big) \;=\; T_4(M) - \Big(T_4^{(1)}(C_\infty^a) - \tfrac{4}{3} a T_3^{(1)}(C_\infty^a)\Big).$$
   Hence whenever $2 T_3(M) = (3a - 1)^2$ (such as on $C_{3k+1}^{\text{hd}}$), both deficits coincide up to factor 4, explaining the shared exact cancellation $24 R_4(C_{3k+1}^{\text{hd}}) = \frac{3}{8(3k+1)^3}$ and $[R^3](F_M' - ((1-aR)E_1)') = \frac{1}{16(3k+1)^3}$ (precisely the diagonal 4-return $(1/2)^4 / n^3$).
2. **PROVED · Exact Global Sign Identities in Theorem 4's Resolvent KKT Trace Bound:** For every $a > \frac{1}{4}$ and $u = a R \in (0, 1)$,
   $$1 - R(1 - a R) \;=\; \frac{a - \frac{1}{4} + \big(u - \frac{1}{2}\big)^2}{a} \;>\; 0,$$
   and for every $a \ge \frac{1}{3}$ and $u \in (0, 1)$,
   $$\log\frac{e^{-R}/(1 - u)}{e^{-2u}} \;=\; \Big(3 - \frac{1}{a}\Big) u + \sum_{k=2}^\infty \frac{u^k}{k} \;>\; 0 \quad \Longrightarrow \quad \frac{e^{-R}}{1 - u} - e^{-2u} \;>\; 0.$$
   Thus both $c_F(a, u) := a \frac{R e^{-R}(1 - R(1-u))}{(1-u)^3} > 0$ and $\operatorname{RHS}(a, u) := a R^2\big(\frac{e^{-R}}{1-u} - e^{-2u}\big) > 0$ are strictly positive everywhere on $a \in [\frac{1}{3}, \frac{1}{2}], u \in (0, 1)$.
3. **BARRIER · Scalar KKT Trace Average Alone Cannot Contradict $\Delta\Psi_M < 0$ on $u \in (0, u^*(a))$:** Because $c_F(a, u)\cdot (1 - u) E_1(u/a, a) < \operatorname{RHS}(a, u)$ throughout $u \in (0, 0.72]$ for all $a \in [\frac{1}{3}, \frac{2}{5}]$ (and universal Carleman only forces $\Pi_z(a) < 0$ above $u_{\text{KKT}}(1/3) = 0.7799 > u^*(1/3) = 0.7279$), the scalar trace average of Theorem 4's KKT system is always satisfiable by a hypothetical $\Delta\Psi_M < 0$ kernel on $(0, u^*(a))$. Any KKT closure below $u^*(a)$ must use the **entrywise** rate and weight equations $\Gamma_{ji} + b_{ij} \ge p_i$ and $(C^T X p)_i - \tau_i = \text{const}$ (or couple directly with the triangle-cut structure of Theorem 3).

---

## 6. Exact Next Move to Close Unrestricted CH(3)

The kills in Theorems 2–4 leave **one razor-sharp, completely clean, purely symmetric target (OPEN)**:
- **Metric Triangle-Cut Shor SDP (`DualRowTri(G, x) <= Budget(G, x)`):** Adding the 3-edge non-gap triangle cuts $Y_{e_1 e_2} + Y_{e_2 e_3} + Y_{e_3 e_1} \ge -1$ (equivalently, dualizing the local nonnegativity $C_{uv} C_{vw} C_{wu} + C_{uw} C_{wv} C_{vu} \ge 0$ of every non-gap triple!) into the fixed-$G$ dual of Theorem 1's identity kills our $K_4 \square K_3^{\text{Pauli}}$ and $N = 42$ counterexamples immediately while remaining a **purely symmetric, $K$-free convex certificate in $G$ alone**. Testing whether `DualRowTri(G, x) <= Budget(G, x)` holds universally on $a \in (\frac{1}{3}, \frac{3}{8})$ (and extracting the dual triangle-cut multipliers on gap-triangle graphs!) is the exact sharpest next move.
