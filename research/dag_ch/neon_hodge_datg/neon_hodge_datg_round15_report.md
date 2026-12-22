# Round 15 Report — Back to the Coffee Drop Theorem: Barriers 18 & 19, `VSG-TriWedge-USC^+`, Universal PSD-Gap Closure, and `OAI` + Astra #2 Convergence

**Verification:** Standalone lab [`neon_hodge_datg_round15_lab.py`](research/dag_ch/neon_hodge_datg/neon_hodge_datg_round15_lab.py) passed all assertions post-cleanup under `python -B -W error` (`EXIT=0`, `0` warnings, `6.91s`).

---

## Executive Summary

Returning square onto the Coffee Drop Theorem (`Ψ_CX ≥ 0` / `VSG-Tri-CX`) armed with `OAI` and Astra #2 §§4–7 yielded **two project-saving exact barriers**, **one repaired unified cut-polytope vector relaxation (`VSG-TriWedge-USC^+`)**, a **4-line elementary analytic proof closing ALL positive-semidefinite gap kernels $0 \le G \le J,\; G \succeq 0$**, and an **exact structural convergence** between Astra #2 §5 and Coffee Drop:

1. **Barrier 18 (`BARRIER` — Exact Rational & Matrix-Verified Falsification of ALL FOUR Unequalized Relaxations $\Psi_{\text{CX}}$, $\Psi_{\text{CX}}^{\text{sym}}$, `VSG-Tri`, and `VSG-Tri-CX` at Supercritical $g < \frac{1}{3}$):**
   The 60-vertex triangle-free binary oriented graph $D_{60} = \vec{C}_4[T_{11}, C_{19}^{1..6}, T_{11}, C_{19}^{1..6}]$ ($g = \frac{149}{450} < \frac{1}{3}$, $\bar{s} = \frac{301}{900} > \frac{1}{3}$) — and its 4-block continuum limit $\vec{C}_4[T_\infty, C_\infty^{1/3}, T_\infty, C_\infty^{1/3}]$ at $a = \frac{37}{200}$ — directly violate `Capstone.lean §5.5`'s exact definition `psiCX`:
   $$\Psi_{\text{CX}}(D_{60}) = \Psi_{\text{CX}}^{\text{sym}}(D_{60}) = -\frac{19}{405000} = -4.69135802 \times 10^{-5} < 0,$$
   caused by a spurious $-\frac{4}{9}\sigma^2$ divergence leak whenever $\delta_0^* U \ne (d - g) e_0$ (explaining why GPU Phase 8B & Phase 9 Gate C at $n \le 16$ missed it: the finite diagonal $+\frac{1}{3n^2}$ hides the negative window until $n \ge 54$). Replacing the leaky divergence quadratic by $\|\delta_0^* V - (d - g)e_0\|_x^2$ immediately recovers `Phi_USC` $= 2T_3 + 3\operatorname{Var}_x(s) - (3\bar{s}-1)_+^2$, which jumps to $+\frac{3401}{270000} = +0.01259630 > 0$ on $D_{60}$.
2. **Barrier 19 (`BARRIER` — Exact 3-Vertex / 10-Vertex Rank-2 Falsification of Unequalized `VSG-Tri-USC` WITHOUT Gap-Wedge Cuts):**
   Even after repairing the divergence leak to `VSG-Tri-USC`, dropping gap-wedge nonnegativity cuts allows a rank-2 $120^\circ$ gap wedge on $n = 3$ ($x = (\frac{1}{10}, \frac{1}{10}, \frac{4}{5})$, $G_{01} = 1$) or uniform $n = 10$ ($G = K_{1,1} \sqcup \overline{K}_8$, $g = \frac{1}{50}$, $Z = 0$) to satisfy every active triangle cut ($\min L_{ijk} = 0$) while giving exact $\frac{4}{3}\Phi_{\text{USC}}(V, x) = -\frac{1}{625} < 0$. Adding the missing cut-polytope gap-wedge cuts $K^{(k,\pm)}_{ij} := \langle e_0 \pm u_{ki}, e_0 \pm u_{kj}\rangle \ge 0$ restores $S_{\text{out}}^{\text{vec}} \ge 0$ pointwise and jumps the SDP optimum from `-0.001600` to exact `+0.006400 = +4\sigma^2`.
3. **Theorem 62 (`CONJECTURED-PROMISING` universally; `PROVED` on 3 universal regimes + `18/18` Exact Convex SDP Certified Positive):**
   The unified 3-vertex cut-polytope Vector Coffee Drop functional **`VSG-TriWedge-USC^+`** collapses identically to $2\operatorname{tr}((CX)^3) - (3a - 1)_+^2$ on `RowEqualized` (closing unrestricted regular & irregular `CH(3)` in 1 line in `Capstone.lean §5.5`), closes **ALL $g \ge \frac{1}{3}$** in 1 line, closes **ALL $Z \le 3\sigma^2$** (including all $Z = 0$) in 1 line, and is certified strictly positive (`min P = +0.006282`, `min CERT_D = +0.004417`) across all 18/18 hard benchmarks.
4. **Theorem 63 (`PROVED` — 4-Line Elementary Universal PSD-Gap Closure):**
   For **every** symmetric PSD gap matrix $0 \le G = G^T \le J,\; G \succeq 0$ (arbitrary $n$, arbitrary rank, arbitrary irregular $x \in \Delta_n$, covering all continuum disjoint cliques / complete multipartite active graphs $W = K_{p_1,\dots,p_m}$ and all hypergraph co-occurrence kernels!) and all $g \in (0, \frac{5}{12}]$, **even unconstrained** skew cochains $V = -V^T$ (zero $\|V\| \le 1$, zero triangle or wedge cuts!) satisfy:
   $$\frac{4}{3}\Phi_{\text{USC}}(V, x) \;\ge\; \frac{5}{3} s - 4 g^2 + \frac{g^3}{s} \;=\; \frac{5(s - \frac{6}{5} g^2)^2 + \frac{3}{5} g^3(5 - 12 g)}{3 s} \;>\; 0.$$
   Combined with $g \ge \frac{1}{3}$, this completely proves `VSG-TriWedge-USC^+` (and hence unrestricted Coffee Drop) for **ALL PSD gap matrices on ALL $g \in [0, 1]$**.
5. **Theorem 61 (`PROVED` — `OAI` + Astra #2 §5 Convergence):**
   Exact symmetric/skew equalizer split, equal forward/backward gap energy $x^T(I + 3G)x = p^T(I + 3G)p = 3 - 2\lambda$, lifted symmetrized energy $m^T(I + 3G)m = (3 - 2\lambda) - \frac{1}{4} d^T(I + 3G) d$, exact `OAI` operator evaluations $m^T C_0 m = \lambda + \frac{1}{8} d^T(I + 3G) d < \lambda$, and Triangle-Free Variance Laws (`max_err = 8.88e-16`). **Grand Unification:** Astra #2 §5 ($d^T(I + 3G) d < 0 \implies \lambda_{\min}(G) < -\frac{1}{3}$) and Theorem 63 (all $G \succeq 0$ closed unconditionally) isolate the **exact same single remaining obstruction**: the negative eigenspace $(G_X)_-$ of the gap operator $X^{1/2} G X^{1/2}$.

---

## 1. Barrier 18 (`BARRIER` — PROVED): Exact Supercritical Falsification of Unequalized $\Psi_{\text{CX}}$, $\Psi_{\text{CX}}^{\text{sym}}$, `VSG-Tri`, and `VSG-Tri-CX`

### 1.1 Exact Root Cause (Hodge Divergence Leak)
Recall Theorem 49 (Round 11): on any $0/1$ active graph $W = J - G$ and skew vector 1-cochain $V_{ij} = -V_{ji}$ ($\|V_{ij}\| \le W_{ij}$, $u_e = V_e$ on $E_W$), the unequalized functional $\Psi_{\text{CX}}$ from `LeanCH/DATG/Capstone.lean §5.5` has the exact Hodge decomposition:
$$\frac{4}{3}\Psi_{\text{CX}}(V, x) \;=\; \Big\|(\delta_0^* V)_\parallel - \frac{1}{3}(d - g)e_0\Big\|_x^2 + \Big\|(\delta_0^* V)_\perp\Big\|_x^2 - \frac{4}{9}\sigma^2 + \sum_{t \in \mathcal{T}_W} w_t L_t(u) + \sum_{e \in E_W} d_e^{\text{diag}}(1 - \|u_e\|^2) + \frac{1}{3}\sum_{i=1}^n x_i^3 - \frac{1}{3}(1 - 3g)^2.$$
Because $\delta_0^* V$ is **not** pinned to $(d - g)e_0$ when `RowEqualized` is dropped, the coefficient $-\frac{4}{9}\sigma^2$ creates a genuine negative leak on irregular triangle-free orientations ($L_t \equiv 0$, $T_3 = 0$) whenever $g \uparrow \frac{1}{3}$ and $\sigma^2 > \frac{9}{4}\|\delta_0^* V\|_x^2$!

### 1.2 Exact Continuum and Smallest Finite Binary Witnesses
Take the triangle-free blow-up $\vec{C}_4[T_\infty, C_\infty^{1/3}, T_\infty, C_\infty^{1/3}]$ with block masses $(a, b, a, b)$ ($a + b = \frac{1}{2}$). Then $T_3 = 0$, $d_0 = a$, $d_1 = \frac{4}{3} b$, $g = 2a^2 + \frac{8}{3} b^2$, $\sigma^2 = 4ab(\frac{4}{3}b - a)^2$, $\langle d - g, Ux\rangle_x = 0$, and $\|\delta_0^* U\|_x^2 = \frac{2}{3} a^3$.
- **Exact Continuum Witness ($a = \frac{37}{200},\; b = \frac{63}{200}$):**
  - $g = \frac{6661}{20000} = 0.3330500 < \frac{1}{3}$, $\sigma^2 = 0.0128729$,
  - $\frac{4}{3}\Psi_{\text{CX}} = \frac{4}{3}\Psi_{\text{CX}}^{\text{sym}} = -\frac{3507}{50000000} = -7.01400000 \times 10^{-5} < 0$,
  - Repaired $\Phi_{\text{USC}} = \frac{5128137}{400000000} = +0.01282034 > 0$.
- **Smallest Exact Finite Binary Oriented Witness ($n = 60$, uniform $x = \frac{1}{60}\mathbf{1}$, $C = A + \frac{1}{2}I$):**
  $$D_{60} \;:=\; \vec{C}_4\big[T_{11},\; C_{19}^{1..6},\; T_{11},\; C_{19}^{1..6}\big].$$
  - $T_3(A) = 0$ (strictly triangle-free), $g = \frac{149}{450} = 0.3311111 < \frac{1}{3}$, $\bar{s} = \frac{301}{900} = 0.3344444 > \frac{1}{3}$,
  - Directly verified against `Capstone.lean §5.5`'s exact 2-term formula $\Psi_{\text{CX}}(C, x) = g(1-2g) + S_{\text{out}} - 2\operatorname{tr}(CXCXGX)$ (`err = 8.12e-17`):
    $$\Psi_{\text{CX}}(D_{60}) \;=\; \Psi_{\text{CX}}^{\text{sym}}(D_{60}) \;=\; -\frac{19}{405000} \;=\; -4.69135802 \times 10^{-5} \;<\; 0.$$
  - Immediately falsifies ALL FOUR unequalized conjectures ($\Psi_{\text{CX}} \ge 0$, $\Psi_{\text{CX}}^{\text{sym}} \ge 0$, `VSG-Tri`, and `VSG-Tri-CX`) at supercritical $g < \frac{1}{3}$!
  - On $D_{60}$, $s_{\min} = 0.29167 < \frac{1}{3}$ (not `RowEqualized`), and repaired scalar `Phi_USC` survives comfortably:
    $$\Phi_{\text{USC}}(D_{60}) \;=\; 2 T_3 + 3\operatorname{Var}_x(s) - (3\bar{s} - 1)^2 \;=\; \frac{3401}{270000} \;=\; +0.01259630 \;>\; 0.$$
  - *Why GPU Phase 8B & Phase 9 Gate C ($n \le 16$) missed it:* the finite diagonal term $+\frac{1}{3n^2}$ exceeds $1.3 \times 10^{-3}$ at $n = 16$ and masks the $-1.18 \times 10^{-4}$ leak until $n \ge 54$.

---

## 2. Barrier 19 (`BARRIER` — PROVED): Exact 3-Vertex / 10-Vertex Rank-2 Falsification of `VSG-Tri-USC` Without Gap-Wedge Cuts

Repairing the divergence leak by replacing the leaky divergence term with $\|\delta_0^* V - (d - g\mathbf{1})e_0\|_x^2$ gives the exact vector lift of `Phi_USC`:
$$\frac{4}{3}\Phi_{\text{USC}}(V, x) \;=\; g(1 - 2g) + 2\sigma^2 - \frac{1}{3} Z + \sum_{k,i,j} x_k x_i x_j G_{ij}\langle V_{ki}, V_{kj}\rangle - \sum_{i,j} x_i x_j (d_i - d_j)\langle e_0, V_{ij}\rangle \;=\; 4 S_{\text{out}}^{\text{vec}}(V, x) + 4\sigma^2 - \frac{4}{3} Z,$$
where $4 S_{\text{out}}^{\text{vec}}(V, x) := \sum_{k,i,j} x_k x_i x_j G_{ij}\langle W_{ki} e_0 + V_{ki},\; W_{kj} e_0 + V_{kj}\rangle$.

**Exact Counterexample (Rank-2 $120^\circ$ Gap Wedge):**
Take $n = 3$ with weights $x = (\frac{1}{10}, \frac{1}{10}, \frac{4}{5})$ and single gap edge $G_{01} = G_{10} = 1$ — or equivalently uniform $n = 10$ with $G = K_{1,1} \sqcup \overline{K}_8$ ($g = \frac{1}{50}$, $\sigma^2 = \frac{1}{625}$, $Z = 0$). Set $V_{k, 0} = u_1 = (-\frac{1}{2}, \frac{\sqrt{3}}{2})$, $V_{k, 1} = u_2 = (-\frac{1}{2}, -\frac{\sqrt{3}}{2})$ for $k \ge 2$, and $V = 0$ elsewhere.
- Every active triangle $(k, k', 0)$ has $L_{k k' 0} = 1 - \|u_1\|^2 = 0 \ge 0$ (`min L_ijk = +1.11e-16`), and $\|V_{ij}\| \le W_{ij}$ everywhere.
- Yet $\langle e_0 + u_1, e_0 + u_2\rangle = -\frac{1}{2} < 0$, making $4 S_{\text{out}}^{\text{vec}} = -\frac{1}{125}$ overwhelm $+4\sigma^2 = +\frac{4}{625}$:
  $$\frac{4}{3}\Phi_{\text{USC}}(V, x) \;=\; -\frac{1}{125} + \frac{4}{625} \;=\; -\frac{1}{625} \;=\; -0.00160000 \;<\; 0 \qquad (\text{F1–F2 err} = 1.73 \times 10^{-18}).$$
- **Exact Repair (`Gap-Wedge Cuts`):** Scalar orientations $C_{ki} = \frac{1}{2}(W_{ki} + U_{ki}) \ge 0$ automatically satisfy $C_{ki} C_{kj} \ge 0$ and $C_{ik} C_{jk} \ge 0$, whose exact vector Gram cuts are the metric/cut-polytope triangle inequalities on $\{e_0, u_{ki}, u_{kj}\}$:
  $$K^{(k, \pm)}_{ij} \;:=\; \langle e_0 \pm u_{ki},\; e_0 \pm u_{kj}\rangle \;=\; 1 \pm \langle e_0, u_{ki} + u_{kj}\rangle + \langle u_{ki}, u_{kj}\rangle \;\ge\; 0 \qquad (G_{ij} > 0,\; W_{ki} = W_{kj} = 1).$$
  On the compressed $n = 4$ SDP ($x = (0.1, 0.1, 0.4, 0.4)$, $G_{01} = 1$), adding $K^{(k,\pm)}_{ij} \ge 0$ jumps the exact SDP optimum from `P = D = -0.001600` to exact **`P = D = +0.006400 = +4\sigma^2`**!

---

## 3. Theorem 61 (`PROVED`): `OAI` + Astra #2 §5 Equalizer & Coffee-Drop Symmetrization Laws

Let $(V, A)$ be any triangle-free oriented graph ($G = J - I - A - A^T$, $U = A - A^T$, $C = A + \frac{1}{2} I$, $C_t = I + (2+t)A + (1-t)A^T$ for $t \in [0, 1]$). Suppose $C_t x = C_t^T p = \lambda \mathbf{1}$ ($x, p \in \Delta_n$, $m := \frac{x+p}{2} \in \Delta_n$, $d := p - x$). Then:

1. **(61A — Exact Symmetric/Skew Equalizer Split):**
   $$(I + 3G)\, m + \frac{1 + 2t}{2}\, U d \;=\; (3 - 2\lambda)\mathbf{1}, \qquad (1 + 2t)\, U m \;=\; -\frac{1}{2}(I + 3G)\, d.$$
   *Proof:* Rewrite $C_t = \frac{3}{2} J - \frac{1}{2}(I + 3G) + \frac{1 + 2t}{2} U$ and $C_t^T = \frac{3}{2} J - \frac{1}{2}(I + 3G) - \frac{1 + 2t}{2} U$, then add and subtract $C_t x = \lambda \mathbf{1}$ and $C_t^T p = \lambda \mathbf{1}$. $\square$
2. **(61B — Equal Forward/Backward Gap Energy & Lifted Symmetrized Energy):**
   Taking the inner product of $(1+2t)Um = -\frac{1}{2}(I+3G)d$ with $m$ (using $m^T U m = 0$) yields $m^T(I + 3G) d = 0$, hence:
   $$x^T (I + 3G) x \;=\; p^T (I + 3G) p \;=\; 3 - 2\lambda, \qquad m^T (I + 3G) m \;=\; (3 - 2\lambda) - \frac{1}{4}\, d^T (I + 3G) d.$$
   In particular, at every Astra #2 §5 rising failure ($d^T(I + 3G)d < 0$), $m^T(I + 3G)m > 3 - 2\lambda$ strictly, AND $\lambda_{\min}(G) < -\frac{1}{3}$! $\square$
3. **(61C — Exact `OAI` Operator Evaluations at $m$):**
   Substituting (61A) into $C_0 m = \frac{3}{2}\mathbf{1} - \frac{1}{2}(I + 3G)m + \frac{1}{2} Um$ and $C_0^T m$ gives:
   $$C_0 m \;=\; \lambda\mathbf{1} + \frac{1+2t}{4} U d - \frac{1}{4(1+2t)}(I + 3G) d, \qquad C_0^T m \;=\; \lambda\mathbf{1} + \frac{1+2t}{4} U d + \frac{1}{4(1+2t)}(I + 3G) d,$$
   with $m^T C_0 m = m^T C_0^T m = \lambda + \frac{1}{8} d^T(I + 3G) d < \lambda$. By `OAI` on $m \in \Delta_n$, $\exists i, j$: $(C_0 m)_i \le 1$ and $(C_0^T m)_j \le 1$. $\square$
4. **(61D — Exact Triangle-Free Variance Laws):**
   For **any** triangle-free oriented graph $(V, A)$ and **any** $w \in \Delta_n$ ($s = Cw$, $\tilde{s} = C^T w$, $\bar{s} = \frac{1-g}{2}$), since $T_3(C) = \frac{1}{8}\sum w_k^3$ identically:
   $$\Phi_{\text{USC}}(A, w) \;=\; 3\operatorname{Var}_w(s) + \frac{1}{4}\sum_{k=1}^n w_k^3 - (3\bar{s} - 1)^2, \qquad \Psi_{\text{CX}}(A, w) \;=\; \operatorname{Var}_w(s) - 2\operatorname{Cov}_w(s, \tilde{s}) + \frac{1}{4}\sum_{k=1}^n w_k^3 - (3\bar{s} - 1)^2.$$
   (All identities 61A–61D verified on Astra 11v across $t \in \{0, 0.25, 0.5, 0.75, 1.0\}$ to `max_err = 8.88e-16`.)
5. **(61E — Astra #2 §4 Dual-LP $\leftrightarrow$ Coffee-Drop 2-Step Path Bridge):**
   In the dual of Astra #2 §4.3's `OAI.Pruning` LP for $M$, the flow variable $\phi_{ijk} \ge 0$ lives on 2-step gap paths $i \to j \to k$ ($(i, k) \in G$); setting $\phi_{ijk} = \kappa x_i x_j x_k$ yields total gap-path flow $\kappa\operatorname{tr}(AXAXGX)$ — literally Coffee Drop's cubic term.

---

## 4. Theorem 63 (`PROVED` — 4-Line Elementary Proof): Universal PSD-Gap Closure

**Theorem 63.** *Let $0 \le G = G^T \le J$ be **any** symmetric positive semidefinite gap matrix ($G \succeq 0$, arbitrary $n$, arbitrary rank) and $x \in \Delta_n$ be **any** probability vector with $g = x^T G x \in (0, \frac{5}{12}]$ and $s = \|Gx\|_x^2 = g^2 + \sigma^2$. Then for **every unconstrained** skew-symmetric vector 1-cochain $V_{ij} = -V_{ji} \in \mathbb{R}^r$ (requiring NO norm bound $\|V_{ij}\| \le W_{ij}$, NO triangle cuts $L_t \ge 0$, and NO gap-wedge cuts $K^{(k,\pm)}_{ij} \ge 0$!):*
$$\frac{4}{3}\Phi_{\text{USC}}(V, x) \;\ge\; 2 s - 4 g^2 + \frac{g^3}{s} - \frac{1}{3} Z \;\ge\; \frac{5}{3} s - 4 g^2 + \frac{g^3}{s} \;=\; \frac{5\big(s - \frac{6}{5} g^2\big)^2 + \frac{3}{5} g^3(5 - 12 g)}{3 s} \;>\; 0.$$

**Complete 4-Line Proof:**
1. *Spectral Bessel + Skew-Symmetry:* Let $G_X := X^{1/2} G X^{1/2} = \sum_{\alpha=1}^r \lambda_\alpha \psi_\alpha \psi_\alpha^T$ ($\lambda_\alpha > 0$, $\|\psi_\alpha\|_2 = 1$), $\phi_\alpha := X^{-1/2}\psi_\alpha$ ($L^2(x)$-orthonormal), $c_\alpha := \langle \mathbf{1}, \phi_\alpha\rangle_x$, and $\mathbf{1}_\perp := \mathbf{1} - \sum_\alpha c_\alpha \phi_\alpha$ ($\|\mathbf{1}_\perp\|_x^2 = 1 - \sum c_\alpha^2$). Define $A_{\beta,\alpha} := \sum_{k,i} x_k x_i \phi_{\beta,k} \phi_{\alpha,i} V_{ki} = -A_{\alpha,\beta}$ and $r_\alpha := \sum_{k,i} x_k x_i (\mathbf{1}_\perp)_k \phi_{\alpha,i} V_{ki}$. By Bessel's inequality in $L^2(x)$ on $Y_k^{(\alpha)} := \sqrt{\lambda_\alpha}\sum_i x_i \phi_{\alpha,i} V_{ki}$:
   $$\sum_{k,i,j} x_k x_i x_j G_{ij}\langle V_{ki}, V_{kj}\rangle \;=\; \sum_{k=1}^n x_k \sum_{\alpha=1}^r \|Y_k^{(\alpha)}\|^2 \;\ge\; \sum_{\alpha < \beta} (\lambda_\alpha + \lambda_\beta)\|A_{\alpha,\beta}\|^2 + \frac{1}{1 - \sum c_\alpha^2}\sum_{\alpha=1}^r \lambda_\alpha \|r_\alpha\|^2.$$
2. *Exact Completing the Square:* Since $d = Gx = \sum_\alpha \lambda_\alpha c_\alpha \phi_\alpha$, the linear term is $-\sum_{i,j} x_i x_j (d_i - d_j)\langle e_0, V_{ij}\rangle = 2\sum_{\alpha<\beta} c_\alpha c_\beta (\lambda_\alpha - \lambda_\beta)\langle e_0, A_{\beta,\alpha}\rangle + 2\sum_\alpha \lambda_\alpha c_\alpha \langle e_0, r_\alpha\rangle$. Completing the square on every pair $(\alpha, \beta)$ and every $\alpha$, and noting $\sum_\alpha \lambda_\alpha c_\alpha^2 = g$ and $(\lambda_\alpha - \lambda_\beta)^2 = (\lambda_\alpha + \lambda_\beta)^2 - 4\lambda_\alpha\lambda_\beta$, the $(1 - \sum c_\alpha^2) g$ cancels identically:
   $$\text{Quad} + \text{Lin} \;\ge\; -g + \sum_{\alpha,\beta=1}^r \frac{2(\lambda_\alpha c_\alpha^2)(\lambda_\beta c_\beta^2)}{\lambda_\alpha + \lambda_\beta}.$$
3. *One-Line Cauchy–Schwarz + $Z \le s$:* Let $w_\alpha := \lambda_\alpha c_\alpha^2 \ge 0$ ($\sum w_\alpha = g$, $\sum \lambda_\alpha w_\alpha = \|d\|_x^2 = s$). By Cauchy–Schwarz, $\sum_{\alpha,\beta} \frac{2 w_\alpha w_\beta}{\lambda_\alpha + \lambda_\beta} \ge \frac{2(\sum w_\alpha)^2}{\sum_{\alpha,\beta} w_\alpha w_\beta (\lambda_\alpha + \lambda_\beta)} = \frac{2 g^4}{2 g s} = \frac{g^3}{s}$. Since $0 \le G_{ki} \le 1$, $Z = \sum x_i x_j x_k G_{ij} G_{jk} G_{ki} \le \sum x_i x_j x_k G_{ij} G_{jk} = s$.
4. *Sum of Squares:* Substituting into $g(1 - 2g) + 2\sigma^2 - \frac{1}{3} Z = g + 2s - 4g^2 - \frac{1}{3} Z$ cancels $\pm g$ identically:
   $$\frac{4}{3}\Phi_{\text{USC}}(V, x) \;\ge\; 2s - 4g^2 + \frac{g^3}{s} - \frac{1}{3} Z \;\ge\; \frac{5}{3} s - 4g^2 + \frac{g^3}{s} \;=\; \frac{5(s - \frac{6}{5}g^2)^2 + \frac{3}{5} g^3(5 - 12 g)}{3 s} \;>\; 0 \quad \forall g \in \left(0, \frac{5}{12}\right). \qquad \square$$

**Corollary (`PROVED`):** Combining Theorem 63 ($g \le \frac{5}{12}$) with Theorem 62(2) ($g \ge \frac{1}{3}$) **completely proves `VSG-TriWedge-USC^+` (and hence `Phi_USC >= 0` and unrestricted regular & irregular Coffee Drop `2 tr((CX)^3) >= (3a - 1)^2`!) for EVERY PSD gap kernel $0 \le G \le J,\; G \succeq 0$ on ALL $g \in [0, 1]$** — including ALL continuum disjoint cliques / complete multipartite active graphs $W = K_{p_1,\dots,p_m}$ with arbitrary unequal weights $p \in \Delta_m$ and ALL hypergraph clique-cooccurrence kernels! *(Verified symbolically in SymPy + numerically on `400` random PSD kernels, `170` with $g \le \frac{5}{12}$: `max_spec_err = 1.33e-15`, `min closed-form bound = +0.00409694`, `min unconstrained phi43 = +0.09234107`.)*

---

## 5. Theorem 62 (`CONJECTURED-PROMISING` / `PROVED` on 3 Regimes): Unified Cut-Polytope Vector Coffee Drop (`VSG-TriWedge-USC^+`)

Define the unified 3-vertex cut-polytope Vector Coffee Drop functional over skew 1-cochains $V_{ij} = -V_{ji} \in \mathbb{R}^r$, $\|V_{ij}\| \le W_{ij}$, satisfying BOTH 3-vertex cut-polytope inequalities on the augmented Gram system $\{e_0\} \cup \{u_e : e \in E_W\}$ ($L_{ijk} \ge 0$ on active triangles and $K^{(k,\pm)}_{ij} \ge 0$ on gap wedges):
$$\frac{4}{3}\Phi_{\text{USC}}^+(V, x) \;=\; \Big\|\delta_0^* V - (d - g\mathbf{1})e_0\Big\|_x^2 + \sum_{t \in \mathcal{T}_W} w_t L_t(u) + \sum_{e \in E_W} d_e^{\text{diag}}(1 - \|u_e\|^2) + \frac{1}{3}\sum_{i=1}^n x_i^3 - \frac{1}{3}(1 - 3g)_+^2 \;=\; 4 S_{\text{out}}^{\text{vec}}(V, x) + 4\sigma^2 - \frac{4}{3} Z + \frac{1}{3}(1 - 3g)_-^2.$$

### Proved Unconditional Regimes
- **`RowEqualized` Collapse:** When $\delta_0^* V = (d - g\mathbf{1})e_0$, collapses identically to $\frac{4}{3}(2\operatorname{tr}((CX)^3) - (3a - 1)_+^2)$, closing unrestricted regular & irregular `CH(3)` in 1 line.
- **All $g \ge \frac{1}{3}$ (1 line):** $(1 - 3g)_+^2 = 0 \implies \frac{4}{3}\Phi_{\text{USC}}^+ \ge \frac{1}{3}\sum x_i^3 \ge 0$ (permanently eliminates all subcritical $\Phi$-composition attacks!).
- **All $Z \le 3\sigma^2$ (1 line, incl. ALL $Z = 0$):** $K^{(k,+)}_{ij} \ge 0 \implies S_{\text{out}}^{\text{vec}} \ge 0 \implies \frac{4}{3}\Phi_{\text{USC}}^+ \ge 4\sigma^2 - \frac{4}{3} Z \ge 0$ (kills Barrier 19 identically!).
- **All PSD gap matrices $G \succeq 0$ on ALL $g \in [0, 1]$ (Theorem 63, 4 lines).**

### Exact Convex PDHG SDP Verification (`18/18` Certified Strictly Positive!)
| Benchmark | Continuum | $g$ | $\sigma^2$ | $Z$ | SDP Primal `P` | Certified Dual `CERT_D` |
|---|---|---|---|---|---|---|
| `Astra_11v_w` | False | 0.2730 | 0.00138 | 0.01830 | `+0.006282` | `+0.004417` |
| `C7_12_skew` | False | 0.2752 | 0.00170 | 0.00000 | `+0.006817` | `+0.006816` |
| `B18_10v_small` | False | 0.3165 | 0.01016 | 0.04688 | `+0.014563` | `+0.014268` |
| `B19_n4_sym` | False | 0.0200 | 0.00160 | 0.00000 | `+0.006400` | `+0.006400` |
| `B19_n4_asym` | False | 0.0250 | 0.00313 | 0.00000 | `+0.012500` | `+0.012500` |
| `K4_U_K11_U_C2` | False | 0.1856 | 0.02878 | 0.04147 | `+0.071875` | `+0.071868` |
| `Irreg_K44_U_2iso` | False | 0.2304 | 0.02986 | 0.00000 | `+0.119439` | `+0.119439` |
| `Rook4x3_U_3iso` | False | 0.3010 | 0.01599 | 0.03412 | `+0.051151` | `+0.049100` |
| `Irreg_C6_U_K6` | False | 0.3196 | 0.02353 | 0.09243 | `+0.052298` | `+0.051712` |
| `18v_Eclipse_reg` | False | 0.3333 | 0.00000 | 0.05144 | `+0.013446` | `+0.010603` |
| `18v_Eclipse_skew` | False | 0.3289 | 0.00125 | 0.05407 | `+0.018733` | `+0.015502` |
| `Cont_4K3_skew` | True | 0.2686 | 0.00415 | 0.07629 | `+0.098796` | `+0.098796` |
| `RandFin_0..2` (3 finite) | False | 0.262–0.321 | 0.012–0.027 | 0.008–0.045 | `+0.033438..+0.076416` | `+0.031661..+0.074809` |
| `RandCont_3..5` (3 cont.) | True | 0.218–0.301 | 0.012–0.014 | 0.049–0.083 | `+0.080199..+0.104922` | `+0.076102..+0.100297` |

---

## 6. Exact Single Remaining Global Target (`OPEN`) & Round 16 Strategy

Both Astra #2 §5 ($d^T(I + 3G)d < 0 \implies \lambda_{\min}(G) < -\frac{1}{3}$) and Theorem 63 (all $G \succeq 0$ closed unconditionally in 4 lines) now pinpoint **ONE SINGLE REMAINING OBSTRUCTION**: the **negative eigenspace $(G_X)_-$ of the gap operator $G_X = X^{1/2} G X^{1/2}$** when $g < \frac{1}{3}$ and $Z > 3\sigma^2$.

**Sharpest Round 16 One-Shot Proof Strikes:**
1. **Spectral-Splitting Hodge Dual for `VSG-TriWedge-USC^+`:** Decompose $G_X = (G_X)_+ - (G_X)_-$. Theorem 63 ALREADY controls $(G_X)_+$ (and its linear term) with zero cuts; use active triangle curl cuts $L_t \ge 0$ and gap-wedge cuts $K^{(k,\pm)}_{ij} \ge 0$ (whose exact dual matrix is the weighted simplicial coboundary operator $\delta_1^* \operatorname{diag}(\mu) \delta_1$ + wedge-star operator) **solely to dominate $(G_X)_-$**!
2. **Exploit Theorem 61B–C Directly on Astra #2's $C_t$-Equalizer:** Combine $m^T(I + 3G)m = (3 - 2\lambda) - \frac{1}{4} d^T(I + 3G)d$, $(1+2t)Um = -\frac{1}{2}(I+3G)d$, and `OAI` on $m$ ($C_0 m$ and $C_0^T m$ having $\min \le 1$) to bound $|d^T(I + 3G)d|$ directly against the active triangle curl / `OAI.Pruning` budget!
