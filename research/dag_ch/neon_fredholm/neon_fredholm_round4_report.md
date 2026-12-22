# Round 4 Report: Analytic, Hermitian, KKT, and Schur-Complement Anatomy of the Fredholm–Binomial Generating Function $\Psi_M(z)$

**Status summary.** Unrestricted closure of $\Delta\Psi_M(z) \ge 0$ and $G_q(h_q; M) \ge 0$ on $a \in (1/3, 3/8)$ remains **OPEN** (zero Zeno $a < c$ constant-polishing appears in this report). Directly attacking the generating function $\Psi_M(z)$ and its Carleman–Fredholm determinant $F_M(R) := -\log\det_3(I - R M)$ yields **six core results**:
1. **PROVED (Theorem 1):** Exact closed-form **Lambert-$W$ Euler product** $\det_2(I - R C_\infty^a) = \prod_{m \ne 0}(1 - e^{-s_m(R)})$, exact real-axis equivalence $\Delta\Psi_M(z) \ge 0 \iff F_M(R) \ge (1 - a R) E_1(R, a)$, and unconditional Carleman closure for all soft kernels on $u = a R \ge u^*(a)$ ($u^*(1/3) = 0.727943$, $u^*(3/8) = 0.638216$, $u^*(1/2) = 0$).
2. **KILLED (Theorem 2):** The L4 GPU candidate $F_M(R) \ge F_{C_\infty^a}(R)$ is **KILLED** arbitrarily close to $a = 1/3^+$ — both by an exact all-$k$ closed-form defect $-\frac{8k+1}{48(3k+1)^3}$ on half-diagonal $C_{3k+1}^{1..k}$ and by zero-diagonal binary oriented graphs ($C_4[P_{19}]$ at $a = 7/19$, Paley $P_{43}$ at $a = 21/43$). Meanwhile the $(1 - a R)$-weighted single-winding bound, its $R$-series $R_q(M) \ge 0$, and its Jacobi derivative $F_M'(R) \ge \frac{d}{dR}((1-aR)E_1)$ all survive (with exact razor-edge cancellation $+\frac{1}{16 n^3} > 0$ on $C_{3k+1}^{\text{hd}}$).
3. **PROVED + KILLED (Theorem 3):** Exact **Hermitian Schur-skew factorization** $F_M(R) = F_{S X}(R) + \mathcal{E}_{G, K}(R)$ on all $a > 1/4, R \in [0, 1/a)$ (eliminating all complex eigenvalues and non-normality); monotone skew-damping on all PSD-gap kernels; **universal all-$q \ge 3$ and all-$R$ closure for every symmetric soft kernel ($K = 0$)**; and kill of universal $K$-monotonicity on indefinite $G_P$.
4. **PROVED + KILLED (Theorem 4):** Exact general-$q$ and infinite-order resolvent KKT trace bounds for $Q_q$ and $\Delta\Psi_M(z)$ (strictly positive on active arcs even at $T_3 = 0$), **fixed-order $n = 16$ escape of Turn 53's strict local-minimum trap $C_{16}^{\text{trap}}$** for $Q_4$ and $\Delta\Psi_M(z)$ ($u > 0.115359$), and **exact kill of Turn 53's Forest Theorem** at $q \ge 4$ and $F_M(R)$.
5. **PROVED + BARRIER (Theorem 5):** Exact Schur-complement vertex-deletion and rank-1 bypass identity $\det(I - R M) = \det(I - R(M_{V'} + R c_v r_v^T))$ preserving $T_1 = T_2 = 0$ on triangle-free graphs while turning 4-cycles into 3-cycles, together with exact 1-vertex deletion deficit ($\text{ratio} = \frac{3a+3}{3a-1} \to \infty$) and transitive-shortcut capacity barriers.
6. **BARRIER (Theorem 6):** Exact 3-eigenvalue **hexagonal all-trace-nonnegative pseudo-spectrum** $\{a, 2^{-1/3} a e^{\pm i\pi/3}\}$ satisfying all Schur bounds plus $T_3 = 0$ and $T_j > 0$ for every $j \ge 4$ on $a \in (1/3, \frac{1}{2 + 2^{-2/3}}) \approx (1/3, 0.380234)$ yet violating $G_3$ and $\Delta\Psi_M(z)$, plus an $a = 1/3$ pure-spectrum barrier up to $u = 0.6991$ (within $0.0288$ of Theorem 1's Carleman closure $u^* = 0.7279$).

Every identity, symbolic Sturm check, rational witness, and numerical verification is independently replayed with exit code `0` in `0.59s` by [neon_fredholm_round4_lab.py](neon_fredholm_round4_lab.py).

---

## 0. Notation

For a finite soft kernel $(C, x)$ ($C \ge 0$, $C + C^T \le J$, $\operatorname{diag}(C) \in \{0, \frac{1}{2}\}$, $x \in \Delta_n$, $a = \min_i (Cx)_i$, $M = C \operatorname{diag}(x)$, $T_j = \operatorname{tr}(M^j)$), set $P = \frac{1}{a} M$, $R(z) = z e^{a R(z)}$ ($z = R e^{-a R}$, $u = a R \in [0, 1)$), $F_M(R) := -\log\det_3(I - R M) = \sum_{j=3}^\infty \frac{T_j(M)}{j} R^j$, and
$$\Psi_M(z) := e^{-R(z)}\!\left(1 + \frac{F_M(R(z))}{1 - a R(z)}\right) = 1 - z + \left(\frac{1}{2} - a\right) z^2 + \Delta\Psi_M(z), \qquad \Delta\Psi_M(z) = \sum_{q=3}^\infty G_q(q a - 1; M)\, z^q.$$
When row-equalized ($Cx = a\mathbf{1}$), set $v = \sqrt{x}$, $P_\perp = I - v v^T$, $S = \frac{1}{2}(C + C^T)$, $K = \frac{1}{2}(C - C^T)$, $G = J - 2 S$, $g = 1 - 2a$, $G_P = P_\perp X^{1/2} G X^{1/2} P_\perp$, and $K_P = P_\perp X^{1/2} K X^{1/2} P_\perp$.

---

## 1. PROVED · Exact Lambert-$W$ Euler Product of $\det_2(I - R C_\infty^a)$ & Real-Axis Equivalence

### Theorem 1 (PROVED · Delay-ODE Euler Product, Single-Winding Equivalence, & Unconditional Large-$u$ Closure)
Let $a \in (0, \frac{1}{2}]$, $R \in [0, 1/a)$, $u = a R \in [0, 1)$, and $z = R e^{-a R} \in [0, \frac{1}{ea})$. Define the nonzero Lambert-$W$ roots of the delay-differential characteristic equation $s + R = R e^{a s}$:
$$s_m(R) \;:=\; -R - \frac{1}{a} W_m(-u e^{-u}) \qquad (m \in \mathbb{Z} \setminus \{0\}).$$
1. **Strict Right-Half-Plane Location:** For every $u \in (0, 1)$ and every $m \in \mathbb{Z} \setminus \{0\}$, **$\operatorname{Re}(s_m(R)) > 0$** (with unique real root $s_{-1}(R) \sim \frac{2(1-u)}{a}$ as $u \to 1^-$).
2. **Exact Closed-Form Euler Product for $C_\infty^a$:** The regularized Carleman–Fredholm determinant of the continuum circular interval $C_\infty^a$ satisfies
   $$\boxed{\;\det_2(I - R C_\infty^a) \;=\; \det_3(I - R C_\infty^a) \;=\; \prod_{m \in \mathbb{Z} \setminus \{0\}} \Big(1 - e^{-s_m(R)}\Big)\;}$$
   with exact $k$-winding decomposition ($k \ge 1$):
   $$-\log\det_3^{(k)}(I - R C_\infty^a) \;=\; \frac{1}{k}\sum_{m \in \mathbb{Z} \setminus \{0\}} e^{-k s_m(R)} \;=\; \sum_{m > k/a} \frac{(m a - k)^{m-1}}{m!} R^m e^{-(m a - k) R}.$$
3. **Exact Real-Axis Equivalence of $\Delta\Psi_M(z) \ge 0$:** For every $a \in [\frac{1}{3}, \frac{1}{2}]$ and $R \in [0, 1/a)$, letting
   $$E_1(R, a) \;:=\; -\log\det_3^{(1)}(I - R C_\infty^a) \;=\; \sum_{m \ne 0} e^{-s_m(R)} \;=\; e^R\!\left(1 - R e^{-a R} + \Big(\tfrac{1}{2} - a\Big) R^2 e^{-2 a R}\right) - 1,$$
   we have the exact identity
   $$\boxed{\;\Delta\Psi_M(z) \;=\; \frac{e^{-R}}{1 - a R}\Big[F_M(R) \;-\; (1 - a R)\, E_1(R, a)\Big]\;}$$
   Thus $\Delta\Psi_M(z) \ge 0$ on $z \in (0, \frac{1}{ea})$ holds **if and only if** $F_M(R) \ge (1 - a R) E_1(R, a)$ on $R \in (0, 1/a)$ (whose $R \to 0^+$ limit is precisely sharp CH(3), $2 T_3(M) \ge (3a - 1)^2$).
4. **Unconditional Large-$u$ Real-Axis Closure (All Soft Kernels, All Orders):** By Round 1 Theorem 4(3) ([neon_fredholm_report.md](neon_fredholm_report.md#L82-L83)), $F_M(R) \ge -\log(1 - u) - u - \frac{1 - a}{2a} u^2$ for every row-equalized soft kernel. Consequently, **$\Delta\Psi_M(z) > 0$ holds unconditionally for every finite soft kernel of every order** on $u \in [u^*(a), 1)$, where $u^*(1/3) = 0.727943$, $u^*(0.35) = 0.692920$, $u^*(3/8) = 0.638216$, $u^*(0.40) = 0.579086$, $u^*(0.45) = 0.433231$, and $u^*(1/2) = 0$ (exact).

*Proof.* (1) Write $w = -a(s + R) = t + i\eta$ so $w e^w = -u e^{-u} \in (-e^{-1}, 0)$. For $\eta = 0$ and $s \ne 0$, the unique real root is $W_{-1}(-u e^{-u}) < -1 < -u$, giving $s_{-1}(R) > 0$. For $\eta > 0$, $\operatorname{Im}(w e^w) = 0$ gives $t = -\eta\cot\eta$ and $\operatorname{Re}(w e^w) = -e^t \frac{\eta}{\sin\eta} < 0$ requires $\sin\eta > 0$. On $\eta \in (0, \pi)$, $\phi(\eta) := \frac{\eta}{\sin\eta} e^{-\eta\cot\eta}$ satisfies $(\log\phi)'(\eta) = \frac{(\eta - \sin\eta\cos\eta)^2 + \sin^4\eta}{\eta\sin^2\eta} > 0$, so $\phi(\eta) > \phi(0^+) = e^{-1} > u e^{-u}$ — excluding all roots in $(0, \pi)$. Hence $\eta > 2\pi$, forcing $e^t = \frac{u e^{-u}}{\eta/\sin\eta} < \frac{e^{-1}}{2\pi}$, so $t < -1 < -u$ and $\operatorname{Re}(s) = -\frac{t + u}{a} > 0$.
(2) On $\mathbb{R}/\mathbb{Z}$, $(I - R C_\infty^a)$ has eigenvalues $1 - R\lambda_k = g(2\pi i k)$ where $g(s) = \frac{s + R - R e^{a s}}{s}$. Differentiating $\log g(s)$ with respect to $R$ and applying Cauchy's residue theorem to $\frac{1}{e^s - 1}\frac{1 - e^{a s}}{s + R - R e^{a s}}$ equates the imaginary-axis poles $s = 2\pi i k$ ($\frac{d}{dR}\log\det_2(I - R C_\infty^a)$) to the open-RHP simple zeros $s = s_m(R)$ ($\sum_{m \ne 0} \frac{d}{dR}\log(1 - e^{-s_m(R)})$); integrating from $R = 0$ yields the Euler product.
(3) By Round 1 Theorem 2 ([neon_fredholm_report.md](neon_fredholm_report.md#L33-L42)), for $a \in [\frac{1}{3}, \frac{1}{2}]$, $e^{-R} E_1(R, a) = \sum_{m=3}^\infty \frac{(ma-1)^{m-1}}{m!} z^m = (1 - z + (\frac{1}{2}-a)z^2) - e^{-R}$; substituting into $\Delta\Psi_M(z)$ gives (3). (4) Follows directly from Round 1 Theorem 4(3). $\square$

---

## 2. KILLED · Naive Determinant Dominance $F_M(R) \ge F_{C_\infty^a}(R)$ & Surviving Replacements

### Theorem 2 (KILLED · Exact All-$k$ Kill of $F_M(R) \ge F_{C_\infty^a}(R)$ Down to $a \to (1/3)^+$)
The positive-$R$ determinant dominance inequality $F_M(R) \ge F_{C_\infty^a}(R)$ (which survived the L4 GPU's 512-kernel sweep) is **KILLED** arbitrarily close to $a = \frac{1}{3}^+$ in **both** the half-diagonal and zero-diagonal binary oriented graph models:

1. **Exact All-$k$ Half-Diagonal Family ($a_k \to \frac{1}{3}^+$):** For every integer $k \ge 1$, let $n = 3k + 1$ and $C_{3k+1}^{\text{hd}}$ be the half-diagonal circular interval on $\mathbb{Z}_n$ with steps $\{1, \dots, k\}$ and diagonal $\frac{1}{2}$, so $a_k = \frac{2k + 1}{2(3k+1)} = \frac{1}{3} + \frac{1}{6(3k+1)} \to \frac{1}{3}^+$. Then:
   $$T_3\big(C_{3k+1}^{\text{hd}}\big) \;=\; T_3\big(C_\infty^{a_k}\big) \;=\; \frac{1}{8 n^2}, \qquad \boxed{\;T_4\big(C_{3k+1}^{\text{hd}}\big) - T_4\big(C_\infty^{a_k}\big) \;=\; -\frac{8 k + 1}{48 (3k + 1)^3} \;<\; 0\;}$$
   Hence $F_{C_{3k+1}^{\text{hd}}}(R) < F_{C_\infty^{a_k}}(R)$ for all small $R > 0$ (explicitly at $u = 0.5$: $-3.468 \times 10^{-3}$ at $k = 1$, $-1.551 \times 10^{-4}$ at $k = 8$).
2. **Zero-Diagonal Binary Oriented Graph Kills:** Lexicographic Paley substitution $C_{3k+1}^{1..k}[P_p]$ transports the defect to zero-diagonal binary oriented graphs arbitrarily close to $a = \frac{1}{3}^+$. Concrete finite witnesses:
   - **$C_4[P_{19}]$** ($n = 76$, binary oriented, $a = \frac{7}{19} \approx 0.3684$): $F_M(0.7/a) - F_{C_\infty^{7/19}}(0.7/a) = -1.977 \times 10^{-3} < 0$.
   - **Paley tournament $P_{43}$** ($n = 43$, binary tournament, $a = \frac{21}{43}$): $F_M(0.7/a) - F_{C_\infty^{21/43}}(0.7/a) = -2.660 \times 10^{-3} < 0$.
3. **Exact Surviving Replacements (OPEN) & Razor-Edge Cancellation:** Every witness above **passes** $\Delta\Psi_M(z) \ge 0$ ($\iff F_M(R) \ge (1 - a R) E_1(R, a)$) as well as two natural strengthenings (both showing zero violations across all structured kernels and 30-restart analytical-gradient L-BFGS-B probes):
   - **Geometric $R$-series:** $R_q(M) := [R^q]\big(\frac{F_M(R)}{1 - a R} - E_1(R, a)\big) = \sum_{j=3}^q a^{q-j}\frac{T_j(M)}{j} - \frac{T_q^{(1)}(C_\infty^a)}{q} \ge 0$ ($q \ge 3$), with exact identity $24 R_4(M) = 4a(2T_3 - (3a-1)^2) + [6 T_4 - (4a-1)(1-2a)(10a-3)]$ on $a \in [\frac{1}{3}, \frac{1}{2}]$.
   - **Jacobi derivative bound:** $F_M'(R) = R^2 \operatorname{tr}(M^3(I - R M)^{-1}) \ge \frac{d}{dR}\big((1 - a R) E_1(R, a)\big)$ on $a \in [\frac{1}{3}, \frac{1}{2}]$. On $C_{3k+1}^{\text{hd}}$, the $R^3$-coefficient exhibits an exact cancellation of $-\frac{8k}{48 n^3}$ against $+\frac{4}{3} a_k T_3 = +\frac{8k+4}{48 n^3}$:
     $$T_4\big(C_{3k+1}^{\text{hd}}\big) - \Big(T_4(C_\infty^{a_k}) - \tfrac{4}{3} a_k T_3(C_\infty^{a_k})\Big) \;=\; +\frac{1}{16 (3k + 1)^3} \;>\; 0,$$
     leaving precisely the diagonal 4-return contribution $(1/2)^4 / n^3$!

*Proof of (1).* In $2 C_{3k+1}^{\text{hd}}$ (diagonal $1$, steps $1..k$ weighted $2$), $3k < 3k+1$ forbids any 3-step wrap, leaving only $(0,0,0)$ so $T_3 = \frac{n}{(2n)^3} = \frac{1}{8n^2} = T_3(C_\infty^{a_k})$. For 4-steps, $(0,0,0,0)$ gives $1$ and wrapping to $3k+1$ uses four nonzero steps $s_i \in \{1,\dots,k\}$ with $y_i = k - s_i \ge 0$ summing to $k - 1$, counted by $\binom{k+2}{3}$; thus $T_4 = \frac{1 + 16\binom{k+2}{3}}{16 n^3}$, while $T_4(C_\infty^{a_k}) = \frac{2(k+1)^3 - 1}{12 n^3}$. Subtracting gives $-\frac{8k+1}{48 n^3}$. $\square$

---

## 3. PROVED + KILLED · Exact Hermitian Schur-Skew Factorization & Universal All-$q$ Closure for Symmetric Soft Kernels ($K = 0$)

### Theorem 3 (PROVED · Exact Hermitian Split, PSD-Gap Skew Monotonicity, & All-$q$ Symmetric Closure)
Let $(C, x)$ be a row-equalized soft kernel with $a > \frac{1}{4}$ and $R \in [0, 1/a)$.
1. **Universal Strict Positivity & Exact Hermitian Factorization:** By Round 2 Theorem D2 ([neon_fredholm_round2_report.md](neon_fredholm_round2_report.md)), $\lambda_{\min}(G_P) \ge -\sqrt{g(1-g)} > -2a$, so $H_P(R) := I + \frac{R}{2} G_P \succ 0$ universally on $R \in [0, 1/a]$. Setting the real skew-symmetric operator $A_P(R) := H_P(R)^{-1/2} K_P H_P(R)^{-1/2}$, all complex eigenvalues and non-normality drop out identically:
   $$\boxed{\;F_M(R) \;=\; F_{S X}(R) \;+\; \mathcal{E}_{G, K}(R), \qquad \mathcal{E}_{G, K}(R) \;:=\; \frac{1}{2}\Big(R^2 \|K_P\|_F^2 \;-\; \log\det\!\big(I + R^2 A_P(R)^T A_P(R)\big)\Big)\;}$$
   In particular, using $\log\det(I + X) \le \operatorname{tr}(X)$ gives the sharp spectral lower bound (exact to $O(R^3)$):
   $$\mathcal{E}_{G, K}(R) \;\ge\; \frac{R^3}{4}\sum_{\alpha, \beta} |\langle u_\alpha, K_P u_\beta \rangle|^2\, \frac{\gamma_\alpha + \gamma_\beta + \frac{R}{2}\gamma_\alpha \gamma_\beta}{\big(1 + \frac{R}{2}\gamma_\alpha\big)\big(1 + \frac{R}{2}\gamma_\beta\big)} \qquad \Big(G_P = \sum_\alpha \gamma_\alpha u_\alpha u_\alpha^T\Big).$$
2. **PROVED · Monotone Skew-Damping Deformation on PSD-Gap Kernels:** Whenever $G_P \succeq 0$ (including every equalized soft tournament), along $C(t) = S + t K$ ($t \in [0, 1]$),
   $$\frac{d}{dt} F_{(S + t K) X}(R) \;=\; t R^2 \Big[\|K_P\|_F^2 - \operatorname{tr}\!\big(A_P^T A_P (I + t^2 R^2 A_P^T A_P)^{-1}\big)\Big] \;\ge\; 0 \qquad \forall\, R \in [0, 1/a),$$
   so symmetrization $C \mapsto S = \frac{1}{2}(C + C^T)$ monotonically decreases $F_M(R)$ and $\Delta\Psi_M(z)$ at every $R \in (0, 1/a)$.
3. **PROVED · Universal All-$q \ge 3$ and All-$R$ Closure for ALL Symmetric Soft Kernels ($K = 0$):** For **every** symmetric soft kernel $S = S^T \in [0, \frac{1}{2}]^{n \times n}$ with **arbitrary** order $n$, **arbitrary** weights $x \in \Delta_n$, and **no row equalization required**,
   $$G_q(h_q; S X) \;\ge\; 0 \qquad (\forall\, q \ge 3,\; \forall\, a \in (1/q, 1/2]), \qquad F_{S X}(R) \;\ge\; (1 - a R) E_1(R, a) \qquad (\forall\, a \in [1/3, 1/2],\; \forall\, R \in [0, 1/a)).$$
4. **KILLED · Universal Monotonicity in $K$ on Indefinite $G_P$:** Whenever $G_P$ has negative eigenvalues, $\mathcal{E}_{G, K}(R)$ can be strictly negative (e.g. $C_4^{\text{hd}}$ at $a = \frac{3}{8}, u = 0.5$: $F_M = 0.03300 < F_{SX} = 0.07031$, $\mathcal{E}_{G,K} = -0.03731 < 0$), whereas on $C_4$ ($a = \frac{1}{4}$), symmetrizing $C(t) = (1-t)C_4 + t C_4^T$ decreases $T_4$ from $\frac{1}{64}$ to $\frac{1}{128}$ — proving $F_M(R)$ is neither globally convex nor globally monotone under skew damping.

*Proof of (1) and (3).* (1) By Round 1 Theorem 4, $\det(I - R M) = (1 - a R)\det(H_P(R) - R K_P) = (1 - a R)\det(H_P(R))\det(I - R A_P(R))$. Since $A_P(R)$ is real skew-symmetric, $\det(I - R A_P(R)) = \det(I + R^2 A_P(R)^T A_P(R))^{1/2}$; subtracting $R T_1 + \frac{R^2}{2} T_2$ with $T_2 = a^2 + \frac{1}{4}\operatorname{tr}(G_P^2) - \|K_P\|_F^2$ yields the exact split.
(3) Put $W = 2 S \in [0, 1]^{n \times n}$ with $d_i = (W x)_i \ge 2a$ and $\bar{d} = \sum x_i d_i \ge 2a$. Summing $x_i x_j x_k W_{ij} W_{jk} W_{ki} \ge x_i x_j x_k W_{ij}(W_{ik} + W_{jk} - 1)$ and applying Cauchy–Schwarz gives weighted Goodman's inequality $8 T_3(S X) = \operatorname{tr}((W X)^3) \ge \bar{d}(2\bar{d}-1) \ge 2a(4a-1)_+$. Meanwhile $\widetilde{S} = X^{1/2} S X^{1/2}$ is real symmetric with $\lambda_1(\widetilde{S}) \ge v^T \widetilde{S} v = \bar{d}/2 \ge a$, so $T_{2m}(S X) \ge a^{2m}$ for all $m \ge 1$. For $q \ge 9$, the single $j = 4$ term gives $\frac{\binom{q}{4} 3! a^4}{(qa-1)^3} \ge \frac{64(q-1)(q-2)(q-3)}{27 q^3} > 1$ (since $64(q-1)(q-2)(q-3) - 27 q^3 = 37 s^3 + 615 s^2 + 2783 s + 1821 > 0$ at $q = s + 9$). For $q = 3, \dots, 8$, exact symbolic Sturm verification in [neon_fredholm_round4_lab.py](neon_fredholm_round4_lab.py) certifies $\binom{q}{3} 2 h_q^{q-3}\frac{a(4a-1)_+}{4} + \sum_{\text{even } j=4}^q \binom{q}{j}(j-1)! h_q^{q-j} a^j \ge h_q^{q-1}$ on the entire interval $a \in (1/q, 1/2]$. Summing $\sum_{q=3}^\infty G_q(qa-1; S X) z^q \ge 0$ gives $F_{S X}(R) \ge (1 - a R) E_1(R, a)$ on $a \in [\frac{1}{3}, \frac{1}{2}]$. $\square$

---

## 4. PROVED + KILLED · Exact Resolvent KKT, Fixed-Order Trap Escape, and Forest Theorem Breakdown

### Theorem 4 (PROVED + KILLED · Infinite-Order Resolvent KKT vs Turn 53 Local-Minimum Traps & Forest Failure)
1. **PROVED · Exact General-$q$ KKT Trace Bound:** At any positive-weight equalized local minimum $(C, x, a)$ of $Q_q(h_q; M)$ ($a > 1/q$), the exact row-price sum is $\Pi_q(a) = -\frac{\partial Q_q}{\partial a} = -q!\, q\big(G_{q-1}(h_q; M) + \frac{h_q^{q-2}}{q!}\big) \ge 0$, and summing $\Gamma_{ji} + b_{ij} = p_i$ against $x_i x_j C_{ij}$ forces
   $$\sum_{j=3}^q \binom{q}{j}(j-1)!\,\big(q^2 a - j\big)\, h_q^{q-1-j}\, T_j(M) \;\le\; q(q-1) a\, h_q^{q-2}.$$
   At $q = 4$, this simplifies exactly to **$Q_4(h_4; M) + 2 T_3(M) \le (4a - 1)^2 (1 - a)$**.
2. **PROVED · Exact Infinite-Order Resolvent KKT of $\Delta\Psi_M(z)$ (Non-Degenerate at $T_3 = 0$):** At fixed $z \in (0, \frac{1}{ea})$ ($R = R(z)$), the entire infinite-order rate gradient $\frac{1}{x_i x_j}\frac{\partial \Delta\Psi_M}{\partial C_{ij}}$ collapses to **one single resolvent matrix**:
   $$\Gamma_z(M) \;=\; \frac{e^{-R} R^3}{1 - a R}\, M (I - R M)^{-1} C.$$
   Unlike $\nabla_C T_3 = 3(C X C)^T$ (which vanishes identically on every active arc when $T_3 = 0$), $\Gamma_z(M)$ is **strictly entrywise positive on every active arc of any strongly connected triangle-free digraph**. Its exact closed-form score price $\Pi_z(a) := -\frac{\partial}{\partial a}\Delta\Psi_M(z)$ is
   $$\Pi_z(a) \;=\; \frac{R^2 e^{-R}}{1 - a R} - R^2 e^{-2aR} - \frac{R e^{-R}(1 - R(1 - a R))}{(1 - a R)^3} F_M(R) - \frac{R^4 e^{-R}}{(1 - a R)^2} \operatorname{tr}\!\big(M^3 (I - R M)^{-1}\big),$$
   and combining $\sum x_i x_j C_{ij} \Gamma_{ji} \le a\,\Pi_z(a)$ cancels $(1 - a R) + a R = 1$ to yield the exact KKT trace bound
   $$\frac{R^3 e^{-R}}{(1 - a R)^2}\operatorname{tr}\!\big(M^3 (I - R M)^{-1}\big) + a\frac{R e^{-R}(1 - R + a R^2)}{(1 - a R)^3} F_M(R) \;\le\; a R^2\!\left(\frac{e^{-R}}{1 - a R} - e^{-2aR}\right).$$
3. **PROVED · Fixed-Order Escape of Turn 53's §4.4 Strict Local-Minimum Trap:** On Turn 53's strict local minimum $C_{16}^{\text{trap}}$ ($n = 16$, $S = \{1, 2, 3, 5, 7, 10\}$, half-diag, $a = \frac{13}{32}$; [dag_turn53_global_datg.md](dag_turn53_global_datg.md#L262-L288)), $C_{16}^{\text{trap}}$ **escapes KKT at fixed order $n = 16$** for $Q_4$ (arc violation $+1.5625$), $Q_5, Q_6$, and for $\Delta\Psi_M(z)$ at **every $u > 0.115359$** ($z > 0.253022$); it even escapes *fixed-$a$* KKT of $F_M(R)$ at $u = 0.9$ via reverse-arc descent (`arc - rev = +0.1108 > 0`).
4. **KILLED · Turn 53's Forest Theorem Fails at $q \ge 4$ and $F_M(R)$:** While $T_3$ is concave along every bidirectional cycle circulation (forcing bidirectional pairs to form a forest at a $Q_3$-minimum), $T_4$ and $F_M(R)$ are strictly **convex** along bidirectional cycles due to $+\operatorname{tr}((K_P^T K_P)^2)$: on $C(t) = (1 - t) C_4 + t C_4^T$ ($a = \frac{1}{4}$), $T_3(C(t)) \equiv 0$ identically while
   $$T_4(C(t)) \;=\; \frac{2 + 2(1 - 2t)^4}{256}$$
   attains its **unique strict minimum $\frac{1}{128}$ at the bidirectional 4-cycle $t = \frac{1}{2}$** (half the binary value $\frac{1}{64}$), and $F_{C(1/2)}(0.5/a) < F_{C_4}(0.5/a)$ strictly.

---

## 5. PROVED + BARRIER · Schur-Complement Vertex-Deletion & Bypass Factorization of $F_M(R)$

### Theorem 5 (PROVED + BARRIER · Exact Schur Deletion & Triangle-Free Rank-1 Bypass)
For any zero-diagonal oriented graph ($T_1 = T_2 = 0$, $C_{ii} = 0$, $C_{ij} C_{ji} = 0$) and any vertex $v$ with $V' = V \setminus \{v\}$, out-row $r_v^T = M_{v, V'}$, and in-column $c_v = M_{V', v}$:
1. **Exact Schur Deletion & Rank-1 Bypass Identities (PROVED):** For every $R \in [0, 1/a)$,
   $$F_M(R) - F_{M_{V'}}(R) \;=\; -\log\!\big(1 - R^2 r_v^T (I - R M_{V'})^{-1} c_v\big) \;=\; \log\!\Big(\big((I - R M)^{-1}\big)_{vv}\Big),$$
   $$\boxed{\;\det(I - R M) \;=\; \det\!\Big(I - R\, M^{(v)}(R)\Big), \qquad M^{(v)}(R) \;:=\; M_{V'} + R\, c_v r_v^T.\;}$$
   On **every triangle-free oriented graph** ($r_v^T c_v = 0$, $r_v^T M_{V'} c_v = 0$), the $(n-1) \times (n-1)$ bypassed kernel $M^{(v)}(R)$ preserves **$T_1(M^{(v)}(R)) = T_2(M^{(v)}(R)) = 0$ identically** while converting 4-cycles through $v$ into 3-cycles:
   $$T_3\big(M^{(v)}(R)\big) \;=\; 3 R\, (M^4)_{vv} \;>\; 0,$$
   and its row sums $(M^{(v)}(R) \mathbf{1})_i = a - (1 - a R) x_v \mathbf{1}_{i \in I_v}$ approach $a$ uniformly as $R \to (1/a)^-$.
2. **Exact Induction Barriers Identified (BARRIER):**
   - *Naive 1-vertex deletion deficit:* Deleting $v$ drops $\min_i (C_{V'} x')_i$ to $a' = \frac{a - x_v}{1 - x_v}$, creating a linear $O(R^3)$ induction deficit $(3a-1)^2 - (1-x_v)(3a-1-2x_v)^2 = x_v(3a-1)(3a+3) + O(x_v^2)$ against the actual tight Schur term $2(M^3)_{vv} = x_v(3a-1)^2$ — a gap ratio $\frac{3a+3}{3a-1} \to \infty$ as $a \to (\frac{1}{3})^+$.
   - *Rank-1 bypass capacity overflow:* Whenever a transitive shortcut arc $i \to j$ ($i \in I_v, j \in O_v$) already exists, $C^{(v)}_{ij} = 1 + R x_v > 1$ breaks the pair bound $C + C^T \le J$ (verified on $C_7^{1,2}$: `max_pair = 1.300` and $C_{10}^{1,2,3}$: `max_pair = 1.200` at $u = 0.6$, whereas $C_4$ has no transitive shortcuts and stays at `max_pair = 1.000`).

---

## 6. BARRIER · Hexagonal All-Trace-Nonnegative Pseudo-Spectrum (Exact Limit of Spectral Methods)

### Theorem 6 (BARRIER · Exact 3-Eigenvalue Hexagonal Pseudo-Spectrum Passing All Schur Bounds & All $T_j \ge 0$)
1. **All-Trace-Nonnegative Barrier Across $(1/3, 3/8]$:** Set $a_{\max}^{\text{hex}} := \frac{1}{2 + 2^{-2/3}} \approx 0.380234 > \frac{3}{8}$. For **every** $a \in \big(\frac{1}{3},\, a_{\max}^{\text{hex}}\big]$, consider the 3-eigenvalue hexagonal pseudo-spectrum
   $$\lambda_1 = a, \qquad \lambda_{2,3} = 2^{-1/3} a\, e^{\pm i \pi/3}$$
   (balanced to $T_1 = T_2 = 0$ by $N \to \infty$ infinitesimal negative real eigenvalues). It satisfies:
   - Spectral radius $|\lambda_k| \le a$ and **all** Schur–Frobenius bounds ($X_2 = \frac{1}{2} 2^{-2/3} a^2 \le \frac{a(1-2a)}{2}$, $Y_2 = 3 X_2 \le a^2 + X_2$),
   - **$T_3 = 0$ and $T_j = a^j\big(1 + 2^{1 - j/3}\cos(\frac{j\pi}{3})\big) > 0$ for EVERY integer $j \ge 4$** (so *every* trace-nonnegativity consequence of $M \ge 0$ holds!),
   - **Yet violates $G_3(3a-1; M) \ge 0$ and $\Delta\Psi_M(z) \ge 0$ for all small $z > 0$!**
2. **Tightness of Theorem 1's Carleman Window at $a = 1/3$:** Dropping $T_3 \ge 0$, the exact hexagonal spectrum $\{\frac{1}{3},\, \frac{1}{3} e^{\pm i\pi/3}\}$ satisfies $|\lambda_k| = a$, $\operatorname{tr}(G_P^2) = g(1-g) = \frac{2}{9}$, and $4\|K_P\|_F^2 = 4a^2 + \operatorname{tr}(G_P^2) = \frac{2}{3}$, yet violates $F_M(R) \ge (1 - a R) E_1(R, a)$ on the entire range **$u \in (0, 0.699096)$** — within **$0.0288$** of Theorem 1(4)'s 1-line Carleman closure $u \ge 0.727943$!

---

## 7. Exact Strategic Diagnosis for Unrestricted Closure

Combining Theorems 1–6 narrows the unrestricted proof of $\Delta\Psi_M(z) \ge 0$ (and CH(3)) to **one exact structural equation**:
$$F_M(R) \;=\; \underbrace{F_{S X}(R)}_{\ge\, (1 - a R) E_1(R, a)\;\text{(PROVED, Thm 3)}} \;+\; \underbrace{\frac{1}{2}\Big(R^2 \|K_P\|_F^2 - \log\det\!\big(I + R^2 A_P(R)^T A_P(R)\big)\Big)}_{\mathcal{E}_{G, K}(R)}.$$
- **Closed unconditionally:** all symmetric kernels ($K = 0$, Theorem 3), all PSD-gap kernels ($G_P \succeq 0$, Theorem 3), all $a \ge \frac{9-\sqrt{33}}{8}$ (Round 1 Theorem 7), and all $u = a R \ge u^*(a)$ ($0.7279$ at $a = \frac{1}{3}$, Theorem 1).
- **Ruled out decisively:** naive $F_M(R) \ge F_{C_\infty^a}(R)$ (Theorem 2), universal skew-damping monotonicity (Theorem 3), Forest Theorem at $q \ge 4$ (Theorem 4), naive 1-vertex Schur deletion & unconstrained rank-1 bypass (Theorem 5), and **any** purely spectral or trace-positivity ($T_j \ge 0$ for all $j$) argument below $a \approx 0.3802$ (Theorem 6).
- **Exact next move:** Bound the skew-coupling energy $-\mathcal{E}_{G, K}(R)$ (or equivalently $\operatorname{tr}((I + \frac{R}{2} G_P)^{-1} K_P^T (I + \frac{R}{2} G_P)^{-1} K_P) - \|K_P\|_F^2$) directly against the Goodman symmetric surplus $F_{S X}(R) - (1 - a R) E_1(R, a)$ using **entrywise nonnegativity $C \ge 0$ and pair-capacity disjointness $2|K_{ij}| \le 1 - G_{ij}$** ($4 K^{\circ 2} = J - I - G$ on binary orientations) — OR exploit the **non-degenerate resolvent KKT** of $\Delta\Psi_M(z)$ (Theorem 4) at small $u \in (0, u^*(a))$ where every Turn 53 trap escapes at fixed order.
