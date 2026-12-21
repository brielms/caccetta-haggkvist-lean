# Fredholm–Binomial All-$q$ Closure: Lambert-$W$ Equivalence, Universal LHP/Tournament Proofs, and Non-Normal Operator Bounds

**Status summary.** Unrestricted Caccetta–Häggkvist at $q = 3$ and at general cutoff $q \ge 3$ — as well as the unrestricted Fredholm–Binomial Conjecture $G_q(h_q; M) \ge 0$ on the open window $a \in \big(1/q,\,(9-\sqrt{33})/8\big)$ — remain **OPEN**. This note establishes **seven complete all-$q$ theorems (PROVED)**, pinpoints **four exact obstructions (KILLED / BARRIER)**, and identifies the exact operator-theoretic mechanism that remains to close the gap. Every algebraic identity, symbolic Sturm-root check, and exact rational interval-arithmetic certificate is independently replayed with exit code `0` by the standalone verification script [neon_fredholm_lab.py](neon_fredholm_lab.py).

---

## 0. Setup and Notation

Let $(C, x)$ be a finite soft kernel: $C \in [0, 1]^{n \times n}$, $C + C^T \le J$, $\operatorname{diag}(C) \in \{0, \frac{1}{2}\}$, $x \in \Delta_n$ ($\sum x_i = 1$, $x_i > 0$ after deleting zero-weight sites), $X = \operatorname{diag}(x)$, $v = \sqrt{x}$ ($\|v\|_2 = 1$), $a = \min_i (Cx)_i \in (0, \frac{1}{2}]$, $M = C X$, $\widetilde{M} = X^{1/2} C X^{1/2}$, and $T_j(M) = \operatorname{tr}(M^j)$. Set
$$h_q := (q a - 1)_+, \qquad G_q(h_q; M) := \sum_{j=3}^q \frac{h_q^{q-j}}{(q-j)!}\frac{T_j(M)}{j} - \frac{h_q^{q-1}}{q!}, \qquad Q_q(h_q; M) := q!\, G_q(h_q; M) = \sum_{j=3}^q \binom{q}{j} h_q^{q-j} (j-1)!\, T_j(M) - h_q^{q-1}.$$
When rows are equalized ($Cx = a\mathbf{1}$), put $G = J - C - C^T$, $K = \frac{1}{2}(C - C^T)$, $S = \frac{1}{2}(C + C^T) = \frac{1}{2}(J - G)$, $g = 1 - 2a = v^T \widetilde{G} v$, $P = I - v v^T$, $G_P = P \widetilde{G} P$, $K_P = P \widetilde{K} P$, $d_i = (Gx)_i$, $\gamma = \max_i d_i$, and $\sigma^2 = \sum_i x_i (d_i - g)^2$.

---

## 1. PROVED · Exact Generating-Function Anatomy: Lambert-$W$, Laplace–Beta, and $C_\infty^a$

### Theorem 1 (PROVED · Universal $q$-Independent Lambert-$W$ Generating Function & Exact $q \to \infty$ Asymptotic)
Let $w = z e^{-a z}$ with principal Lagrange–Bürmann inverse
$$z(w) = -\frac{1}{a} W_0(-a w) = \sum_{m=1}^{\infty} \frac{m^{m-1} a^{m-1}}{m!}\, w^m \qquad \left(|w| < \frac{1}{e a}\right).$$
Define the **$q$-independent** Carleman–Fredholm generating function
$$\mathcal{G}(w; M, a) \;:=\; \frac{e^{-z(w)}}{1 - a z(w)}\Big(-\log\det_3\big(I - z(w) M\big)\Big) \;-\; \big(1 - e^{-z(w)}\big),$$
where $-\log\det_3(I - z M) = -\log\det(I - z M) - z T_1 - \frac{z^2}{2} T_2 = \sum_{j=3}^\infty \frac{T_j(M)}{j} z^j$. Then:

1. **Exact Coefficient Equivalence:** For **every** integer $q \ge 3$ with $q a > 1$,
   $$[w^q]\,\mathcal{G}(w; M, a) \;=\; G_q(q a - 1; M).$$
2. **Exact Matrix-Integral Representation:** For every $q \ge 3$, $h \ge 0$, and matrix $M$,
   $$\sum_{j=3}^q \frac{h^{q-j}}{(q-j)!}\frac{\operatorname{tr}(M^j)}{j} \;=\; \frac{1}{(q-3)!} \int_0^\infty e^{-t} \int_0^1 s^2 \operatorname{tr}\!\Big(M^3\big(h I + s t M\big)^{q-3}\Big)\,ds\,dt.$$
3. **Exact Asymptotic Closure for Every Fixed Kernel ($q \to \infty$):** For every row-equalized nonnegative matrix $M$ with spectral radius $a > 0$ and algebraic multiplicity $m_a \ge 1$ of the Perron eigenvalue $+a$ (including imprimitive matrices such as $C_p$), $w = \frac{1}{e a}$ is the **unique** singularity of $\mathcal{G}(w; M, a)$ on $|w| = \frac{1}{e a}$, and
   $$\frac{\sum_{j=3}^q \frac{(qa-1)^{q-j}}{(q-j)!}\frac{T_j(M)}{j}}{(q a - 1)^{q-1}/q!} \;\sim\; m_a \cdot \frac{a}{2}\, q \log q \;\longrightarrow\; +\infty \qquad (q \to \infty).$$

*Proof.* By Cauchy's formula under $w = z e^{-a z}$, $dw/w^{q+1} = (1 - a z) e^{q a z} z^{-q-1}\, dz$, so $[w^q]\frac{H(z(w))}{1 - a z(w)} = [z^q](e^{q a z} H(z))$ for any analytic $H$. Taking $H(z) = e^{-z}(-\log\det_3(I - z M))$ gives $[z^q](e^{(qa-1)z}(-\log\det_3(I - zM)))$. Meanwhile Abel–Lagrange inversion of $e^{-z(w)}$ yields $1 - e^{-z(w)} = \sum_{q=1}^\infty \frac{(qa-1)^{q-1}}{q!} w^q$. This proves (1). For (2), expand $(h I + s t M)^{q-3}$ and use $\int_0^1 s^{k+2}\,ds = \frac{1}{k+3}$, $\int_0^\infty t^k e^{-t}\,dt = k!$. For (3), since $z(w)$ has strictly positive Taylor coefficients, $|z(w)| \le z(|w|) \le z(\frac{1}{ea}) = \frac{1}{a}$ on $|w| \le \frac{1}{ea}$ with equality iff $w = \frac{1}{ea}$; hence $|z(w)\lambda_k| < 1$ for every eigenvalue $|\lambda_k| \le a$ everywhere on $|w| = \frac{1}{ea}$ except $w = \frac{1}{ea}$, where $1 - a z(w) \sim \sqrt{2(1 - e a w)}$ and $-\log\det(I - z(w) M) \sim \frac{m_a}{2} \log\frac{1}{1 - e a w}$. Flajolet–Sedgewick transfer yields $[w^q]\mathcal{G} \sim \frac{m_a e^{-1/a}}{2\sqrt{2\pi}} q^{-1/2}(\log q)(e a)^q$, while $(qa-1)^{q-1}/q! \sim \frac{e^{-1/a}}{\sqrt{2\pi}\,a} q^{-3/2}(e a)^q$. $\square$

### Theorem 2 (PROVED · Exact Continuum Circular Interval $C_\infty^a$ Identity & Origin of $\binom{q}{j}$)
For the continuum circular interval $C_\infty^a$ on $\mathbb{R}/\mathbb{Z}$ ($a \in (0, \frac{1}{2}]$), let $T_j^{(1)}(C_\infty^a) = \frac{1}{(j-1)!}\sum_{r=0}^j (-1)^r \binom{j}{r}((j-r)a - 1)_+^{j-1} \le T_j(C_\infty^a)$ be the single-winding ($k=1$) return density. Then:
$$-\log\det_3^{(1)}(I - z C_\infty^a) \;=\; \sum_{m > 1/a} \frac{(m a - 1)^{m-1}}{m!}\, z^m e^{-(m a - 1)z} \;=\; e^z - 1 - \sum_{m=1}^{\lfloor 1/a \rfloor} \frac{(m a - 1)^{m-1}}{m!}\, z^m e^{-(m a - 1)z}.$$
Equivalently, in Lambert-$W$ coordinates $w = z e^{-a z}$,
$$e^{-z(w)}\big(-\log\det_3^{(1)}(I - z(w) C_\infty^a)\big) \;=\; \sum_{m > 1/a} \frac{(m a - 1)^{m-1}}{m!}\, w^m.$$
Multiplying by $\frac{1}{1 - a z(w)} = \sum_{r=0}^\infty \frac{(r a)^r}{r!} w^r$ and extracting $[w^q]$ yields, for **every** $q \ge 3$ and **every** $a \in (1/q, 1/2]$,
$$Q_q(h_q; C_\infty^a) \;\ge\; Q_q^{(1)}(h_q; C_\infty^a) \;=\; \sum_{m=3}^{q-1} \binom{q}{m} (m a - 1)_+^{m-1} \big((q - m) a\big)^{q - m} \;\ge\; 0,$$
with **exact equality $0$** on $a \in (1/q, 1/(q-1)]$.

*Proof.* Set $m = j - r$ in $\sum_{j=3}^q \binom{q}{j} h_q^{q-j} \sum_{r=0}^j (-1)^r \binom{j}{r} ((j-r)a-1)_+^{j-1}$ and use $\binom{q}{j}\binom{j}{m} = \binom{q}{m}\binom{q-m}{j-m}$: the inner sum collapses to $\binom{q}{m}(ma-1)_+^{m-1}(h_q - (ma-1))^{q-m} = \binom{q}{m}(ma-1)_+^{m-1}((q-m)a)^{q-m}$, whose $m=q$ term cancels $-h_q^{q-1}$ identically. $\square$

- **KILLED (Stronger Generating-Function Variants):**
  1. Dropping $(1 - a z(w))^{-1}$ from $\mathcal{G}(w; M, a)$ replaces $(qa-1)$ by $(j a - 1)$: $[w^q](e^{-z(w)}(-\log\det_3(I-z(w)M)) - (1 - e^{-z(w)})) = \sum_{j=3}^q \frac{(qa-1)^{q-1-j}}{(q-j)!}\frac{ja-1}{j} T_j - \frac{(qa-1)^{q-1}}{q!}$, which vanishes identically on $C_\infty^a$ for all $a \in (1/q, 1/2]$ but is **KILLED** by the directed 3-cycle $C_3$ at $q = 4, a = 1/3$ (giving $-1/648 < 0$). This explains why the factor $(1 - a z(w))^{-1}$ — and hence the exact binomial weight $\binom{q}{j}$ — is uniquely forced.
  2. Pointwise real-axis dominance $-\log\det_3(I - z M) \ge -\log\det_3^{(1)}(I - z C_\infty^a)$ is **KILLED** at $a = 1/2$ by $C = \frac{1}{2} J$, since $T_3(\frac{1}{2} J) = T_3(C_\infty^{1/2}) = \frac{1}{8}$ while $T_4(\frac{1}{2} J) = \frac{1}{16} < T_4(C_\infty^{1/2}) = \frac{1}{12}$.

---

## 2. PROVED · All-$q$ Structural Reductions (Rank-1, Equalization, Paley Equivalence, Propagation, Substitution)

### Theorem 3 (PROVED · Universal All-$q$ Reductions)
1. **Rank-1 Constant Kernels ($C = a J$):** For **every** $q \ge 3$ and $a \in (1/q, 1/2]$, $G_q(h_q; a J) \ge 0$ (strict for all $q \ge 4$, and at $q=3$ iff $a < 1/2$). Specifically:
   - At $q=3$: $2a^3 - (3a-1)^2 = (1-2a)(4a - 1 - a^2) \ge 0$.
   - At $q=4$: the $j=3$ term alone satisfies $8 a^3 - (4a-1)^2 = (1-2a)(6a - 1 - 4a^2) \ge 0$, and $T_4 = a^4 > 0$.
   - At all $q \ge 5$: setting $u = qa \in (1, q/2]$, $\frac{\binom{q}{3} \cdot 2 a^3}{(qa-1)^2} = \frac{(q-1)(q-2)}{3 q^2}\frac{u^3}{(u-1)^2} \ge \frac{9(q-1)(q-2)}{4 q^2} = 1 + \frac{5q^2 - 27q + 18}{4q^2} > 1$ (since $\min_{u>1}\frac{u^3}{(u-1)^2} = \frac{27}{4}$ at $u=3$ and $5q^2-27q+18 > 0$ for $q \ge 5$).
2. **Universal Row Equalization (All $q \ge 3$):** In both zero-diagonal and half-diagonal models, $G_q(h_q; M) \ge 0$ reduces without loss of generality to $C x = a \mathbf{1}$ with $x > 0$. In the half-diagonal model, if any heavy site has $x_i/2 \ge a$, entrywise nonnegativity $M \ge 0$ gives $T_j(M) \ge M_{ii}^j \ge a^j$ for every $j \ge 3$, whence $G_q(h_q; M) \ge G_q(h_q; a J) \ge 0$ by (1); otherwise scaling off-diagonal entries of row $i$ by $(a - x_i/2)/((Cx)_i - x_i/2) \in [0, 1]$ preserves $C_{ii} = 1/2$, $C + C^T \le J$, and decreases every $T_j$.
3. **Zero-Diagonal $\iff$ Half-Diagonal Equivalence (All $q \ge 3$):** Universal $G_q(h_q; M) \ge 0$ is equivalent between zero-diagonal and half-diagonal soft kernels for every $q \ge 3$.
   - *Half-diag $\implies$ Zero-diag:* clone each site $m$ times with diagonal $1/2$ and no internal off-diagonal rates ($a_{\text{new}} \ge a$, $T_j^{\text{new}} = T_j + O_j(1/m)$).
   - *Zero-diag $\implies$ Half-diag:* substitute an odd-prime **Paley tournament** $P_p$ ($p \equiv 3 \pmod 4$) inside each site. Its eigenvalues are $\frac{p-1}{2p}$ and $\frac{-1 \pm i\sqrt{p}}{2p}$, so $T_j(P_p) = (\frac{1}{2})^j + O_j(p^{1 - j/2}) \to (\frac{1}{2})^j$ for **every** $j \ge 3$, while cross-cell segments of length $r$ inside cell $i$ average to $(\frac{p-1}{2p})^r \to (\frac{1}{2})^r$. *(Note: substituting circular regular tournaments fails for $q \ge 4$ because $T_4(C_\infty^{1/2}) = \frac{1}{12} \ne \frac{1}{16}$.)*
4. **Appell Dominance Propagation ($G_{q-1} \implies G_q$):** If $G_{q-1}(h_{q-1}; M) \ge 0$ at $a > \frac{1}{q-1}$, then $G_q(h_q; M) \ge 0$ holds automatically whenever $\min_{3 \le j \le q-1} \frac{q}{q-j}\big(\frac{(q-1)a-1}{qa-1}\big)^{j-1} \ge 1$ (minimized at $j^* = \max(3, \lceil 1/a \rceil)$). In particular, for **all $q \ge 8$ and all $a \ge 1/3$**, $G_{q-1} \ge 0 \implies G_q \ge 0$ automatically since $q(q-4)^2 - (q-3)^3 = q^2 - 11q + 27 > 0$.
5. **Lexicographic Substitution into $C_{q k + 1}^{1,\dots,k}$:**
   - **PROVED (Homogeneous):** Equal cell weights ($x_i = 1/m$, $m = qk+1$) satisfy $Q_q(b; M_{\text{prod}}) = m^{-q}\sum_{i=1}^m Q_q(h_{q,i}; M^{(i)})$ identically, preserving $G_q \ge 0$ at every $q \ge 3$.
   - **KILLED (Cellwise Scalar Transfer for Heterogeneous Substitution at $q \ge 4$):** For $q=4$, outer $C_5$ with $x = (36, 8, 22, 16, 18)/100$ ($a = 26/100$, $b = 1/25$) and inner $C_\infty^{a_i}$, cell $0$ has $s_0 = -8/25 < 0$, contributing $0.01026432 < x_0(b-s_0)^3 = 0.01679616$ (even though total $Q_4/h_4^3 = +184.23 > 0$). Thus Turn 56's cellwise transfer $x_i(b-s_i)_+^{q-1}$ does not extend term-by-term to $Q_q$ for $q \ge 4$.

---

## 3. PROVED · Projected $(G_P, K_P)$ Non-Normal Algebra & Universal Determinant Bounds

### Theorem 4 (PROVED · Exact Projected Block Decomposition, Universal $T_4$ Bound & Carleman–Fredholm Inequality)
For **every** row-equalized soft kernel ($Cx = a\mathbf{1}$, $g = 1 - 2a$), in any orthonormal basis $\{v, e_2, \dots, e_n\}$:
$$\widetilde{M} = \begin{pmatrix} a & -u^T \\ 0 & B \end{pmatrix}, \qquad u = P \widetilde{G} v \;\;(\|u\|^2 = \sigma^2), \qquad B = P \widetilde{M} P = -\frac{1}{2} G_P + K_P.$$
Consequently:
1. **Exact Projected Trace & Frobenius Laws:** For every $j \ge 1$, $T_j(M) = a^j + \operatorname{tr}(B^j)$. Writing $\lambda_k = x_k + i y_k$ ($k = 2, \dots, n$) for the eigenvalues of $B$,
   $$X_2 := \sum_{k=2}^n x_k^2 \;\le\; \|B_{\text{sym}}\|_F^2 = \frac{1}{4}\big(\operatorname{tr}\widetilde{G}^2 - g^2 - 2\sigma^2\big) \;\le\; \frac{g(1-g)}{4} = \frac{a(1-2a)}{2}, \qquad Y_2 := \sum_{k=2}^n y_k^2 = a^2 + X_2 - T_2 \;\le\; a^2 + X_2 \;\le\; \frac{a}{2}.$$
2. **Exact Non-Normal $T_3$ and $T_4$ Identities:**
   $$2 T_3 - (3a - 1)^2 \;=\; (1 - 2a)(4a - 1 - a^2) - \frac{1}{4}\operatorname{tr}(G_P^3) + 3\operatorname{tr}(G_P K_P^T K_P),$$
   $$6 T_4 \;=\; 6 a^4 + 6\operatorname{tr}\!\left(\Big(K_P^T K_P - \frac{3}{4} G_P^2\Big)^2\right) + \frac{3}{2}\|[G_P, K_P]\|_F^2 - 3\operatorname{tr}(G_P^4).$$
   In particular, **for every row-equalized soft kernel (arbitrary non-normality, weights, and diagonal $\in \{0, \frac{1}{2}\}$)**:
   $$\boxed{\;T_4(M) \;\ge\; a^4 - \frac{1}{2}\operatorname{tr}(G_P^4)\;}$$
   (Note that non-normality $[G_P, K_P] \ne 0$ enters $T_4$ with a **strictly positive** sign $+\frac{1}{4}\|[G_P, K_P]\|_F^2$!)
3. **Universal Carleman–Fredholm Determinant Lower Bound:** For **every** row-equalized soft kernel and **every** $z \in [0, 1/a)$, setting $U = 2za + z^2 a^2$ and $c(U) = \frac{U - \log(1+U)}{U^2} > 0$,
   $$-\log\det_3(I - z M) \;\ge\; -\log(1 - z a) - z a - \frac{a(1-a)}{2} z^2 + \frac{c(U)}{2}\sum_{k=2}^n\big(-2 z x_k + z^2|\lambda_k|^2\big)^2.$$

*Proof.* Since $\widetilde{M} v = a v$ and $\widetilde{S} v = \frac{1}{2}(v - \widetilde{G}v)$, we get $\widetilde{K} v = \frac{1}{2} u$ and $v^T \widetilde{M} P = -u^T$. Expanding $\operatorname{tr}((-\frac{1}{2}G_P + K_P)^4)$ kills odd powers of $K_P$ by transposition, leaving $\frac{1}{16}\operatorname{tr}(G_P^4) + \operatorname{tr}(K_P^4) + \operatorname{tr}(G_P^2 K_P^2) + \frac{1}{2}\operatorname{tr}(G_P K_P G_P K_P)$; substituting $\operatorname{tr}(G_P^2 K_P^2) = -\|G_P K_P\|_F^2$ and $\|[G_P, K_P]\|_F^2 = 2\operatorname{tr}(G_P K_P G_P K_P) + 2\|G_P K_P\|_F^2$ yields $T_4 = a^4 + \frac{1}{16}\operatorname{tr}(G_P^4) + \operatorname{tr}((K_P^T K_P)^2) - \frac{3}{2}\|G_P K_P\|_F^2 + \frac{1}{4}\|[G_P, K_P]\|_F^2$, and completing the square gives (2). For (3), apply $\log(1+u) \le u - c(U) u^2$ ($u \in (-1, U]$) to $u_k = -2 z x_k + z^2|\lambda_k|^2$ in $\log\det(I - z M) = \log(1-za) + \frac{1}{2}\sum_{k=2}^n \log(1+u_k)$ and add $z T_1 + \frac{z^2}{2} T_2$; all $y_k^2$ terms cancel identically via $T_2 + \sum|\lambda_k|^2 = 2a^2 + 2X_2 \le a + a^2$. $\square$

---

## 4. PROVED · All-$q$ Left-Half-Plane / PSD-Gap Closure & Indefinite-Gap RHP Extension

### Theorem 5 (PROVED · Universal All-$q$ LHP / PSD-Gap Closure + RHP Extension)
Let $(C, x)$ be a row-equalized zero-diagonal soft kernel whose non-principal eigenvalues all lie in the closed left half-plane $\operatorname{Re}(\lambda_k) \le 0$ ($k = 2, \dots, n$). In particular, this holds for **every PSD-gap kernel** ($P\widetilde{G}P \succeq 0$ or $\widetilde{G} \succeq 0$), since $B_{\text{sym}} = -\frac{1}{2} G_P \preceq 0$. Then:

1. **Exact $q = 3, 4$ Polynomial Closure:** Since $x_k \in [-a, 0]$, $\operatorname{Re}(\lambda_k^3) = x_k^3 - 3x_k y_k^2 \ge x_k^3 \ge -a x_k^2$, so $T_3 \ge a^3 - a X_2 \ge \frac{a^2(4a - 1)}{2}$. Thus:
   - At $q = 3$ ($a \in (1/3, 1/2]$): $2 T_3 - (3a-1)^2 \ge (1-2a)(4a - 1 - 2a^2) \ge 0$.
   - At $q = 4$ ($a \in (1/4, 1/2]$): $Q_4(h_4; M) \ge 8 h_4 T_3 - h_4^3 \ge (1 - 2a)^2 (4a - 1)^2 \ge 0$.
2. **Universal LHP $(T_3, T_4)$ Conservation Law (All $a > 0$):** Writing $\lambda_k = -u_k + i y_k$ ($u_k \in [0, a]$, $\sum_{k=2}^n u_k = a$), the exact identity
   $$2 a \operatorname{Re}((-u + i y)^3) + \operatorname{Re}((-u + i y)^4) + a^3 u \;=\; y^4 + 6 u(a - u) y^2 + u(a - u)(a^2 + a u - u^2) \;\ge\; 0$$
   sums over $k = 2, \dots, n$ to give the sharp bound (attained by the 2-vertex digon $K_{1,1}$)
   $$\boxed{\;2 a \, T_3(M) + T_4(M) \;\ge\; 2 a^4\;}$$
   *(Girth Corollary: every zero-diagonal PSD-gap kernel with $a > 0$ has directed girth $\le 4$, and girth $3$ whenever $a > 1/4$.)*
3. **ALL $q \ge 5$ Closure ($a \in (1/q, 1/2]$):** Since $M \ge 0 \implies T_j \ge 0$ for all $j \ge 5$,
   $$Q_q(h_q; M) + h_q^{q-1} \;\ge\; h_q^{q-4}\, q(q-1)(q-2) \min\!\left(\frac{h_q}{6a},\; \frac{q-3}{4}\right)(2 a T_3 + T_4) \;\ge\; h_q^{q-4} \cdot 2 q(q-1)(q-2) a^4 \min\!\left(\frac{h_q}{6a},\;\frac{q-3}{4}\right) \;\ge\; h_q^{q-1}.$$
   Indeed, setting $u = qa \in (1, q/2]$, Branch 1 reduces to $\frac{(q-1)(q-2)}{3q^2}\frac{u^3}{(u-1)^2} \ge 1$ (proved in Theorem 3(1)), and Branch 2 reduces to $\frac{(q-1)(q-2)(q-3)}{2q^3}\frac{u^4}{(u-1)^3} \ge 1$, which gives $\frac{10}{9}$ at $q=5$ ($u \le \frac{5}{2}$), $\frac{45}{32}$ at $q=6$ ($u \le 3$), and $\ge \frac{128(q-1)(q-2)(q-3)}{27 q^3} > 1.65$ for all $q \ge 7$ (using $\min_{u>1}\frac{u^4}{(u-1)^3} = \frac{256}{27}$ at $u=4$).
4. **Indefinite-Gap / Right-Half-Plane Extension ($\operatorname{Re} \lambda_k \le \tau$, guaranteed whenever $\lambda_{\min}(G_P) \ge -2\tau$):** Valid for **both** zero-diagonal and half-diagonal row-equalized kernels:
   - At $q=3$ ($a \in (1/3, 1/2]$): $G_3 \ge 0$ holds whenever $\tau \le \frac{(1-2a)(4a-1-2a^2)}{3a}$.
   - At $q=4$ ($a \in (1/4, 1/2]$): $G_4 \ge 0$ holds whenever $\tau \le \frac{(1-2a)^2(4a-1)}{12a}$.
   - At all $q \ge 5$ ($a \in (1/4, 1/2]$): the identity $2a\operatorname{Re}((x+iy)^3) + \operatorname{Re}((x+iy)^4) + a^2 x^2 = y^4 - 6x(a+x)y^2 + x^2(a+x)^2 \ge -6\tau(a+\tau)y^2$ yields $2a T_3 + T_4 \ge 2a^4$ (hence $G_q \ge 0$) whenever $3\tau(a+\tau) \le \frac{a^2(4a-1)}{2}$.

---

## 5. PROVED · All-$q$ Universal Tournament Closure (Landau Majorization)

### Theorem 6 (PROVED · Universal All-$q$ Tournament Closure)
The Fredholm–Binomial Conjecture $G_q(h_q; M) \ge 0$ holds for **every $q \ge 3$** on each of the following tournament classes (with **arbitrary** order $n$, **arbitrary** probability weights $x$, and **arbitrary** row imbalance $Cx \ge a\mathbf{1}$):

1. **Every finite half-diagonal soft tournament** ($C_{ii} = 1/2$, $C_{ij} + C_{ji} = 1$, arbitrary reciprocal rates $C_{ij} \in [0, 1]$): **$T_3(M) \ge a^3$** (sharp!).
2. **Every finite zero-diagonal binary tournament** ($C_{ii} = 0$, $C_{ij} \in \{0, 1\}$, $C_{ij} + C_{ji} = 1$ for $i \ne j$): **$T_3(M) \ge a^3$**.
3. **Every row-equalized zero-diagonal soft tournament** ($C_{ii} = 0$, $C_{ij}+C_{ji} = 1$ for $i \ne j$, $Cx = a\mathbf{1}$, arbitrary reciprocal rates): $G = I \succeq 0$, closed for all $q \ge 3$ by Theorem 5.
4. *(Independent 3-line spectral proof for regular half-diagonal soft tournaments $a = 1/2$):* Eigenvalues are $\lambda_1 = \frac{1}{2}$ and $\pm i \theta_r$ with $|\theta_r| \le \frac{1}{2\sqrt{2}} < \frac{1}{2}$, and $\operatorname{Re} P_q(i \theta; \frac{q}{2}-1) = \sum_{m=2}^{\lfloor q/2 \rfloor}(-1)^m \frac{(q/2-1)^{q-2m}}{(q-2m)!}\frac{\theta^{2m}}{2m} \ge 0$ by alternating-series decay (consecutive ratio $\le \frac{(q-4)(q-5)}{(q-2)^2}\cdot \frac{1}{2} < 1$).

*Proof of (1) and (2).* Sort sites by $s_1 \le \dots \le s_n$, where $s_i = (Cx)_i$ in (1) and $s_i = (C_0 x)_i + \frac{x_i}{2}$ in (2).
- In (1), define piecewise-constant $s(u) = s_i$ on $[w_{i-1}, w_i]$ ($w_r = \sum_{i \le r} x_i$). Since $C + C^T = J$, $\int_0^{w_r} s(u)\,du \ge \sum_{i,j \le r} x_i x_j C_{ij} = w_r^2/2$, and linearity on $[w_{r-1}, w_r]$ extends $\int_0^w s(u)\,du \ge w^2/2$ to all $w \in [0, 1]$. Also $s(u) \ge a$, so $s$ is majorized by $s^*(u) := a\,\mathbf{1}_{[0, 2a]}(u) + u\,\mathbf{1}_{(2a, 1]}(u)$ (which satisfies $\int_0^w (s - s^*) \ge 0$ everywhere and $\int_0^1 (s - s^*) = 0$). Integration by parts gives $\int_0^1 s(u)^2\,du \le \int_0^1 s^*(u)^2\,du = \frac{1 - 2a^3}{3}$, whence $2 T_3 = 1 - 3\int_0^1 s^2 \ge 2a^3$.
- In (2), Turn 53 Eq. (9) with $p_i = 0$ gives $2 T_3(C_0) = 1 - 3\sum x_i s_i^2 - \frac{1}{4}\sum x_i^3 = 1 - 3\int_0^1 \tilde{s}(u)^2\,du$, where $\tilde{s}(u) = s_i + (u - \frac{w_{i-1}+w_i}{2})$ has slope $1$ on $[w_{i-1}, w_i]$ and satisfies $\tilde{s}(u) \ge (C_0 x)_i \ge a$. Let $\tilde{s}^\uparrow$ be the increasing rearrangement of $\tilde{s}$. Every sublevel set $\{\tilde{s} \le t\}$ cuts a bottom subinterval of length $y_i \in [0, x_i]$ from interval $i$ (total mass $w = \sum y_i$), so
  $$\int_0^w \tilde{s}^\uparrow(u)\,du = \sum_i \left(y_i (C_0 x)_i + \frac{y_i^2}{2}\right) = \sum_{i \ne j} y_i x_j (C_0)_{ij} + \frac{1}{2}\sum_i y_i^2 \ge \sum_{i \ne j} y_i y_j (C_0)_{ij} + \frac{1}{2}\sum_i y_i^2 = \frac{w^2}{2}.$$
  Hence $s^*$ majorizes $\tilde{s}^\uparrow$, giving $2 T_3(C_0) = 1 - 3\int_0^1 (\tilde{s}^\uparrow)^2 \ge 1 - 3\int_0^1 (s^*)^2 = 2a^3$.

Finally, $T_3(M) \ge a^3$ (with $T_j \ge 0$ for $j \ge 4$) implies $G_q(h_q; M) \ge G_q(h_q; a J) \ge 0$ for every $q \ge 3$ by Theorem 3(1). $\square$

---

## 6. PROVED · Unrestricted All-$q$ Closure on the Full Turn 53 Range $a \ge (9 - \sqrt{33})/8$ & Pointwise-Gap Closure

### Theorem 7 (PROVED · Unrestricted All-$q \ge 3$ Closure on $a \ge \frac{9 - \sqrt{33}}{8}$ & Pointwise-Gap $\gamma \le \frac{1}{4}$ Closure for All $q \ge 9$)
1. **Perron–Interlacing Gap Tensor Bound:** For any symmetric $G \in [0, 1]^{n \times n}$ with probability weights $x$, $\widetilde{G} = X^{1/2} G X^{1/2}$, $g = v^T \widetilde{G} v$, and $G_P = P \widetilde{G} P$:
   - Let $\mu_1 \ge \mu_2 \ge \dots \ge \mu_n$ be the eigenvalues of $\widetilde{G}$, $t := \mu_1 \in [g, \sqrt{g}]$, $m := \max(0, \mu_2)$, $s_- := \sum_{\mu_j < 0} \mu_j^2$, and $e_1 \ge 0$ a unit Perron eigenvector with $c_1 = \langle e_1, v \rangle$.
   - Since $\widetilde{G}_{ij} \le v_i v_j$, $t (e_1)_i = (\widetilde{G} e_1)_i \le c_1 v_i$; multiplying by $(e_1)_i$ and summing gives **$c_1^2 \ge t$**, hence $v^T \widetilde{G}^2 v \ge t^3$.
   - Entrywise $G_{ij} \in [0, 1]$ also gives $v^T \widetilde{G}^2 v = \sum_j x_j d_j^2 \ge \sum_{i,j,k} x_i x_j x_k G_{ij} G_{jk} G_{ki} = \operatorname{tr}(\widetilde{G}^3) \ge t^3 + m^3 - \min(t, \sqrt{s_-}) s_-$.
   - Therefore $\operatorname{tr}(G_P^2) = \operatorname{tr}(\widetilde{G}^2) + g^2 - 2 v^T \widetilde{G}^2 v \le B := \min\!\big(g - g^2,\; g + g^2 - 2\max(t^3, t^3 + m^3 - \min(t, \sqrt{s_-}) s_-)\big)$, while $\lambda_1(G_P)_+ \le L := t(1 - t) + m t$ (since $\alpha_1^2 \le 1 - c_1^2 \le 1 - t$ for unit $y \perp v$).
   - By Cauchy interlacing and 3-point LP duality ($\eta \in \{0, m^2, \min(t^2, s_-)\}$), an **exact rational 2,113-box interval certificate** in `neon_fredholm_lab.py` proves:
     $$\boxed{\;\operatorname{tr}(G_P^4) \;\le\; \frac{36}{100}\, g^2 \qquad \text{for all } g \in \left[\frac{16}{100},\, \frac{187}{1000}\right]\;}$$
     *(Note: $g_{53} = \frac{\sqrt{33} - 5}{4} \approx 0.18614066 < \frac{187}{1000}$. For $g \le \frac{16}{100}$, the 1-line bound $\operatorname{tr}(G_P^4) \le (g(1-g))^2$ suffices.)*
2. **Unrestricted All-$q \ge 3$ Closure on the Full Turn 53 Range:** For **every** integer $q \ge 3$ and **every** finite soft kernel $(C, x)$ (zero-diagonal or half-diagonal, arbitrary weights, indegrees, and non-normality) with
   $$a \;\ge\; a_{53} := \frac{9 - \sqrt{33}}{8} \;\approx\; 0.406930,$$
   the Fredholm–Binomial Conjecture **$G_q(h_q; M) \ge 0$ holds unconditionally**.
   *Proof:* $q = 3$ is Turn 53 §2.2. For $q \ge 4$, Turn 53 gives $2 T_3 \ge (3a-1)^2$ and Theorem 4(2) gives $6 T_4 \ge (6 a^4 - 3\operatorname{tr}(G_P^4))_+$. Exact symbolic Sturm-root checks verify $\binom{q}{3} h_q (3a-1)^2 + \binom{q}{4}(6a^4 - 3\operatorname{tr}(G_P^4)) - h_q^3 > 0$ on $a \in [0.42, 0.5]$ (using $(g(1-g))^2$) and on $a \in [0.4065, 0.42]$ (using $\frac{36}{100} g^2$) for every $q = 4, \dots, 19$. For all $q \ge 19$, even the $j=3$ term alone satisfies $\binom{q}{3}(3a-1)^2 - (qa-1)^2 > 0$ at $a = 0.4065$ (verified via strictly positive Taylor coefficients in $s = q - 19$). $\square$
   *(Remark: Even **without** Turn 53, our pure non-normal operator-square identity for $Q_4$ alone proves $G_4 \ge 0$ unrestrictedly for all $a \ge 0.472022$.)*
3. **Pointwise-Gap ($\max_i d_i \le 1/4$) & Doubly-Regular ($a \ge 3/8$) All-$q$ Closure:** If every weighted gap degree satisfies $d_i \le \gamma$, then $\mu_1(\widetilde{G}) = \rho(GX) \le \gamma$, so $\operatorname{tr}(G_P^4) \le \gamma^2(g - g^2)$. Combined with Turn 53's $2 T_3 \ge (3a-1)^2$ for $\gamma \le 1/4$, exact Sturm-root verification proves **$G_q(h_q; M) \ge 0$ for all $q \ge 9$ whenever $\max_i d_i \le 1/4$** (including all doubly regular kernels with $a \ge 3/8$!). At $q = 4, 5, 6, 7, 8$, doubly regular kernels are closed for $a \ge 0.3870, 0.3917, 0.3873, 0.3824, 0.3779$ respectively.

---

## 7. KILLED & BARRIER · Exact Obstructions and Structural Diagnostics

1. **BARRIER / KILLED · Pure-Spectrum + Schur-Norm Bounds Fail at Every $q \ge 3$ ($\Theta(\sqrt{g})$ vs $\Theta(g)$ Scaling Law):**
   A pure eigenvalue relaxation enforcing $\lambda_1 = a$, $\sum_{k=2}^n x_k = T_1 - a$, $X_2 \le \frac{a(1-2a)}{2}$, $Y_2 \le a^2 + X_2$, $|\lambda_k| \le a$ fails $G_q \ge 0$ at every $q \ge 3$ — even arbitrarily close to $a = \frac{1}{2}$ at $q = 3$. For example, at $q=3, a = 0.49$ ($g = 0.02$), placing one conjugate pair at $x = \sqrt{a(1-2a)}/2 \approx 0.0495$, $y = \sqrt{(a^2 + 2x^2)/2} \approx 0.3500$ (balanced in $T_1$ by $N \gg 1$ tiny negative reals) gives $2 T_3 - (3a-1)^2 = -0.0579 < 0$.
   - **Exact mechanism:** As $g \to 0^+$, the principal surplus $2a^3 - (3a-1)^2 \sim \frac{3}{4} g$ is linear in $g$, whereas pure eigenvalues allow $x \sim \frac{1}{2}\sqrt{g}$ and $y \sim \frac{1}{2\sqrt{2}}$ on the **same** eigenmode, creating $-6 x y^2 \sim -\frac{3}{8}\sqrt{g} \gg g$. In a real kernel, entrywise $G_{ij} \ge 0$ and $2|K_{ij}| \le 1 - G_{ij}$ cap $|L| = |\operatorname{tr}(\widetilde{G}\widetilde{K}^T\widetilde{K})| \le \frac{1}{4} g$ — linear in $g$, saving a full $\sqrt{g}$ factor!
2. **BARRIER · Pure 2nd-Moment Quadratic Spectral Certificates on LHP Fail at $q = 5, 6$ (Why Matrix Nonnegativity $T_j \ge 0$ Is Strictly Required):**
   Even restricting all non-principal eigenvalues to $\operatorname{Re}(\lambda_k) \le 0$ and $|\lambda_k| \le a$, a pure 2nd-moment quadratic certificate $\operatorname{Re} P_q(z; h_q) \ge \alpha x + \beta x^2 + \gamma y^2$ (equivalently, positivity over all nonnegative LHP spectral measures / reducible matrices with arbitrary Perron multiplicity $m_a \ge 1$) is **KILLED** at $q = 5$ and $q = 6$ as $a \to (1/q)^+$ by exact rational witnesses:
   - **At $q = 5$ (exact 82-eigenvalue integer-multiplicity LHP witness, $m_a = 25$):** Take $25$ copies of $+a$, $12$ copies of $-a$, one real eigenvalue $-\frac{17}{25} a$, and $22$ conjugate pairs on the exact Pythagorean circle point $\big(-\frac{7}{25} \pm \frac{24}{25} i\big) a$. Then $T_1 = 0$, $T_2 = \frac{226}{625} a^2 > 0$, every non-principal eigenvalue has $\operatorname{Re} \lambda_k \le 0$ and $|\lambda_k| \le a$, yet **$T_5 / a^5 \approx -30.639 < 0$** (violating $G_5 \ge 0$ as $a \to (1/5)^+$)!
   - **At $q = 6$ (exact 2-point rational LHP spectral measure, or integer witness with $m_a = 6$):** Weight $\frac{3}{2}$ at $r = -\frac{2}{3} a$ and pair-weight $\frac{5}{6}$ at $\pm i a$ satisfies $T_1 = 0$, $T_2 = 0$, $X_2 = \frac{2}{3} a^2 \le a^2$, yet **$T_6 / a^6 = -\frac{130}{243} < 0$**!
   This pinpoints exactly why Theorem 5 *must* combine the LHP conservation law $2a T_3 + T_4 \ge 2a^4$ with matrix nonnegativity $T_j \ge 0$ ($j \ge 5$) to close all $q \ge 5$ (including arbitrary reducible multiplicity $m_a \ge 1$).
3. **DIAGNOSTIC (PROVED) · Turn 53's 4-Vertex Barrier Law Passes $Q_4$:**
   On Turn 53's exact 23-orbit rational 4-vertex law ($a = \frac{17}{50}$, $T_3 = 0$, $Q_3 = -\frac{1}{2500} < 0$), exact enumeration of all 549 labeled 4-patterns yields
   $$T_4 = \frac{5456}{396875} \approx 0.0137474, \qquad 6 T_4 = \frac{32736}{396875} > h_4^3 = \frac{729}{15625}, \qquad Q_4 = +\frac{71097}{1984375} \approx +0.0358284 > 0.$$
   Thus Turn 53's 4-vertex obstruction to $Q_3$ does **not** obstruct $Q_4$.
4. **OPEN Sub-Questions:**
   - Unrestricted $G_q(h_q; M) \ge 0$ for $a \in (1/q, (9-\sqrt{33})/8)$ (and unrestricted CH(3) / all-$q$ CH).
   - *Unequalized* zero-diagonal soft tournaments with reciprocal pairs at $a < (9-\sqrt{33})/8$ ($q \ge 4$): empirical Powell/random sweeps across $n = 2..10$ find $\min \frac{2a T_3 + T_4}{2a^4} = 1.000000$ (attained on the 2-vertex digon $K_{1,1}$), suggesting $2a T_3 + T_4 \ge 2a^4$ holds universally for all zero-diagonal soft tournaments — currently **OPEN** without row equalization.

---

## 8. Exact Next Move to Push Toward Unrestricted Closure

1. **Exploit the $T_4$ Positivity Margin to Break the 4-Vertex Barrier:** Turn 53's 4-vertex obstruction has $Q_3 < 0$ yet $Q_4 = +\frac{71097}{1984375} \gg 0$. Testing whether the 4-vertex CP-extension flag relaxation (with $T_3 = 0$) admits *any* violation of $Q_4 \ge 0$ at $a \in (1/4, 1/2]$ — or whether $Q_4 \ge 0$ is already provable by a 4-vertex flag/SOS certificate — is an immediate high-leverage test.
2. **Pair-Capacity Coupling Between $G_P$ and $K_P$ Beyond Pure Traces:** Our $\Theta(\sqrt{g})$ barrier shows pure spectral inequalities fail because they decouple $G_P$ and $K_P$, whereas our $T_4$ identity $6 T_4 = 6a^4 + 6\|K_P^T K_P - \frac{3}{4}G_P^2\|_F^2 + \frac{3}{2}\|[G_P, K_P]\|_F^2 - 3\operatorname{tr}(G_P^4)$ already closes $a \ge (9-\sqrt{33})/8$ for all $q \ge 3$ using *only* $\operatorname{tr}(G_P^4)$ without exploiting the disjoint-support constraint $2|K_{ij}| \le 1 - G_{ij}$ inside $\operatorname{tr}(G_P^2 K_P^T K_P)$! Bounding $\operatorname{tr}(G_P^2 K_P^T K_P)$ using $2|K_{ij}| \le 1 - G_{ij}$ (analogous to Turn 53's gap-triple voting bound on $\operatorname{tr}(G K^T K)$) is the cleanest direct path to push $Q_4$ (and higher $Q_q$) past $3/8$ toward $1/q$.
3. **Prove $2a T_3 + T_4 \ge 2a^4$ for Unequalized Zero-Diagonal Soft Tournaments** to finish 100% all-$q$ closure across every tournament model (binary and soft, zero-diagonal and half-diagonal, equalized and unequalized).
