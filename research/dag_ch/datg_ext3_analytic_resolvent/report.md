# DATG Extension #3 — Reviving & Extending Analytic, Spectral, Resolvent, and 2-Coboundary Hodge DATG

**Author:** DATG Extension Lead #3 (`Neon XHigh`)  
**Verifier:** [verify_ext3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/datg_ext3_analytic_resolvent/verify_ext3.py) — pure Python stdlib, `python -B -W error`, **`EXIT=0`, `0` warnings, `0.65s`**.  
**Baseline Audited:** [neon_fredholm_round10_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_fredholm/neon_fredholm_round10_report.md), [neon_fredholm_round8_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_fredholm/neon_fredholm_round8_report.md), [Core.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Core.lean), [HodgeAndFredholm.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/HodgeAndFredholm.lean), [LEADS_LEDGER.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md), [dag_turn66_global_datg.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/dag_turn66_global_datg.md), [astra_geom_report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_geom_skew_oai/astra_geom_report.md).

---

## Executive Summary & Scorecard

Gen 1 Analytic / Spectral / Resolvent DATG (`L08` Binary `FredholmBinomial`, `L09` Resolvent-Cubic, and Coupled 2-Coboundary `DualRowTri`) was parked since mid-December with zero counterexamples on its repaired binary and 2-coboundary targets. Unlike 2-step combinatorial matching methods ($H_2$, `BHall`, `PKER`), the resolvent $M_R = M(I - R M)^{-1}$ couples **all walk lengths simultaneously** and satisfies exact nonlinear ODE and Hilbert–Schmidt Lyapunov laws.

This report revives and substantially extends Analytic and Hodge DATG with **14 newly proved Lean-ready theorems**, **1 clean rational falsification** identifying the exact structural boundary of all-$q$ resolvent derivatives, and **3 sharpened surviving conjectures**:

| # | Result | Status | Lean-Readiness | Verifier Section |
|---|---|---|---|---|
| **Thm 1.1** | Universal closed-form Taylor formula $b_j^{[q]}(a) = -(ja-1)\sum_{m=0}^{q-1}(-1)^m\binom{j}{m}(1-ma)^{j-2}$ ($\forall q \ge 3, j \ge 2$) | `[PROVED]` | Direct (`Finset.sum` + binomial) | Sec 1a–1b |
| **Thm 1.2** | All-$j$ tail negativity ($j \ge 6$ at $q=3$; $j \ge 8$ at $q=4$), strict monotonicity, and finite-truncation root caps $a R_*^{(3)} < \frac{3}{5}$, $a R_*^{(4)} < \frac{2}{3}$ | `[PROVED]` | Exact zero-subdivision Bernstein | Sec 1c–1d |
| **Kill 1.3** | Naive $q$-th derivative $(q-1)!\operatorname{tr}(M_R^q) \ge \mathcal{B}_q^{(q)}(R,a)$ **FALSE at $q = 4, R = 0$** on $C_5^{\text{hd}}$ ($-\frac{1}{200}$) and binary $C_5[\vec{C}_3]^{\text{0d}}$ ($-\frac{1}{3375}$, $T_4 = 0$!) | `[KILLED]` | Exact rational witnesses | Sec 2 |
| **Thm 1.4** | Universal reduction: `L09-AllQ` ($2\operatorname{tr}(M_R^3) \ge \mathcal{B}_q'''(R,a)$) $\implies$ `FredholmBinomialHolds q` & `LiteralAllQCH q` ($\forall q \ge 3$) | `[PROVED]` | 3-fold FTC + $R \to 0^+$ limit | Sec 1 & 3 |
| **Lem 2.1 / Thm 2.2** | 1-line LHP Möbius Cubic identity $P_1(t,w) \ge 0$ + complete proof of `L09` ($q=3$) & `L09-q4` ($q=4$) on **all LHP / PSD-gap / regular tournament kernels** | `[PROVED]` | 1-line `ring` + zero-subdiv Bernstein | Sec 4a–4b, 4e |
| **Thm 2.3** | Complete proof of `L09` ($q=3$) & `L09-q4` ($q=4$) on **all symmetric soft kernels** ($K = 0$) via resolvent ODE + Goodman's inequality | `[PROVED]` | Elementary ODE + `c_k >= 0` | Sec 4b |
| **Lem 2.4 / Thm 2.5** | 3-line RHP Möbius Cubic bound + unconditional proof of `L09` & `L09-q4` on an **explicit open indefinite-gap window** $\lambda_{\min}(G_P) \ge -\frac{2 c_0^{[q]}(a)}{5a}$ | `[PROVED]` | 3-line algebra + Bernoulli | Sec 4c–4d |
| **Thm 3.1** | Geometric-stopping Markov resolvent Riccati ODE $\frac{d}{ds} P(s) = P(s)^2 - P(s)$ & **all-$k$ Hilbert–Schmidt Lyapunov monotonicity** $\frac{d}{ds}\|\widetilde{P}(s)^k\|_F^2 \le 0$ | `[PROVED]` | Pure matrix calculus / trace | Sec 5a–5b |
| **Thm 3.2** | Exact bilateral accretive resolvent congruence $\operatorname{Sym}(\widetilde{N}_z)$ & universal symmetric-interval accretivity of $I - R B$ on $[-4, 4]$ ($a > \frac{1}{4}$) | `[PROVED]` | Extends Lean `universal_resolvent_accretivity` | Sec 5c |
| **Thm 4.1–4.4** | **Binary-Only Resolvent Separation Suite (`R4a`–`R4d`)**: norm conservation $\mathcal{F}_{\text{bin}}$, all-$R$ 2-sector HS bound, unequalized 3-sector `QFree(3)` trace coupling, and all-$m$ `QFree(2m)` compression | `[PROVED]` | Pure Cauchy–Schwarz + Hadamard | Sec 6a–6d |
| **Thm 5.1–5.2** | Binary 2-coboundary quantization, **General-Graph Hodge–Kendall–Babington Smith Law**, exact $\mathbb{F}_2^r$ Cayley Hodge blocks, and $\beta_1 = 0$ non-orientability proofs (incl. $\overline{K_4\square K_4}$ below $a=\frac{1}{3}$!) | `[PROVED]` | Exact linear algebra / Hodge | Sec 7a–7b |
| **Thm 5.3** | **Two-Sided Harmonic-Fraction Sandwich** for binary `QFree(3)` & coupled `DualRowTri` (forces $\beta_1 \ge 1$ and drops $\overline{K_4\square K_3}$ from `1.000` to exact $\le \frac{8}{9}$) | `[PROVED]` | Spectral projection algebra | Sec 7c |
| **Thm 5.4** | **Exact 2-Mode Hodge Decomposition** of all tight all-$q$ interval circulants $C_n^{1..k}$ ($n \ge 3k+1$, exact harmonic fraction $\frac{3k+3}{4k+2}$) + exact SOS $(2k+1)I - H(0) = W_0 \succeq 0$ | `[PROVED]` | Explicit orthogonal eigenbasis | Sec 7d |
| **Conj 1.5 / 5.5** | Surviving conjectures: **`L09-AllQ`** (`0` violations across binary irregular/equalized non-Eulerian/`D21`/Cayley/random suite), **Coupled `DualRowTri`**, & **Scalar Local Frustration** (verified on Turn 66 `D15`, $+2.375 \times 10^{-5} > 0$) | `[CONJECTURE]` | Open global targets | Sec 3 & 7e |

---

## 0. Conventions & Bilateral Resolvent Unification

Let $V = \{1, \dots, n\}$, let $x \in \mathbb{R}_{>0}^n$ be a probability vector ($\sum_i x_i = 1$), $X = \operatorname{diag}(x)$, and $v = \sqrt{x}$ ($\|v\|_2 = 1$). A **soft kernel** $(C, x)$ has $C \in [0, 1]^{n \times n}$ with $C_{ij} + C_{ji} \le 1$ for $i \ne j$ and $C_{ii} \in [0, \frac{1}{2}]$. It is:
- **binary zero-diagonal** (`IsBinaryOffDiag` with zero diagonal) if $C = A \in \{0, 1\}^{n \times n}$, $A_{ii} = 0$, and $A \circ A^\top = 0$ (an oriented digraph);
- **equalized** at density $a$ if $C x = a \mathbf{1}$ (matching `SoftKernel` in [Core.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Core.lean));
- **weighted-Eulerian** if $C x = a \mathbf{1}$ and $x^\top C = a \mathbf{1}^\top$.

Define the non-symmetric transfer operator $M := C X$, its similarity-symmetrized form $\widetilde{M} := X^{1/2} C X^{1/2}$ (sharing all eigenvalues and traces with $M$), average density $\bar{a} := x^\top C x = v^\top \widetilde{M} v$, minimum outdegree $a_{\min} := \min_i (C x)_i$, and symmetric-gap / skew decomposition:
$$W := C + C^\top, \qquad G := J - W, \qquad U := C - C^\top, \qquad \widetilde{M} = \tfrac{1}{2} v v^\top - \tfrac{1}{2}\widetilde{G} + \tfrac{1}{2}\widetilde{U},$$
where $\widetilde{G} = X^{1/2} G X^{1/2}$ and $\widetilde{U} = X^{1/2} U X^{1/2}$. For equalized kernels, $v$ is a right eigenvector of $\widetilde{M}$ with eigenvalue $a$; projecting onto $v^\perp$ via $P := I - v v^\top$ yields $G_P := P \widetilde{G} P$, $K_P := \frac{1}{2} P \widetilde{U} P$, and the $v^\perp$-block $B := -\frac{1}{2} G_P + K_P$. Write $g := 1 - 2\bar{a} = v^\top \widetilde{G} v$, $\delta_i := (G x)_i - g$, and $\sigma^2 := \sum_i x_i \delta_i^2$.

### Bilateral Resolvent Family (Sign Convention Unification)
To reconcile the positive-real-axis Round 10 resolvent (`L09`) with the accretive resolvent of `universal_resolvent_accretivity` in [HodgeAndFredholm.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/HodgeAndFredholm.lean), we track both branches explicitly:
1. **Positive-real-axis (Neumann / walk-generating) resolvent** for $R \in [0, 1/\rho(M))$:
   $$M_R := M(I - R M)^{-1} = \sum_{k=1}^\infty R^{k-1} M^k \ge 0, \qquad \frac{d}{dR} M_R = +M_R^2, \qquad \frac{d}{dR}\operatorname{tr}(M_R^k) = +k\operatorname{tr}(M_R^{k+1}).$$
   Setting $F_M(R) := -\log\det(I - R M) = \sum_{k=1}^\infty \frac{T_k(M)}{k} R^k$ (where $T_k(M) := \operatorname{tr}(M^k)$), we have $F_M^{(k)}(R) = (k-1)!\operatorname{tr}(M_R^k)$ for all $k \ge 1$; in particular $F_M'''(R) = 2\operatorname{tr}(M_R^3) \ge 0$.
2. **Accretive (negative-axis) resolvent** for $z > 0$ (i.e. $R = -z$):
   $$N_z := M(I + z M)^{-1} = (I + z M)^{-1} M = -M_{-z}, \qquad \frac{d}{dz} N_z = -N_z^2, \qquad \frac{d}{dz}\operatorname{tr}(N_z^k) = -k\operatorname{tr}(N_z^{k+1}).$$

> [!IMPORTANT]
> **Equalization vs. $a_{\min}$ vs. $\bar{a}$:** On an **unequalized** digraph, `L08`/`L09` MUST use $a_{\min} := \min_i (C x)_i$ (which equals $a$ on every equalized `SoftKernel`), **never** the average $\bar{a}$. Indeed, any transitive tournament $T_n$ is `QFree(q)` for all $q$ with $\operatorname{tr}(M_R^3) \equiv 0$, yet has average density $\bar{a} = \frac{n-1}{2n} \to \frac{1}{2} > \frac{1}{3}$ (and our random irregular `QFree(3)` test `RandIrregQF3_1` immediately confirmed $\bar{a} = 0.3554 > \frac{1}{3}$ while $a_{\min} < \frac{1}{3}$). By contrast, our **Binary-Only Resolvent Separation Theorems (Section 4)** hold unconditionally for **arbitrary unequalized** weights $x$ using $\bar{a}$!

---

## 1. All-$q$ Resolvent-Cubic Extension (`L09-AllQ`), Exact Closed-Form $b_j^{[q]}(a)$, & Clean Kill of Naive $q$-th Derivative

For any integer $q \ge 3$ and $a \in [\frac{1}{q}, \frac{1}{q-1})$, define the exact single-winding all-$q$ Fredholm benchmark:
$$\mathcal{B}_q(R, a) := (1 - a R)\left(e^R - 1 - \sum_{m=1}^{q-1} \frac{(m a - 1)^{m-1}}{m!}\,R^m e^{(1 - m a) R}\right).$$
At $q = 3$, this reduces identically to the Round 10 benchmark $B(R, a) = (1 - a R)(e^R - 1 - R e^{(1-a)R} - \frac{2a-1}{2} R^2 e^{(1-2a)R})$.

### Theorem 1.1 `[PROVED]` (Universal Closed-Form Taylor Coefficients of $\mathcal{B}_q(R, a)$)
*For every integer $q \ge 3$, every $a \in \mathbb{R}$, and every integer $j \ge 2$, the $j$-th Taylor coefficient $b_j^{[q]}(a) := j![R^j]\mathcal{B}_q(R, a)$ satisfies the exact closed-form identity:*
$$b_j^{[q]}(a) \;=\; -(j a - 1)\sum_{m=0}^{q-1} (-1)^m \binom{j}{m} (1 - m a)^{j - 2}.$$
*Moreover, $b_j^{[q]}(a) \equiv 0$ identically as a polynomial in $a$ for all $2 \le j \le q - 1$, and $b_q^{[q]}(a) = (q a - 1)^{q-1}$.*

**Proof.** Write $\mathcal{B}_q(R, a) = (1 - a R) \sum_{m=0}^{q-1} (-1)^m \frac{(1 - m a)^{m-1}}{m!} R^m e^{(1 - m a) R} - (1 - a R)$, noting that at $m = 0$ the summand is $e^R$ (and $(-1)^m(1 - m a)^{m-1} = -(m a - 1)^{m-1}$ for $m \ge 1$). For $j \ge 2$, the term $-(1 - a R)$ contributes $0$ to $[R^j]$. Expanding $e^{(1 - m a) R} = \sum_{r=0}^\infty \frac{(1 - m a)^r}{r!} R^r$, the $m$-th summand contributes to $j![R^j]\mathcal{B}_q(R, a)$:
$$(-1)^m \frac{j!}{m!} (1 - m a)^{m-1} \left[\frac{(1 - m a)^{j - m}}{(j - m)!} - a \frac{(1 - m a)^{j - 1 - m}}{(j - 1 - m)!}\right],$$
where the terms are understood as $0$ when $m > j$ or $m > j - 1$. Factoring out $\binom{j}{m} (1 - m a)^{j - 2}$:
- For $m \le j - 1$, the bracket equals $\frac{(1 - m a)^{j - 1 - m}}{(j - m)!}\big[(1 - m a) - a(j - m)\big] = \frac{(1 - m a)^{j - 1 - m}}{(j - m)!}(1 - j a)$.
- For $m = j$ (only possible when $j \le q - 1$), the second term vanishes and $(1 - j a)^{j - 1} = (1 - j a)(1 - j a)^{j - 2}$.

In **every** case $m \ge 0$, the universal factor $(1 - j a) = -(j a - 1)$ pulls out cleanly, giving
$$b_j^{[q]}(a) = -(j a - 1) \sum_{m=0}^{q-1} (-1)^m \binom{j}{m} (1 - m a)^{j - 2}.$$
Finally, let $P(t) := (1 - a t)^{j - 2}$, a polynomial of degree $j - 2$ in $t$. The $j$-th forward difference $\sum_{m=0}^j (-1)^m \binom{j}{m} P(m)$ vanishes identically for every polynomial of degree $< j$.
- If $2 \le j \le q - 1$, the sum over $m = 0, \dots, q - 1$ equals the full $j$-th forward difference (since $\binom{j}{m} = 0$ for $m > j$), hence $b_j^{[q]}(a) \equiv 0$.
- If $j = q$, adding and subtracting the $m = q$ term gives $\sum_{m=0}^{q-1} (-1)^m \binom{q}{m} (1 - m a)^{q - 2} = 0 - (-1)^q (1 - q a)^{q - 2} = -(q a - 1)^{q - 2}$, whence $b_q^{[q]}(a) = -(q a - 1)(-(q a - 1)^{q-2}) = (q a - 1)^{q-1}$. $\square$

### Theorem 1.2 `[PROVED]` (All-$j$ Tail Negativity, Strict Monotonicity, & Unique Root Caps for $q = 3, 4$)
1. **Tail negativity ($q = 3$):** For every $a \in [\frac{1}{3}, \frac{1}{2}]$ and every integer $j \ge 6$, $b_j^{[3]}(a) \le 0$ (and strictly $< 0$ for $j \ge 7$).
2. **Tail negativity ($q = 4$):** For every $a \in [\frac{1}{4}, \frac{1}{3}]$ and every integer $j \ge 8$, $b_j^{[4]}(a) \le 0$ (and strictly $< 0$ for $j \ge 9$).
3. **Unique positive root & finite-truncation caps:**
   - For $q = 3, a \in (\frac{1}{3}, \frac{1}{2}]$, $R \mapsto \mathcal{B}_3'''(R, a) / R^2$ is strictly decreasing on $(0, \infty)$; hence $\mathcal{B}_3'''(R, a)$ has a unique positive root $R_*^{(3)}(a)$, which obeys $a R_*^{(3)}(a) < \frac{3}{5}$, and $\mathcal{B}_3'''(R, a) < 0$ for all $R \ge \frac{3}{5 a}$.
   - For $q = 4, a \in [\frac{1}{4}, \frac{1}{3}]$, $R \mapsto \mathcal{B}_4'''(R, a) / R^4$ is strictly decreasing on $(0, \infty)$; hence $\mathcal{B}_4'''(R, a)$ has a unique positive root $R_*^{(4)}(a)$, which obeys $a R_*^{(4)}(a) < \frac{2}{3}$, and $\mathcal{B}_4'''(R, a) < 0$ for all $R \ge \frac{2}{3 a}$.

**Proof.**
**(1) $q = 3$, $a \in [\frac{1}{3}, \frac{1}{2}]$.** Here $j a - 1 \ge 1 > 0$ for all $j \ge 6$, so $b_j^{[3]}(a) \le 0 \iff S_j^{[3]}(a) := 1 - j(1-a)^{j-2} + \binom{j}{2}(1-2a)^{j-2} \ge 0$.
- For $j = 6$: direct polynomial expansion gives $-b_6^{[3]}(a) = 2(3a - 1)(6a - 1)(39 a^3 - 63 a^2 + 33 a - 5)$. On $[\frac{1}{3}, \frac{1}{2}]$, $3a - 1 \ge 0$, $6a - 1 \ge 1$, and converting $p_{39}(a) := 39 a^3 - 63 a^2 + 33 a - 5$ into the degree-3 Bernstein basis on $[\frac{1}{3}, \frac{1}{2}]$ yields exact strictly positive coefficients $[\frac{4}{9}, \frac{2}{3}, \frac{2}{3}, \frac{5}{8}]$. Hence $b_6^{[3]}(a) \le 0$.
- For $j \ge 7$: since $1 - 2a \ge 0$ and $1 - a \le \frac{2}{3}$, we drop the nonnegative $\binom{j}{2}(1-2a)^{j-2}$ term and bound $j(1-a)^{j-2} \le j(\frac{2}{3})^{j-2}$. For $j = 7$, $7(\frac{2}{3})^5 = \frac{224}{243} < 1$, and the consecutive ratio $\frac{j+1}{j}\cdot\frac{2}{3} \le \frac{8}{7}\cdot\frac{2}{3} = \frac{16}{21} < 1$. Thus $S_j^{[3]}(a) > 0$ and $b_j^{[3]}(a) < 0$ for all $j \ge 7$.

**(2) $q = 4$, $a \in [\frac{1}{4}, \frac{1}{3}]$.** Here $j a - 1 \ge 1 > 0$ for all $j \ge 8$, so $b_j^{[4]}(a) \le 0 \iff S_j^{[4]}(a) := 1 - j(1-a)^{j-2} + \binom{j}{2}(1-2a)^{j-2} - \binom{j}{3}(1-3a)^{j-2} \ge 0$.
- For $j \in \{8, 9, 10\}$: the exact zero-subdivision Bernstein coefficients of $-b_j^{[4]}(a)$ on $[\frac{1}{4}, \frac{1}{3}]$ are all $\ge 0$ (verified in exact `Fraction` arithmetic in [verify_ext3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/datg_ext3_analytic_resolvent/verify_ext3.py), Sec. 1c; strictly $> 0$ for $j = 9, 10$).
- For $j \ge 11$: since $1 - 2a \ge \frac{1}{3} > 0$, $1 - a \le \frac{3}{4}$, and $0 \le 1 - 3a \le \frac{1}{4}$, dropping the positive $\binom{j}{2}(1-2a)^{j-2}$ term gives
  $$S_j^{[4]}(a) \ge 1 - j\left(\frac{3}{4}\right)^{j-2} - \binom{j}{3}\left(\frac{1}{4}\right)^{j-2}.$$
  At $j = 11$, $11(\frac{3}{4})^9 + 165(\frac{1}{4})^9 \approx 0.826561 < 1$. For $j \ge 11$, the first negative term decreases by factor $\frac{j+1}{j}\cdot\frac{3}{4} \le \frac{12}{11}\cdot\frac{3}{4} = \frac{9}{11} < 1$ and the second by $\frac{j+1}{j-2}\cdot\frac{1}{4} \le \frac{12}{9}\cdot\frac{1}{4} = \frac{1}{3} < 1$. Hence $b_j^{[4]}(a) < 0$ for all $j \ge 11$.

**(3) Monotonicity & finite-truncation root caps.**
- At $q = 3$, exact Bernstein checks on $[\frac{1}{3}, \frac{1}{2}]$ show $b_3^{[3]}(a) = (3a-1)^2 \ge 0$ and $b_4^{[3]}(a) \ge 0$, while $b_j^{[3]}(a) \le 0$ for all $j \ge 6$ with $b_7^{[3]}(a) < 0$. Therefore
  $$\frac{\mathcal{B}_3'''(R, a)}{R^2} = \frac{b_3^{[3]}(a)}{R^2} + \frac{b_4^{[3]}(a)}{R} + \frac{b_5^{[3]}(a)}{2} + \sum_{k=3}^\infty \frac{b_{k+3}^{[3]}(a)}{k!}\,R^{k-2}$$
  is strictly decreasing on $(0, \infty)$ (positive as $R \to 0^+$ for $a > \frac{1}{3}$, negative as $R \to \infty$), giving a unique positive root $R_*^{(3)}(a)$. Dropping the negative tail $k \ge 7$ gives $-a^6 \mathcal{B}_3'''(\frac{3}{5a}, a) \ge -\sum_{k=0}^6 \frac{(3/5)^k}{k!} a^{6-k} b_{k+3}^{[3]}(a)$, whose exact Bernstein coefficients on $[\frac{1}{3}, \frac{1}{2}]$ are all strictly positive ($\min \approx +6.01 \times 10^{-5} > 0$, Sec. 1d). Hence $a R_*^{(3)}(a) < \frac{3}{5}$.
- At $q = 4$, $b_3^{[4]} \equiv 0$, exact Bernstein checks on $[\frac{1}{4}, \frac{1}{3}]$ give $b_4^{[4]} \ge 0$, $b_5^{[4]} > 0$, $b_6^{[4]} \ge 0$, and $b_j^{[4]} \le 0$ for all $j \ge 8$ with $b_9^{[4]} < 0$. Therefore
  $$\frac{\mathcal{B}_4'''(R, a)}{R^4} = \frac{b_4^{[4]}(a)}{R^3} + \frac{b_5^{[4]}(a)}{2 R^2} + \frac{b_6^{[4]}(a)}{6 R} + \frac{b_7^{[4]}(a)}{24} + \sum_{k=5}^\infty \frac{b_{k+3}^{[4]}(a)}{k!}\,R^{k-4}$$
  is strictly decreasing on $(0, \infty)$ (positive as $R \to 0^+$ on the entire closed interval $[\frac{1}{4}, \frac{1}{3}]$ since $b_5^{[4]} > 0$!). Dropping the negative tail $k \ge 10$ gives $-a^9 \mathcal{B}_4'''(\frac{2}{3a}, a) \ge -\sum_{k=0}^9 \frac{(2/3)^k}{k!} a^{9-k} b_{k+3}^{[4]}(a)$, whose exact Bernstein coefficients on $[\frac{1}{4}, \frac{1}{3}]$ are all strictly positive ($\min \approx +2.0 \times 10^{-8} > 0$, Sec. 1d). Hence $a R_*^{(4)}(a) < \frac{2}{3}$. $\square$

---

### Falsification 1.3 `[KILLED]` (Clean Kill of Naive $q$-th Derivative Extension at $q = 4$)
A natural first attempt to generalize `L09` ($2\operatorname{tr}(M_R^3) \ge \mathcal{B}_3'''(R, a)$) to $q \ge 4$ is the $q$-th derivative inequality $(q-1)!\operatorname{tr}(M_R^q) \ge \mathcal{B}_q^{(q)}(R, a)$. **This naive extension is FALSE already at $q = 4, R = 0$**, even on **zero-diagonal binary oriented digraphs**:

| Witness | Class | $n$ | $a$ | $6 T_4(M)$ | $\mathcal{B}_4^{(4)}(0, a) = (4a-1)^3$ | Deficit at $R = 0$ | Status of `L09-q4` ($2\operatorname{tr}(M_R^3) \ge \mathcal{B}_4'''$) |
|---|---|---:|---:|---:|---:|---:|---|
| $C_5^{\text{hd}}$ | Half-diag circulant | $5$ | $\frac{3}{10}$ | $\frac{3}{1000}$ | $\frac{8}{1000}$ | **$-\frac{1}{200} = -0.005000$** | **PASS** |
| $C_5[\vec{C}_3]^{\text{0d}}$ | **Zero-diag binary** | $15$ | $\frac{4}{15}$ | **$0$** | $\frac{1}{3375}$ | **$-\frac{1}{3375} \approx -0.000296$** | **PASS** |
| $C_5[P_7]^{\text{0d}}$ | **Zero-diag binary** | $35$ | $\frac{2}{7}$ | $0.001679$ | $0.002915$ | **$-0.001236$** | **PASS** |

**Structural Mechanism:** In the zero-diagonal binary digraph $C_5[\vec{C}_3]^{\text{0d}}$, every closed walk of length $4$ must either stay inside one $\vec{C}_3$ block (impossible since $3 \nmid 4$) or step $1..4$ times around $C_5$ (impossible mod $5$), so $T_4 = 0$ identically while $a = \frac{4}{15} > \frac{1}{4}$. Meanwhile $T_3 = \frac{1}{225} > 0$ carries a massive surplus in `FredholmBinomialHolds 4` and in $2\operatorname{tr}(M_R^3) \ge \mathcal{B}_4'''(R, a)$ — but differentiating a fourth time annihilates $T_3$!

**Takeaway:** **Derivative order $3$ (`2 tr(M_R^3) >= B_q'''(R, a)`) is the unique maximal universal derivative order for all $q \ge 3$:** it preserves $T_3$ as the constant term while eliminating $T_1, T_2$, and STILL directly implies both `FredholmBinomialHolds q` and `LiteralAllQCH q`!

---

### Theorem 1.4 `[PROVED]` (Universal Reduction: `L09-AllQ` $\implies$ `FredholmBinomialHolds q` & `LiteralAllQCH q`)
*Fix any $q \ge 3$, $a \in [\frac{1}{q}, \frac{1}{q-1})$, and any equalized (or minimum-outdegree $\ge a$) soft kernel $M$ with $T_1(M) = T_2(M) = 0$ (e.g., any zero-diagonal oriented binary digraph). Suppose*
$$2\operatorname{tr}(M_R^3) \;\ge\; \mathcal{B}_q'''(R, a) \qquad \forall R \in [0, R_*^{(q)}(a)]. \tag{L09-AllQ}$$
*Then:*
1. *(All-$R$ positivity)* If $\mathcal{B}_q'''(R, a) \le 0$ for $R \ge R_*^{(q)}(a)$ (proved above for $q = 3, 4$), then $2\operatorname{tr}(M_R^3) \ge \mathcal{B}_q'''(R, a)$ holds on the **entire** interval $[0, 1/\rho(M))$ since $M_R \ge 0$ entrywise implies $2\operatorname{tr}(M_R^3) \ge 0$.
2. *(Full derivative tower)* Integrating three times from $0$ using $F_M^{(k)}(0) = 0 = \mathcal{B}_q^{(k)}(0, a)$ for $k \in \{0, 1, 2\}$ yields
   $$F_M^{(k)}(R) \;\ge\; \mathcal{B}_q^{(k)}(R, a) \qquad \forall k \in \{0, 1, 2, 3\},\quad \forall R \in [0, 1/\rho(M)),$$
   which at $k = 0$ gives $\det(I - R M) \le \exp(-\mathcal{B}_q(R, a))$ (`FredholmBinomial` positive-axis form).
3. *(Direct `LiteralAllQCH q` implication)* If $D$ is a zero-diagonal binary `QFree(q)` digraph ($T_1 = \dots = T_q = 0$), then $2\operatorname{tr}(M_R^3) = \sum_{j=q+1}^\infty \frac{(j-1)(j-2)}{(j-3)!} T_j R^{j-3} = O(R^{q-2})$ as $R \to 0^+$, whereas by Theorem 1.1,
   $$\mathcal{B}_q'''(R, a) = \frac{(q a - 1)^{q-1}}{(q - 3)!}\,R^{q-3} + O(R^{q-2}).$$
   Dividing by $R^{q-3}$ and letting $R \to 0^+$ forces $(q a - 1)^{q-1} \le 0$, hence $a \le \frac{1}{q}$. $\square$

### Conjecture 1.5 `[CONJECTURE]` (Universal All-$q$ Resolvent-Cubic `L09-AllQ`)
*For every integer $q \ge 3$ and every zero-diagonal binary oriented digraph (and every half-diagonal soft kernel) with minimum weighted outdegree $a = a_{\min} \in [\frac{1}{q}, \frac{1}{q-1})$,*
$$2\operatorname{tr}(M_R^3) \;\ge\; \mathcal{B}_q'''(R, a) \qquad \forall R \in [0, 1/\rho(M)).$$

**Survival Audit ([verify_ext3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/datg_ext3_analytic_resolvent/verify_ext3.py), Section 3):**
**`0` violations** across all tested families (tight circulants, asymmetric Cayley $C_{11}^{1,2,4}$ & $C_{15}^{1,2,4,8}$, non-circulant blowups $C_4[\vec{T}_3, K_1, \vec{T}_3, K_1]$ & $C_5[\vec{T}_3, \vec{T}_2, K_1, \vec{T}_3, K_1]$, **equalized non-Eulerian irregular** $P_7^{\text{flip1}}$ ($a = \frac{7}{17}$) & $P_{11}^{\text{flip1}}$ ($a = \frac{32}{71}$) & $C_4[\vec{C}_3, I_2, \vec{C}_3, K_1]$ ($a = \frac{3}{10}$), irregular weighted **`D21_12v`** ($a_{\min} = \frac{1}{4}$ exact), unequalized randomly weighted $P_7$, irregular Eulerian wedges $C_4 \vee C_4$ & $C_5 \vee C_5$, random irregular binary `QFree(3)`/`QFree(4)` digraphs, and half-diagonal kernels):
- `L09-q3`: $9$ kernels in $[\frac{1}{3}, \frac{1}{2}]$, `0` violations, min margin $+7.41 \times 10^{-4}$.
- `L09-q4`: $9$ kernels in $[\frac{1}{4}, \frac{1}{3}]$, `0` violations, min margin $+2.92 \times 10^{-3}$.
- `L09-q5`: $5$ kernels in $[\frac{1}{5}, \frac{1}{4}]$, `0` violations, min margin $+1.49 \times 10^{-4}$.
- `L08` Binary $F_M(R) \ge \mathcal{B}_q(R, a)$ ($q = 3..6$): $22$ binary kernel-window pairs, `0` violations.

---

## 2. Complete Analytic Proof of `L09` ($q = 3$) & `L09-q4` ($q = 4$) on LHP / PSD-Gap, Regular Tournament, Symmetric, & Indefinite-Gap RHP Kernels

We now prove `L09` ($q = 3$) and `L09-q4` ($q = 4$) **unconditionally** across three large infinite families of soft kernels, including an explicit **open indefinite-gap (RHP)** spectral neighborhood beyond PSD-gap kernels.

### Lemma 2.1 `[PROVED]` (1-Line LHP Möbius Cubic Positivity Identity)
*Let $\lambda = -x + i y \in \mathbb{C}$ satisfy $x \ge 0$ and $|\lambda| \le a$, and let $R \in (0, 1/a)$. Put $t := R x \ge 0$ and $w := R^2 y^2 \ge 0$, so $t^2 + w = R^2 |\lambda|^2 < 1$. Then:*
$$\operatorname{Re}\!\left(\left(\frac{\lambda}{1 - R \lambda}\right)^3\right) + \frac{x^3}{(1 + R x)^3} \;=\; \frac{w \cdot P_1(t, w)}{R^3 (1 + t)^3 \big((1 + t)^2 + w\big)^3} \;\ge\; 0,$$
*where*
$$P_1(t, w) \;:=\; 3 t(1 + t)^3(1 - t^2 - w) \;+\; 2(1 + t)(2 t + 1) w \;+\; (3 t^2 + 3 t + 1) w(1 - t^2 - w) \;\ge\; 0.$$

**Proof.** Set $u := R\lambda = -t + i \sqrt{w}$, so $\frac{R\lambda}{1 - R\lambda} = \frac{-t + i\sqrt{w}}{1 + t - i\sqrt{w}} = \frac{(-t - t^2 - w) + i\sqrt{w}}{(1+t)^2 + w}$. Letting $s := t + t^2 + w$ and $D := (1+t)^2 + w$, we have
$$R^3\left[\operatorname{Re}\!\left(\left(\frac{\lambda}{1 - R\lambda}\right)^3\right) + \frac{x^3}{(1+Rx)^3}\right] = \frac{3 s w - s^3}{D^3} + \frac{t^3}{(1+t)^3}.$$
Clearing the positive denominator $(1+t)^3 D^3$ and expanding by direct polynomial algebra (`ring` in Lean 4) yields identically $w \cdot P_1(t, w)$. Since $t \ge 0$, $w \ge 0$, and $1 - t^2 - w > 0$, every summand in $P_1(t, w)$ is manifestly nonnegative. $\square$

*(In the pure imaginary tournament case $x = 0$, this simplifies to $\operatorname{Re}((iy/(1-iRy))^3) = \frac{R y^4(3 - R^2 y^2)}{(1 + R^2 y^2)^3} \ge 0$ for all $|R y| \le \sqrt{3}$.)*

### Theorem 2.2 `[PROVED]` (All-$R$ LHP Floor & Complete Proof of `L09` and `L09-q4` on All LHP / PSD-Gap / Regular Tournament Kernels)
*Let $(C, x)$ be any equalized soft kernel with density $a$, and suppose every non-principal eigenvalue $\lambda_2, \dots, \lambda_n$ of $M = C X$ lies in the closed left half-plane $\operatorname{Re}(\lambda_k) \le 0$ (this holds automatically whenever $G_P \succeq 0$, including **every regular half-diagonal tournament** where $G_P = 0$ and $\operatorname{Re}(\lambda_k) = 0$). Then:*
1. *(All-$R$ LHP Floor)* For every $R \in [0, 1/a)$,
   $$2\operatorname{tr}(M_R^3) \;\ge\; \frac{2 a^3}{(1 - a R)^3} - a^2(1 - 2 a).$$
2. *(`L09` & `L09-q4` Theorem)* Consequently:
   - For $q = 3$ and all $a \in [\frac{1}{3}, \frac{1}{2}]$, $2\operatorname{tr}(M_R^3) \ge \mathcal{B}_3'''(R, a)$ for **all** $R \in [0, 1/a)$.
   - For $q = 4$ and all $a \in [\frac{1}{4}, \frac{1}{3}]$, $2\operatorname{tr}(M_R^3) \ge \mathcal{B}_4'''(R, a)$ for **all** $R \in [0, 1/a)$.

**Proof.**
**(1)** By Schur triangularization of $B = -\frac{1}{2} G_P + K_P$ on $v^\perp$, write the non-principal eigenvalues as $\lambda_k = -x_k + i y_k$ with $x_k \ge 0$ and $|\lambda_k| \le \rho(M) = a$ (Perron–Frobenius). By Schur's inequality on the symmetric part $\operatorname{Sym}(B) = -\frac{1}{2} G_P$,
$$\sum_{k=2}^n x_k^2 \;\le\; \left\|\tfrac{1}{2} G_P\right\|_F^2 \;=\; \frac{1}{4}\left(\|\widetilde{G}\|_F^2 - g^2 - 2\sigma^2\right) \;\le\; \frac{1}{4}\left(g - g^2\right) \;=\; \frac{a(1 - 2a)}{2},$$
using $G_{ij} \in [0, 1] \implies \|\widetilde{G}\|_F^2 \le \sum_{i,j} x_i x_j G_{ij} = g = 1 - 2a$. Since $0 \le x_k \le a$ and $(1 + R x_k)^3 \ge 1$, Lemma 2.1 gives for every $k \ge 2$:
$$\operatorname{Re}\!\left(\left(\frac{\lambda_k}{1 - R\lambda_k}\right)^3\right) \;\ge\; -\frac{x_k^3}{(1 + R x_k)^3} \;\ge\; -x_k^3 \;\ge\; -a x_k^2.$$
Summing over $k = 1, \dots, n$ (with $\lambda_1 = a$) and multiplying by $2$ yields
$$2\operatorname{tr}(M_R^3) \;=\; \frac{2 a^3}{(1 - a R)^3} + 2\sum_{k=2}^n \operatorname{Re}\!\left(\left(\frac{\lambda_k}{1 - R\lambda_k}\right)^3\right) \;\ge\; \frac{2 a^3}{(1 - a R)^3} - 2 a \sum_{k=2}^n x_k^2 \;\ge\; \frac{2 a^3}{(1 - a R)^3} - a^2(1 - 2 a).$$

**(2)** Expand the surplus $\left(\frac{2 a^3}{(1 - a R)^3} - a^2(1 - 2a)\right) - \mathcal{B}_q'''(R, a) = \sum_{k=0}^\infty c_k^{[q]}(a) R^k$, where
$$c_k^{[q]}(a) \;=\; (k + 1)(k + 2) a^{k + 3} - \mathbf{1}_{k=0}\,a^2(1 - 2a) - \frac{b_{k + 3}^{[q]}(a)}{k!}.$$
- **Case $q = 3$, $a \in [\frac{1}{3}, \frac{1}{2}]$:**
  - $k = 0$: $c_0^{[3]}(a) = (1 - 2a)(4a - 1 - 2a^2)$, Bernstein coefficients $[\frac{1}{27}, \frac{2}{27}, \frac{1}{18}, 0] \ge 0$.
  - $k = 1$: $c_1^{[3]}(a) = 6 a^4 + 80 a^3 - 84 a^2 + 28 a - 3$, Bernstein coefficients $[\frac{1}{27}, \frac{1}{54}, 0, \frac{1}{12}, \frac{3}{8}] \ge 0$.
  - $k = 2$: $c_2^{[3]}(a) = \frac{3}{2}(8 a^5 - 125 a^4 + 200 a^3 - 110 a^2 + 25 a - 2)$, Bernstein coefficients $[\frac{1}{81}, \frac{1}{36}, \frac{1}{12}, \frac{5}{24}, \frac{13}{32}, \frac{21}{32}] \ge 0$.
  - $k \ge 3$ ($j = k + 3 \ge 6$): $(k+1)(k+2) a^{k+3} > 0$ while $b_{k+3}^{[3]}(a) \le 0$ by Theorem 1.2(1), so $c_k^{[3]}(a) > 0$.
- **Case $q = 4$, $a \in [\frac{1}{4}, \frac{1}{3}]$:**
  - $k = 0$: $c_0^{[4]}(a) = a^2(4a - 1) \ge 0$.
  - $k = 1, 2, 3, 4$: exact zero-subdivision Bernstein coefficients of $c_k^{[4]}(a)$ on $[\frac{1}{4}, \frac{1}{3}]$ are strictly positive (minima $\frac{3}{128}, \frac{1}{216}, \frac{1}{768}, \frac{5}{8192}$, verified in exact `Fraction` arithmetic in Sec. 4b).
  - $k \ge 5$ ($j = k + 3 \ge 8$): $(k+1)(k+2) a^{k+3} > 0$ while $b_{k+3}^{[4]}(a) \le 0$ by Theorem 1.2(2), so $c_k^{[4]}(a) > 0$.

Hence every Taylor coefficient $c_k^{[q]}(a) \ge 0$, proving $\frac{2a^3}{(1-aR)^3} - a^2(1-2a) \ge \mathcal{B}_q'''(R, a)$ for all $R \in [0, 1/a)$. $\square$

### Theorem 2.3 `[PROVED]` (Complete Proof of `L09` & `L09-q4` on All Symmetric Soft Kernels via Resolvent ODE)
*Let $(C, x)$ be any symmetric soft kernel ($C = C^\top$, $C_{ij} \in [0, \frac{1}{2}]$, arbitrary weights $x$ — equalization is NOT required!) with average density $a = \bar{a} \ge \frac{1}{4}$. Then for every $R \in [0, 1/\rho(M))$:*
$$2\operatorname{tr}(M_R^3) \;\ge\; \frac{2 a^3}{(1 - a R)^3} - \frac{a(1 - 2a)^2}{2} \;\ge\; \frac{2 a^3}{(1 - a R)^3} - a^2(1 - 2a).$$
*In particular, `L09` ($q = 3$, $a \in [\frac{1}{3}, \frac{1}{2}]$) and `L09-q4` ($q = 4$, $a \in [\frac{1}{4}, \frac{1}{3}]$) hold unconditionally on every symmetric soft kernel.*

**Proof.** Since $\widetilde{M}$ is real symmetric, its eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$ are real, with $\lambda_1 \ge v^\top \widetilde{M} v = a$. By the resolvent ODE $\frac{d}{dR}(2\operatorname{tr}(M_R^3)) = 6\operatorname{tr}(M_R^4)$ and even-power positivity $(\frac{\lambda_k}{1 - R\lambda_k})^4 \ge 0$,
$$\frac{d}{dR}\big(2\operatorname{tr}(M_R^3)\big) \;=\; 6\sum_{k=1}^n \left(\frac{\lambda_k}{1 - R\lambda_k}\right)^4 \;\ge\; \frac{6\lambda_1^4}{(1 - \lambda_1 R)^4} \;\ge\; \frac{6 a^4}{(1 - a R)^4}.$$
Integrating from $0$ to $R$ gives $2\operatorname{tr}(M_R^3) - 2 T_3(M) \ge \frac{2 a^3}{(1 - a R)^3} - 2 a^3$. Now $W = 2 C \in [0, 1]^{n \times n}$ is a symmetric weighted graph of density $2a$, so Goodman's inequality ($t_3(W, x) \ge 2a(4a - 1)_+$) yields $2 T_3(M) = \frac{1}{4} t_3(W, x) \ge \frac{a(4a - 1)_+}{2}$. For $a \ge \frac{1}{4}$:
$$2 T_3(M) - 2 a^3 \;\ge\; \frac{a(4a - 1)}{2} - 2 a^3 \;=\; -\frac{a(1 - 2a)^2}{2} \;\ge\; -a^2(1 - 2a)$$
(since $a^2(1 - 2a) - \frac{a(1 - 2a)^2}{2} = \frac{a(1 - 2a)(4a - 1)}{2} \ge 0$). Applying the Bernstein closure of Theorem 2.2(2) completes the proof. $\square$

### Lemma 2.4 `[PROVED]` (3-Line RHP Möbius Cubic Bound)
*Let $\lambda = x + i y \in \mathbb{C}$ satisfy $0 \le x \le \tau < a$ and $|\lambda| \le a$, and let $R \in [0, 1/a)$. Then:*
$$\operatorname{Re}\!\left(\left(\frac{x + i y}{1 - R(x + i y)}\right)^3\right) \;\ge\; -\frac{3 \tau}{(1 - R \tau)^5}\,y^2.$$

**Proof.** Write $\frac{x + iy}{1 - R(x + iy)} = \frac{p + i y}{D}$, where $p := x - R(x^2 + y^2)$ and $D := (1 - R x)^2 + R^2 y^2 > 0$. Then $\operatorname{Re}((p + i y)^3) = p(p^2 - 3 y^2)$.
- **Case 1 ($p \le 0$):** Put $q := -p = R y^2 - x(1 - R x) \ge 0$. Since $x \ge 0$ and $1 - R x > 0$, we have $0 \le q \le R y^2$. Because $R^2 y^2 \le R^2 |\lambda|^2 < 1$, it follows that $q^2 \le R^2 y^4 < y^2 \le 3 y^2$, hence $p(p^2 - 3 y^2) = q(3 y^2 - q^2) \ge 0 \ge -\frac{3\tau y^2}{(1-R\tau)^5} D^3$.
- **Case 2 ($p > 0$):** Then $0 < p \le x(1 - R x)$ and $D \ge (1 - R x)^2 > 0$. Dropping $p^3 > 0$,
  $$\frac{p^3 - 3 p y^2}{D^3} \;\ge\; -\frac{3 p y^2}{D^3} \;\ge\; -\frac{3 x(1 - R x) y^2}{(1 - R x)^6} \;=\; -\frac{3 x y^2}{(1 - R x)^5} \;\ge\; -\frac{3 \tau y^2}{(1 - R \tau)^5}. \qquad \square$$

### Theorem 2.5 `[PROVED]` (Unconditional Proof of `L09` & `L09-q4` on an Open Indefinite-Gap Spectral Window)
*Let $(C, x)$ be any equalized soft kernel of density $a$, and let $\tau := \max(0,\, \max_{k \ge 2} \operatorname{Re}(\lambda_k)) \le \max(0,\, -\frac{1}{2}\lambda_{\min}(G_P))$.*
1. *For every $R \in [0, 1/a)$ with $R\tau < 1$,*
   $$2\operatorname{tr}(M_R^3) \;\ge\; \frac{2 a^3}{(1 - a R)^3} - a^2(1 - 2a) - \frac{3 a \tau}{(1 - R \tau)^5}.$$
2. *Consequently, **`L09` ($q = 3$, $a \in [\frac{1}{3}, \frac{1}{2})$) and `L09-q4` ($q = 4$, $a \in (\frac{1}{4}, \frac{1}{3}]$) hold unconditionally for ALL $R \in [0, 1/a)$** whenever*
   $$\tau \;\le\; \frac{c_0^{[q]}(a)}{5 a} \;=\; \begin{cases} \dfrac{(1 - 2a)(4a - 1 - 2a^2)}{5 a} & (q = 3), \\[8pt] \dfrac{a(4a - 1)}{5} & (q = 4), \end{cases}$$
   *and in particular whenever $\lambda_{\min}(G_P) \ge -\dfrac{2 c_0^{[q]}(a)}{5 a}$.*

**Proof.**
**(1)** Split non-principal eigenvalues into LHP ($\operatorname{Re}(\lambda_k) \le 0$) and RHP ($0 < \operatorname{Re}(\lambda_k) \le \tau$). Applying Lemma 2.1 to the LHP eigenvalues gives total contribution $\ge -a^2(1 - 2a)$ as in Theorem 2.2. Applying Lemma 2.4 to the RHP eigenvalues and using Schur's inequality on the skew part $\operatorname{Skew}(B) = K_P = \frac{1}{2} P \widetilde{U} P$,
$$\sum_{k \ge 2,\, \operatorname{Re}(\lambda_k) > 0} y_k^2 \;\le\; \sum_{k=2}^n y_k^2 \;\le\; \|K_P\|_F^2 \;\le\; \frac{1}{4}\|\widetilde{U}\|_F^2 \;\le\; \frac{1}{4}\sum_{i,j} x_i x_j (C_{ij} + C_{ji}) \;=\; \frac{a}{2}.$$
Multiplying by $2 \cdot \frac{-3\tau}{(1 - R\tau)^5}$ yields the exact penalty $-\frac{3 a \tau}{(1 - R\tau)^5}$.

**(2)** For $R \ge R_*^{(q)}(a)$, Theorem 1.2(3) gives $\mathcal{B}_q'''(R, a) \le 0 \le 2\operatorname{tr}(M_R^3)$ unconditionally. For $R \in [0, R_*^{(q)}(a)]$:
- By Theorem 2.2(2), every $c_k^{[q]}(a) \ge 0$, so $\left(\frac{2a^3}{(1-aR)^3} - a^2(1-2a)\right) - \mathcal{B}_q'''(R, a) = \sum_{k=0}^\infty c_k^{[q]}(a) R^k \ge c_0^{[q]}(a)$.
- At $q = 3$, $\frac{1}{2}a^2 - c_0^{[3]}(a)$ has exact Bernstein coefficients $[\frac{1}{54}, 0, \frac{1}{24}, \frac{1}{8}] \ge 0$ on $[\frac{1}{3}, \frac{1}{2}]$ (Sec. 4d), so $c_0^{[3]}(a) \le \frac{1}{2} a^2$. By Theorem 1.2(3), $R \le \frac{3}{5a}$, whence $R\tau \le \frac{3}{5a}\cdot\frac{c_0^{[3]}(a)}{5a} \le \frac{3}{50}$. Bernoulli's inequality gives $(1 - R\tau)^5 \ge 1 - 5 R\tau \ge \frac{7}{10} > \frac{3}{5}$, so $\frac{3 a \tau}{(1 - R\tau)^5} \le \frac{30}{7} a \tau \le 5 a \tau \le c_0^{[3]}(a)$.
- At $q = 4$, $c_0^{[4]}(a) = a^2(4a - 1) \le \frac{1}{3} a^2$ on $[\frac{1}{4}, \frac{1}{3}]$. By Theorem 1.2(3), $R \le \frac{2}{3a}$, whence $R\tau \le \frac{2}{3a}\cdot\frac{a(4a-1)}{5} \le \frac{2}{45}$. Bernoulli's inequality gives $(1 - R\tau)^5 \ge 1 - \frac{2}{9} = \frac{7}{9} > \frac{3}{5}$, so $\frac{3 a \tau}{(1 - R\tau)^5} \le \frac{27}{7} a \tau < 5 a \tau \le c_0^{[4]}(a)$. $\square$

---

## 3. Geometric-Stopping Markov Resolvent Flow ODE, All-$k$ Hilbert–Schmidt Lyapunov Monotonicity, & Bilateral Accretive Congruence

The resolvent flow admits an exact stochastic reparametrization with a **complete infinite family of Hilbert–Schmidt Lyapunov functions**.

### Theorem 3.1 `[PROVED]` (Riccati Resolvent Flow & All-$k$ Hilbert–Schmidt Lyapunov Monotonicity)
*Let $P \in [0, 1]^{n \times n}$ be any row-stochastic Markov transition matrix ($P \mathbf{1} = \mathbf{1}$) with a strictly positive stationary distribution $\pi \in \mathbb{R}_{>0}^n$ ($\pi^\top P = \pi^\top$). Put $\Pi := \operatorname{diag}(\pi)$ and $\widetilde{P} := \Pi^{1/2} P \Pi^{-1/2}$. For $s \in [0, \infty)$ (corresponding to $u = 1 - e^{-s} \in [0, 1)$ and $R = u / a$ when $P = \frac{1}{a} M$ on a weighted-Eulerian kernel with $\pi = x$), define the geometric-stopping Markov resolvent:*
$$P(s) \;:=\; e^{-s} P\big(I - (1 - e^{-s}) P\big)^{-1}, \qquad \widetilde{P}(s) \;:=\; \Pi^{1/2} P(s) \Pi^{-1/2}.$$
*Then:*
1. *(Stochasticity & operator contraction)* $P(s)$ is row-stochastic with stationary law $\pi$ for all $s \ge 0$, and $\|\widetilde{P}(s)\|_{\mathrm{op}} \le 1$.
2. *(Exact Riccati & trace-moment ODE)* For all $s \ge 0$ and all integers $k \ge 1$,
   $$\frac{d}{ds} P(s) \;=\; P(s)^2 - P(s), \qquad \frac{d}{ds}\operatorname{tr}\big(P(s)^k\big) \;=\; k\Big(\operatorname{tr}\big(P(s)^{k+1}\big) - \operatorname{tr}\big(P(s)^k\big)\Big).$$
3. *(All-$k$ Hilbert–Schmidt Lyapunov Theorem)* For every integer $k \ge 1$ and every $s \ge 0$,
   $$\frac{d}{ds}\big\|\widetilde{P}(s)^k\big\|_F^2 \;=\; -k\big\|\widetilde{P}(s)^k - \widetilde{P}(s)^{k+1}\big\|_F^2 \;-\; k\Big(\big\|\widetilde{P}(s)^k\big\|_F^2 - \big\|\widetilde{P}(s)^{k+1}\big\|_F^2\Big) \;\le\; 0.$$
4. *(All-$R$ HS upper envelope on weighted-Eulerian binary digraphs)* Setting $k = 1$ and $P = \frac{1}{a} M$ on any weighted-Eulerian binary oriented digraph ($\|\widetilde{M}\|_F^2 = a$) yields
   $$\|\widetilde{M}_R\|_F^2 \;\le\; \frac{a}{(1 - a R)^2} \qquad \forall R \in [0, 1/a).$$

**Proof.**
**(1)** $P(s) = \sum_{m=1}^\infty e^{-s}(1 - e^{-s})^{m-1} P^m$ is a convex combination of powers of $P$, hence row-stochastic with stationary distribution $\pi$. For any $w \in \mathbb{R}^n$, Cauchy–Schwarz on each row gives
$$\|\widetilde{P}(s) w\|_2^2 = \sum_i \pi_i \left(\sum_j P(s)_{ij} \frac{w_j}{\sqrt{\pi_j}}\right)^2 \le \sum_i \pi_i \sum_j P(s)_{ij} \frac{w_j^2}{\pi_j} = \sum_j \frac{w_j^2}{\pi_j} \sum_i \pi_i P(s)_{ij} = \|w\|_2^2,$$
so $\|\widetilde{P}(s)\|_{\mathrm{op}} \le 1$.

**(2)** Write $u = 1 - e^{-s}$, so $\frac{du}{ds} = e^{-s} = 1 - u$. Since $P(s) = (1 - u) P(I - u P)^{-1}$, differentiating gives
$$\frac{d}{ds} P(s) = -e^{-s} P(I - u P)^{-1} + e^{-s} P(I - u P)^{-1} (e^{-s} P) (I - u P)^{-1} = -P(s) + P(s)^2.$$
The trace identity follows by cyclicity of trace: $\frac{d}{ds}\operatorname{tr}(P(s)^k) = k\operatorname{tr}(P(s)^{k-1}(P(s)^2 - P(s)))$.

**(3)** Put $A := \widetilde{P}(s)$ (so $\|A\|_{\mathrm{op}} \le 1$ and $A' = A^2 - A$). Since $A$ commutes with $A'$,
$$\frac{d}{ds}(A^k) = k A^{k-1}(A^2 - A) = k(A^{k+1} - A^k).$$
Therefore
$$\frac{d}{ds}\|A^k\|_F^2 = 2\langle A^k,\, k(A^{k+1} - A^k)\rangle_F = k\Big(2\langle A^k, A^{k+1}\rangle_F - 2\|A^k\|_F^2\Big).$$
Apply the parallelogram identity $2\langle X, Y\rangle_F = \|X\|_F^2 + \|Y\|_F^2 - \|X - Y\|_F^2$ with $X = A^k$ and $Y = A^{k+1}$:
$$\frac{d}{ds}\|A^k\|_F^2 = -k\|A^k - A^{k+1}\|_F^2 - k\Big(\|A^k\|_F^2 - \|A^{k+1}\|_F^2\Big).$$
Finally, $\|A\|_{\mathrm{op}} \le 1$ implies $\|A^{k+1}\|_F^2 = \operatorname{tr}((A^k)^\top A^\top A A^k) \le \operatorname{tr}((A^k)^\top A^k) = \|A^k\|_F^2$, so both terms are $\le 0$.

**(4)** Since $\widetilde{P}(s) = \frac{1 - a R}{a} \widetilde{M}_R$, integrating $\frac{d}{ds}\|\widetilde{P}(s)\|_F^2 \le 0$ from $0$ to $s = -\log(1 - a R)$ gives $\frac{(1-aR)^2}{a^2}\|\widetilde{M}_R\|_F^2 \le \|\widetilde{P}(0)\|_F^2 = \frac{1}{a^2}\|\widetilde{M}\|_F^2 = \frac{1}{a}$. $\square$

### Theorem 3.2 `[PROVED]` (Exact Bilateral Accretive Resolvent Congruence & Symmetric Real Accretivity Interval)
*For any kernel $M$ and any $z \in \mathbb{R}$ with $I + z \widetilde{M}$ invertible, the accretive resolvent $\widetilde{N}_z = \widetilde{M}(I + z\widetilde{M})^{-1}$ satisfies the exact symmetric-part congruence:*
$$\operatorname{Sym}(\widetilde{N}_z) \;=\; (I + z\widetilde{M}^\top)^{-1}\Big(\operatorname{Sym}(\widetilde{M}) + z \widetilde{M}^\top \widetilde{M}\Big)(I + z\widetilde{M})^{-1}.$$
*Moreover, on any equalized soft kernel with density $a$ ($g = 1 - 2a$, $\sigma^2 = \sum_i x_i \delta_i^2$), the $v^\perp$-resolvent operator $I - R B$ (where $B = -\frac{1}{2} G_P + K_P$) is strictly accretive and invertible on the entire **symmetric real interval***
$$|R| \;<\; \frac{2}{\sqrt{g - g^2 - 2\sigma^2}}$$
*(in particular on all of $[-4, 4]$ whenever $a > \frac{1}{4}$).*

**Proof.** Multiply $\widetilde{N}_z + \widetilde{N}_z^\top = (I + z\widetilde{M}^\top)^{-1}\big[(I + z\widetilde{M}^\top)\widetilde{M} + \widetilde{M}^\top(I + z\widetilde{M})\big](I + z\widetilde{M})^{-1} = (I + z\widetilde{M}^\top)^{-1}\big[(\widetilde{M} + \widetilde{M}^\top) + 2 z\widetilde{M}^\top\widetilde{M}\big](I + z\widetilde{M})^{-1}$ and divide by $2$. For the accretivity interval, $\operatorname{Sym}(I - R B) = I + \frac{R}{2} G_P$ (since $K_P$ is skew-symmetric). Since $\|G_P\|_{\mathrm{op}} \le \|G_P\|_F = \sqrt{\|\widetilde{G}\|_F^2 - g^2 - 2\sigma^2} \le \sqrt{g - g^2 - 2\sigma^2}$ (already used in `universal_resolvent_accretivity`), we obtain $\operatorname{Sym}(I - R B) \succeq \big(1 - \frac{|R|}{2}\sqrt{g - g^2 - 2\sigma^2}\big) I \succ 0$ for all $|R| < \frac{2}{\sqrt{g - g^2 - 2\sigma^2}}$. When $a > \frac{1}{4}$, $g = 1 - 2a < \frac{1}{2}$ so $g - g^2 < \frac{1}{4}$, giving $\frac{2}{\sqrt{g - g^2 - 2\sigma^2}} > 4$. $\square$

---

## 4. Genuine Binary-Only Analytic Resolvent Separation Suite (`IsBinaryOffDiag`)

Fractional soft kernels (`D13` Pauli $K_4 \square K_3$, `D16` $C_4^{\text{hd}}$) broke fractional `FredholmBinomial`, which forced the repair of Goal 3 to `IsBinaryOffDiag`. Below we prove **four genuinely binary-only analytic resolvent theorems** using $A_{ij}^2 = A_{ij}$, $A \circ A^\top = 0$, $A^2 \circ A^\top = 0$, and $H_m \circ H_m^\top = 0$ — each **strictly violated on fractional controls** (and progressively separating triangle-containing digraphs and `QFree(3)`-with-4-cycles from `QFree(4)`).

### Theorem 4.1 (`R4a`) `[PROVED]` (Exact Binary Norm Conservation & Fractionality Defect)
*For any soft kernel $(C, x)$, define the nonnegative **fractionality defect** $\mathcal{F}_{\mathrm{bin}}(C, x) := \sum_{i,j} x_i x_j C_{ij}(1 - C_{ij}) \ge 0$ (which vanishes if and only if $C \in \{0, 1\}^{n \times n}$). Then:*
$$\|\widetilde{M}\|_F^2 \;=\; \bar{a} - \mathcal{F}_{\mathrm{bin}}(C, x).$$
*If $C$ is equalized and zero-diagonal binary oriented ($\mathcal{F}_{\mathrm{bin}} = 0$, $C_{ii} = 0$, $C \circ C^\top = 0$), then the projected gap and skew Hilbert–Schmidt norms are pinned identically:*
$$\|G_P\|_F^2 = 2a(1 - 2a) - 2\sigma^2, \qquad \|K_P\|_F^2 = \frac{a - \sigma^2}{2}, \qquad 4\|K_P\|_F^2 + \|G_P\|_F^2 + 4\sigma^2 + g^2 = 1.$$

**Proof.** $\|\widetilde{M}\|_F^2 = \sum_{i,j} x_i x_j C_{ij}^2 = \sum_{i,j} x_i x_j C_{ij} - \sum_{i,j} x_i x_j C_{ij}(1 - C_{ij}) = \bar{a} - \mathcal{F}_{\mathrm{bin}}$. On a binary oriented digraph, $W = A + A^\top \in \{0,1\}^{n\times n}$ and $U = A - A^\top \in \{-1,0,1\}^{n\times n}$ satisfy $G_{ij}^2 = G_{ij}$ and $U_{ij}^2 = W_{ij}$, so $\|\widetilde{G}\|_F^2 = g = 1 - 2a$ and $\|\widetilde{U}\|_F^2 = 2a$. Subtracting the rank-1 and cross-block projections onto $v$ (norm squared $g^2 + 2\sigma^2$ for $\widetilde{G}$ and $2\sigma^2$ for $\widetilde{U}$, since $\widetilde{U} v = \widetilde{G} v - g v$ has norm $\sigma$ and $v^\top \widetilde{U} v = 0$) gives $\|G_P\|_F^2 = g - g^2 - 2\sigma^2 = 2a(1-2a) - 2\sigma^2$ and $\|K_P\|_F^2 = \frac{1}{4}(2a - 2\sigma^2) = \frac{a - \sigma^2}{2}$. $\square$

### Theorem 4.2 (`R4b`) `[PROVED]` (Unconditional All-$R$ 2-Sector Binary Resolvent HS Bound & Weighted-Eulerian Sandwich)
*Let $(A, x)$ be **any** binary oriented digraph with **arbitrary** positive probability weights $x$ (no equalization required), average density $\bar{a} = x^\top A x \in (0, \frac{1}{2}]$, and let $S(R) := v^\top \widetilde{M}_R v$ for $R \in [0, 1/\rho(M))$. Then:*
$$\operatorname{tr}(\widetilde{M}^\top \widetilde{M}_R) \;\ge\; \bar{a} \qquad\text{and}\qquad \|\widetilde{M}_R\|_F^2 \;\ge\; S(R)^2 + \frac{\bar{a}}{1 - \bar{a}}\big(1 - S(R)\big)_+^2.$$
*In particular, for every $R$ with $S(R) \le 1$, $\|\widetilde{M}_R\|_F^2 \ge \bar{a} + \dfrac{(S(R) - \bar{a})^2}{1 - \bar{a}}$. Combined with Theorem 3.1(4), every binary weighted-Eulerian digraph satisfies the tight two-sided resolvent HS sandwich:*
$$a + \frac{a^4 R^2}{(1 - a)(1 - a R)^2} \;\le\; \|\widetilde{M}_R\|_F^2 \;\le\; \frac{a}{(1 - a R)^2} \qquad \forall R \in \left[0, \frac{1 - a}{a}\right].$$

**Proof.** Write $\widetilde{M}_R = X^{1/2} K_R X^{1/2}$ where $K_R := A + R A X A + R^2 A X A X A + \cdots \ge A$ entrywise. Partition $V \times V = \mathcal{A} \sqcup \mathcal{A}^c$ where $\mathcal{A} = \{(i,j) : A_{ij} = 1\}$, with product measures $\mu(\mathcal{A}) = \bar{a}$ and $\mu(\mathcal{A}^c) = 1 - \bar{a}$ under $\mu(i,j) = x_i x_j$. Put $\alpha(R) := \sum_{(i,j)\in\mathcal{A}} x_i x_j (K_R)_{ij} = \operatorname{tr}(\widetilde{M}^\top \widetilde{M}_R)$. Since $(K_R)_{ij} \ge A_{ij} = 1$ on $\mathcal{A}$, we have $\alpha(R) \ge \bar{a}$. By Cauchy–Schwarz on $\mathcal{A}$ and $\mathcal{A}^c$,
$$\|\widetilde{M}_R\|_F^2 = \sum_{i,j} x_i x_j (K_R)_{ij}^2 \;\ge\; \frac{\alpha(R)^2}{\bar{a}} + \frac{(S(R) - \alpha(R))^2}{1 - \bar{a}} \;=\; S(R)^2 + \frac{(\alpha(R) - \bar{a} S(R))^2}{\bar{a}(1 - \bar{a})}.$$
If $S(R) \le 1$, then $\alpha(R) \ge \bar{a} \ge \bar{a} S(R)$, so $(\alpha(R) - \bar{a} S(R))^2 \ge \bar{a}^2(1 - S(R))^2$, giving $S(R)^2 + \frac{\bar{a}}{1-\bar{a}}(1-S(R))^2 = \bar{a} + \frac{(S(R)-\bar{a})^2}{1-\bar{a}}$. If $S(R) > 1$, dropping the nonnegative second term gives $S(R)^2$. On weighted-Eulerian kernels, $S(R) = \frac{a}{1-aR} \le 1 \iff R \le \frac{1-a}{a}$, and $S(R) - a = \frac{a^2 R}{1 - a R}$. $\square$

**Sharp Binary-vs.-Fractional Separation (Sec. 6b):** Passed on **31/31 binary digraphs**; **strictly violated at $R = 0$ on ALL 5 fractional controls** by $-\mathcal{F}_{\mathrm{bin}} < 0$: $C_4^{\text{hd}}$ ($-0.0625$), $0.35 J_6$ ($-0.2275$), $\frac{1}{2}(C_4 + C_4^\top)$ ($-0.1250$), $0.9 C_7^{1,2}$ ($-0.0257$), and $\operatorname{Sym}(K_4 \square K_3)$ ($-0.1250$).

### Theorem 4.3 (`R4c`) `[PROVED]` (3-Sector Binary `QFree(3)` Resolvent-Trace Coupling Inequality — Arbitrary Weights)
*Let $(A, x)$ be **any** binary `QFree(3)` digraph with **arbitrary** positive weights $x$ (no equalization required). Put $S_2 := v^\top \widetilde{M}^2 v$ and $\tau_3 := \sum_{i,j} x_i x_j A_{ij}(A X A)_{ij}$ (weighted transitive-triangle count). Partition $V \times V = \mathcal{A} \sqcup \mathcal{G} \sqcup \mathcal{A}^\top$ (measures $\bar{a},\, 1 - 2\bar{a},\, \bar{a}$). Then for all $R \in [0, 1/\rho(M))$:*
1. *(Exact backward-sector trace identity)* $\beta(R) := \sum_{(i,j)\in\mathcal{A}^\top} x_i x_j (K_R)_{ij} = \operatorname{tr}(\widetilde{M}\widetilde{M}_R) = \sum_{k=4}^\infty R^{k-2} T_k(M)$.
2. *(Sector lower bounds)* $\alpha(R) \ge \bar{a} + R\tau_3$ and $\gamma(R) := \sum_{(i,j)\in\mathcal{G}} x_i x_j (K_R)_{ij} \ge R(S_2 - \tau_3)$.
3. *(Coupled HS–Trace Inequality)*
   $$\|\widetilde{M}_R\|_F^2 \;\ge\; \frac{\alpha(R)^2}{\bar{a}} + \frac{\gamma(R)^2}{1 - 2\bar{a}} + \frac{\beta(R)^2}{\bar{a}} \;\ge\; \frac{(\bar{a} + R\tau_3)^2}{\bar{a}} + \frac{R^2(S_2 - \tau_3)^2}{1 - 2\bar{a}} + \frac{\big(\operatorname{tr}(\widetilde{M}\widetilde{M}_R)\big)^2}{\bar{a}}.$$

**Proof.** $\beta(R) = \sum_{i,j} x_i x_j A_{ji} (K_R)_{ij} = \operatorname{tr}(X A X K_R) = \operatorname{tr}(\widetilde{M} \widetilde{M}_R) = \sum_{k=2}^\infty R^{k-2} T_k(M)$; since $A$ is `QFree(3)`, $T_2 = T_3 = 0$. Because $K_R \ge A + R A X A$ entrywise, $\alpha(R) \ge \sum_{\mathcal{A}} x_i x_j (1 + R(AXA)_{ij}) = \bar{a} + R\tau_3$. Crucially, `QFree(3)` means $A^2 \circ A^\top = 0$, so $A X A$ vanishes identically on $\mathcal{A}^\top$; hence $\sum_{\mathcal{G}} x_i x_j (A X A)_{ij} = \sum_{V\times V} x_i x_j (A X A)_{ij} - \sum_{\mathcal{A}} x_i x_j (A X A)_{ij} = S_2 - \tau_3$, yielding $\gamma(R) \ge R(S_2 - \tau_3)$. Applying Cauchy–Schwarz independently on the three disjoint sectors $\mathcal{A}, \mathcal{G}, \mathcal{A}^\top$ gives (3). $\square$

**Sharp Separation (Sec. 6c):** Passed on **24/24 binary `QFree(3)` digraphs** (including unequalized **`D21_12v`** and all random irregulars, $\beta(R) - \operatorname{tr}(\widetilde{M}\widetilde{M}_R)$ err $= 1.39 \times 10^{-17}$); **strictly violated** by all fractional controls AND by the triangle-containing binary tournament $P_7^{\text{0d}}$ (gap $-1.26 \times 10^{-4}$ at $R = 0.05$).

### Theorem 4.4 (`R4d`) `[PROVED]` (All-$m$ Binary `QFree(2m)` Oriented-Reachability Compression)
*Let $m \ge 1$ and let $(A, x)$ be **any** binary `QFree(2m)` digraph with arbitrary positive weights $x$. Put $S_k := v^\top \widetilde{M}^k v$. Then for every $R \in [0, 1/\rho(M))$:*
$$\|\widetilde{M}_R\|_F^2 \;\ge\; \left\|\sum_{k=1}^m R^{k-1} \widetilde{M}^k\right\|_F^2 \;\ge\; \frac{2}{1 - \sum_{i=1}^n x_i^2}\left(\sum_{k=1}^m R^{k-1} S_k\right)^2.$$
*In particular, for every binary `QFree(4)` digraph ($m = 2$, dividing by $R^2$ as $R \to \infty$ in the truncated sum),*
$$\|\widetilde{M}^2\|_F^2 \;\ge\; \frac{2}{1 - \sum_{i=1}^n x_i^2}\,S_2^2 \;>\; 2 S_2^2.$$

**Proof.** Let $H_m := \operatorname{supp}(A + A^2 + \dots + A^m) \subset V \times V$. If $(i, j) \in H_m$ and $(j, i) \in H_m$ (including $i = j$), concatenating a directed walk of length $p \in [1, m]$ from $i$ to $j$ and a directed walk of length $q \in [1, m]$ from $j$ to $i$ produces a closed directed walk of length $p + q \in [2, 2m]$ (hence a directed cycle of length $\le 2m$), contradicting `QFree(2m)`. Therefore $H_m$ is disjoint from both $H_m^\top$ and the diagonal $\Delta = \{(i,i)\}$, so
$$2\mu(H_m) = \mu(H_m) + \mu(H_m^\top) \le 1 - \mu(\Delta) = 1 - \sum_{i=1}^n x_i^2.$$
Since $\widetilde{M}_R \ge \sum_{k=1}^m R^{k-1}\widetilde{M}^k \ge 0$ entrywise and the truncated sum $X^{1/2}(\sum_{k=1}^m R^{k-1} A(XA)^{k-1})X^{1/2}$ is supported on $H_m$, Cauchy–Schwarz on $H_m$ gives
$$\|\widetilde{M}_R\|_F^2 \ge \left\|\sum_{k=1}^m R^{k-1}\widetilde{M}^k\right\|_F^2 \ge \frac{1}{\mu(H_m)}\left(\sum_{k=1}^m R^{k-1} S_k\right)^2 \ge \frac{2}{1 - \sum_i x_i^2}\left(\sum_{k=1}^m R^{k-1} S_k\right)^2. \qquad \square$$

**Sharp `QFree(4)`-vs.-`QFree(3)` Separation (Sec. 6d):** Passed on **12/12 binary `QFree(4)` digraphs**; **strictly violated** on the binary `QFree(3)` Cayley digraph $C_{15}^{1,2,4,8}$ (which has 0 triangles but contains 4-cycles via $1+2+4+8 = 15$): on $C_{15}^{1,2,4,8}$, $\|\widetilde{M}^2\|_F^2 / S_2^2 = \frac{105}{64} = 1.640625 < 2 < \frac{15}{7}$ (gap $-2.54 \times 10^{-3}$), and likewise violated on $P_7^{\text{0d}}$ ($-0.0350$) and fractional $0.35 J_6$ ($-0.0210$).

---

## 5. Coupled 2-Coboundary Hodge-DATG (`DualRowTri`, Hodge–KBS Law, Exact 2-Mode Circulants, & Scalar Local Frustration)

On an undirected weighted simple graph $(W, x)$ ($W = W^\top \in \{0, 1\}^{n \times n}$, $W_{ii} = 0$, clique 2-complex $\Sigma(W)$), equip the space of skew 1-cochains $C^1(\Sigma(W)) = \{f : f_{ij} = -f_{ji},\, f_{ij} = 0\text{ when } W_{ij} = 0\}$ with the weighted inner product $\|f\|_{1, W}^2 := \sum_{i < j} x_i x_j W_{ij} f_{ij}^2 = \frac{1}{2}\sum_{i,j} x_i x_j W_{ij} f_{ij}^2$. Define:
- **Weighted divergence (down-coboundary adjoint):** $(\delta_0^* f)_i := \sum_j x_j W_{ij} f_{ij}$, with $\|\delta_0^* f\|_x^2 := \sum_i x_i (\delta_0^* f)_i^2 = \langle f, \Delta_1^{\text{down}} f\rangle_{1,W}$.
- **Triangle curl (2-coboundary):** $(\delta_1 f)_{ijk} := f_{ij} + f_{jk} + f_{ki}$ on every triangle $W_{ij} W_{jk} W_{ki} = 1$, with
  $$\frac{1}{6}\|\delta_1 f\|_W^2 \;:=\; \frac{1}{6}\sum_{i,j,k} x_i x_j x_k W_{ij} W_{jk} W_{ki} (\delta_1 f)_{ijk}^2 \;=\; \langle f, \Delta_1^{\text{up}} f\rangle_{1,W}.$$
- **Weighted Hodge 1-Laplacian:** $\mathcal{L}_1^{\text{Hodge}}(\Sigma(W), x) := \Delta_1^{\text{down}} + \Delta_1^{\text{up}}$, with orthogonal Hodge decomposition $C^1 = \operatorname{im}(\delta_0) \oplus \operatorname{im}(\delta_1^*) \oplus \mathcal{H}^1$, Betti number $\beta_1 := \dim \mathcal{H}^1$, and first positive Hodge eigenvalue $\Lambda_1^+(W, x) := \lambda_{\min}^+(\mathcal{L}_1^{\text{Hodge}})$. Write $t_3(W_{\text{off}}, x) := \sum_{i,j,k} x_i x_j x_k W_{ij} W_{jk} W_{ki}$ and $\bar{a} := \frac{1}{2}\sum_{i,j} x_i x_j W_{ij}$.

### Theorem 5.1 `[PROVED]` (Binary 2-Coboundary Quantization & General-Graph Hodge–Kendall–Babington Smith Law)
*Let $D = (V, A)$ be any binary orientation of $(W, x)$, with skew orientation cochain $u := A - A^\top \in \{-1, +1\}^{E(W)}$ ($\|u\|_{1, W}^2 = \bar{a}$), out/in-degrees $d_k^+ = (A x)_k$, $d_k^- = (A^\top x)_k$, and directed triangle weight $T_3(A, x) = \operatorname{tr}((AX)^3)$.*
1. *(Exact 2-coboundary quantization)* On every triangle $\{i,j,k\}$ of $W$, $(\delta_1 u)_{ijk}^2 = 1 + 8\,\mathbf{1}[\{i,j,k\}\text{ is }\vec{C}_3]$. Summing gives
   $$\frac{1}{6}\|\delta_1 u\|_W^2 \;=\; \frac{1}{6} t_3(W_{\text{off}}, x) + \frac{8}{3} T_3(A, x).$$
   In particular, $D$ is `QFree(3)` **if and only if** the triangle-averaged curl energy equals $\frac{1}{6} t_3(W_{\text{off}}, x)$ (unit curl on every triangle).
2. *(General-Graph Hodge–Kendall–Babington Smith Identity)*
   $$\frac{8}{3} T_3(A, x) \;=\; \big\langle u,\, \mathcal{L}_1^{\text{Hodge}}(\Sigma(W), x)\, u\big\rangle_{1,W} - \sum_{k=1}^n x_k (d_k^+ - d_k^-)^2 - \frac{1}{6} t_3(W_{\text{off}}, x).$$
   *(On $W = K_n$ with uniform $x$, $\mathcal{L}_1^{\text{Hodge}} = I$ identically, recovering the classical Kendall–Babington Smith tournament identity with zero loss!)*
3. *(Spectral `QFree(3)` Obstruction)* Let $P_{\mathcal{H}^1}$ be the orthogonal projection onto $\mathcal{H}^1(\Sigma(W), x)$. Then
   $$\frac{8}{3} T_3(A, x) \;\ge\; \Lambda_1^+(W, x)\Big(\bar{a} - \|P_{\mathcal{H}^1} u\|_{1, W}^2\Big) - \sum_{k=1}^n x_k (d_k^+ - d_k^-)^2 - \frac{1}{6} t_3(W_{\text{off}}, x).$$
   In particular, **if $\beta_1(\Sigma(W)) = 0$ and $\Lambda_1^+(W, x)\,\bar{a} > \frac{1}{6} t_3(W_{\text{off}}, x)$**, then **NO Eulerian `QFree(3)` orientation of $(W, x)$ exists**!

**Proof.** On any oriented triangle $\{i, j, k\}$ of $W$, the three signs $u_{ij}, u_{jk}, u_{ki} \in \{\pm 1\}$ sum to $\pm 3$ if the triangle is a directed 3-cycle $\vec{C}_3$ and $\pm 1$ if it is transitive; hence $(\delta_1 u)_{ijk}^2 = 1 + 8\,\mathbf{1}[\vec{C}_3]$. Each unordered directed 3-cycle corresponds to $6$ ordered triples in $T_3(A, x)$? Wait: carefully, each unordered $\vec{C}_3$ has **$3$** cyclic ordered triples contributing to $\operatorname{tr}((AX)^3)$ and **$6$** permutations in $\sum_{i,j,k} x_i x_j x_k W_{ij} W_{jk} W_{ki}$, so $\frac{1}{6}\sum_{i,j,k} x_i x_j x_k W_{ij} W_{jk} W_{ki}\cdot 8\,\mathbf{1}[\vec{C}_3] = \frac{8}{6}\cdot 2 T_3(A, x) = \frac{8}{3} T_3(A, x)$! Adding $\|\delta_0^* u\|_x^2 = \sum_k x_k (d_k^+ - d_k^-)^2$ to both sides yields (2), and bounding $\langle u, \mathcal{L}_1^{\text{Hodge}} u\rangle_{1,W} \ge \Lambda_1^+(W, x)\|(I - P_{\mathcal{H}^1}) u\|_{1,W}^2 = \Lambda_1^+(W, x)(\bar{a} - \|P_{\mathcal{H}^1} u\|_{1,W}^2)$ yields (3). $\square$

> [!NOTE]
> **Why Coupled `DualRowTri` (`‖(δ_1 u)_t‖ ≥ 1`) Kills Pauli $K_4 \square K_3$ / `A_3` in 1 Line:** Applying the Bochner–Weitzenböck identity (`weighted_bochner_weitzenbock` in [HodgeAndFredholm.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/HodgeAndFredholm.lean)) to a vector orientation $u$ with unit spokes and enforcing only the coupled 2-coboundary constraint $\|(\delta_1 u)_{ijk}\|_2^2 \ge 1$ on every triangle immediately gives $\frac{8}{3} T_3^{\text{vec}}(u) = \frac{1}{6}\|\delta_1 u\|_W^2 - \frac{1}{6} t_3(W_{\text{off}}, x) \ge 0$ — annihilating the negative Pauli triangle score of $K_4 \square K_3$ and `A_3` (`D09`) in a single line, while simultaneously showing that proving $T_3 > (3a-1)^2/2$ requires the Hodge spectral gap $\Lambda_1^+$ (or harmonic obstruction) beyond mere $T_3 \ge 0$!

### Theorem 5.2 `[PROVED]` (Exact $\mathbb{F}_2^r$ Cayley Hodge Block Formula & Explicit $\beta_1 = 0$ Certificates)
*Let $W = \operatorname{Cay}(\mathbb{F}_2^r, S)$ ($0 \notin S$, $n = 2^r$, uniform weights $x = \frac{1}{n}\mathbf{1}$). Under Fourier transform over $\widehat{\mathbb{F}_2^r}$, the weighted Hodge 1-Laplacian $\mathcal{L}_1^{\text{Hodge}}(\Sigma(W))$ block-diagonalizes into $2^r - 1$ tiny real symmetric blocks (one per nontrivial character $\chi \in \widehat{\mathbb{F}_2^r} \setminus \{1\}$) supported on the active generator set $S_\chi^- := \{s \in S : \chi(s) = -1\}$:*
$$\mathcal{L}_1^{\text{Hodge}}(\chi) \;=\; \frac{2}{2^r}\Big(J_{S_\chi^-} + L(G_\chi)\Big),$$
*where $J_{S_\chi^-}$ is the all-ones matrix and $L(G_\chi)$ is the combinatorial graph Laplacian on vertex set $S_\chi^-$ with an edge $\{a, b\}$ whenever $a + b \in S$.*

**Proof.** Because every element $s \in S$ is an involution ($s + s = 0$), a character-mode 1-cochain $f(y, y + s) = \chi(y) c_s$ satisfies skew-symmetry $f(y + s, y) = -f(y, y + s)$ iff $\chi(s) = -1$ (so $c_s = 0$ for $\chi(s) = +1$). Unordered edges give $\|f\|_2^2 = \frac{n}{2}\sum_{s \in S_\chi^-} c_s^2$. For the down-Laplacian, $(\delta_0^* f)(y) = \chi(y)\sum_{s \in S_\chi^-} c_s$, contributing $\frac{1}{n}\cdot\frac{n}{n/2} J_{S_\chi^-} = \frac{2}{n} J_{S_\chi^-}$. For any triangle $\{y, y+a, y+b\}$ ($a, b, a+b \in S$), $\chi(a)\chi(b)\chi(a+b) = \chi(0) = +1$, so **either $0$ or exactly $2$** of $\{a, b, a+b\}$ lie in $S_\chi^-$. Each unordered triangle with $2$ active edges has a **unique** vertex $y$ incident to both active steps $\{a, b\} \subset S_\chi^-$ ($a + b \in S$), where its curl equals $\chi(y)(c_a - c_b)$. Summing over $y \in \mathbb{F}_2^r$ gives $n \sum_{\{a,b\}\in E(G_\chi)} (c_a - c_b)^2$, which after dividing by the edge norm $\frac{n}{2}$ and vertex weight $n$ yields $\frac{2}{n} L(G_\chi)$. $\square$

**Exact Rational $\beta_1 = 0$ Non-Orientability Certificates (Sec. 7b):**
Applying Theorems 5.1(3) and 5.2 immediately certifies **ZERO Eulerian `QFree(3)` orientations** on:
- **$\overline{\text{Petersen}}$** ($10$v, $6$-reg, $\bar{a} = \frac{3}{10}$, $\beta_1 = 0$, $\Lambda_1^+ = \frac{1}{5}$): Hodge–KBS margin $= \frac{1}{5}\cdot\frac{3}{10} - \frac{30}{1000} = \mathbf{+\frac{3}{100} = +0.030000}$.
- **$\overline{\text{Clebsch}}$** ($\operatorname{Cay}(\mathbb{F}_2^4, \{w(s) \in \{2,3\}\})$, $16$v, $10$-reg, $\bar{a} = \frac{5}{16}$, $\beta_1 = 0$, $\Lambda_1^+ = \frac{1}{4}$): Hodge–KBS margin $= \frac{1}{4}\cdot\frac{5}{16} - \frac{160}{4096} = \mathbf{+\frac{5}{128} = +0.0390625}$.
- **$\overline{K_4 \square K_4}$** ($\operatorname{Cay}(\mathbb{F}_2^4, S_{\text{both}\ne 0})$, $16$v, $9$-reg, **$\bar{a} = \frac{9}{32} = 0.28125 < \frac{1}{3}$!!**, $\beta_1 = 0$, $\Lambda_1^+ = \frac{1}{8}$): Hodge–KBS margin $= \frac{1}{8}\cdot\frac{9}{32} - \frac{96}{4096} = \mathbf{+\frac{3}{256} = +0.01171875}$ — proving non-orientability **even strictly below the CH(3) threshold $\frac{1}{3}$!**

### Theorem 5.3 `[PROVED]` (Two-Sided Harmonic-Fraction Sandwich for Binary `QFree(3)` & Coupled `DualRowTri`)
*Let $u$ be any binary `QFree(3)` orientation cochain (or any coupled `DualRowTri` cochain with $\|u\|_{1,W}^2 \le \bar{a}$ and $\|(\delta_1 u)_{ijk}\|_2 \ge 1$ on every triangle) on $(W, x)$, with $\lambda_{\max}^{\text{up}} := \lambda_{\max}(\Delta_1^{\text{up}})$ and $\lambda_{\max}^{\text{down}} := \lambda_{\max}(\Delta_1^{\text{down}})$. Then:*
1. *(Upper harmonic ceiling — holds for BOTH binary `QFree(3)` and coupled `DualRowTri`)*
   $$\frac{\|P_{\mathcal{H}^1} u\|_{1, W}^2}{\bar{a}} \;\le\; 1 - \frac{t_3(W_{\text{off}}, x)}{6\,\bar{a}\,\lambda_{\max}^{\text{up}}} - \frac{\|\delta_0^* u\|_x^2}{\bar{a}\,\lambda_{\max}^{\text{down}}}.$$
2. *(Lower harmonic floor — holds for every binary `QFree(3)` orientation)*
   $$\frac{\|P_{\mathcal{H}^1} u\|_{1, W}^2}{\bar{a}} \;\ge\; 1 - \frac{\frac{1}{6} t_3(W_{\text{off}}, x) + \|\delta_0^* u\|_x^2}{\Lambda_1^+(W, x)\,\bar{a}}.$$
   *In particular, any binary `QFree(3)` orientation on $(W, x)$ with $\Lambda_1^+(W, x)\,\bar{a} > \frac{1}{6} t_3(W_{\text{off}}, x) + \|\delta_0^* u\|_x^2$ **forces $\beta_1(\Sigma(W)) \ge 1$**.*

**Proof.** Decompose $u = u_{\mathcal{H}} + u_{\text{ex}} + u_{\text{coex}}$ orthogonally in $C^1 = \mathcal{H}^1 \oplus \operatorname{im}(\delta_0) \oplus \operatorname{im}(\delta_1^*)$, so $\|u_{\mathcal{H}}\|^2 + \|u_{\text{ex}}\|^2 + \|u_{\text{coex}}\|^2 = \|u\|^2 \le \bar{a}$ (with equality for binary $u$). Since $\Delta_1^{\text{down}}$ acts on $\operatorname{im}(\delta_0)$ with spectrum $\le \lambda_{\max}^{\text{down}}$ and $\Delta_1^{\text{up}}$ acts on $\operatorname{im}(\delta_1^*)$ with spectrum $\le \lambda_{\max}^{\text{up}}$:
$$\|u_{\text{ex}}\|_{1,W}^2 \;\ge\; \frac{\|\delta_0^* u\|_x^2}{\lambda_{\max}^{\text{down}}}, \qquad \|u_{\text{coex}}\|_{1,W}^2 \;\ge\; \frac{\frac{1}{6}\|\delta_1 u\|_W^2}{\lambda_{\max}^{\text{up}}} \;\ge\; \frac{t_3(W_{\text{off}}, x)}{6\,\lambda_{\max}^{\text{up}}},$$
yielding (1). For (2), on a binary `QFree(3)` orientation, $\langle u, \mathcal{L}_1^{\text{Hodge}} u\rangle_{1,W} = \|\delta_0^* u\|_x^2 + \frac{1}{6} t_3(W_{\text{off}}, x)$ by Theorem 5.1(1); simultaneously $\langle u, \mathcal{L}_1^{\text{Hodge}} u\rangle_{1,W} \ge \Lambda_1^+(W, x)(\bar{a} - \|u_{\mathcal{H}}\|_{1,W}^2)$. Rearranging gives (2). $\square$

**Application to $\overline{K_4 \square K_3}$ (`D13`, $\beta_1 = 2$, Sec. 7c):** On $\overline{K_4 \square K_3}$ ($12$v, $6$-reg, $\bar{a} = \frac{1}{4}$, $t_3/6 = \frac{24}{1728} = \frac{1}{72}$, $\lambda_{\max}^{\text{up}} = \frac{1}{2}$), flat uncoupled harmonic cochains achieve harmonic fraction `1.000`, whereas **Theorem 5.3(1) immediately forces every coupled `DualRowTri` cochain down to harmonic fraction $\le 1 - \frac{1/72}{(1/4)(1/2)} = \frac{8}{9} \approx 0.888889$** — matching the exact scalar $L^1$-Grothendieck harmonic maximum $\frac{8}{9}$!

### Theorem 5.4 `[PROVED]` (Exact 2-Mode Hodge Decomposition of All Tight All-$q$ Interval Circulants $C_n^{1..k}$)
*For every $k \ge 1$ and every $n \ge 3k + 1$ (covering **all** tight all-$q$ CH circulants $C_{qk+1}^{1..k}$ for every $q \ge 3$), consider the undirected interval circulant $W = C_n^{\pm\{1,\dots,k\}}$ with uniform weights $x = \frac{1}{n}\mathbf{1}$ and canonical forward orientation $u^*(i, i+s) = +1$ ($s \in \{1, \dots, k\}$).*
1. *(Exact harmonic 1-cochain, $\beta_1 \ge 1$)* The translation-invariant 1-cochain $h(i, i+s) := s$ satisfies $\delta_0^* h = 0$ and $\delta_1 h = 0$ (so $h \in \mathcal{H}^1$ and $\beta_1(\Sigma(C_n^{1..k})) \ge 1$).
2. *(Exact curl eigenvector)* The translation-invariant 1-cochain $v(i, i+s) := 2k + 1 - 3s$ satisfies $\delta_0^* v = 0$, $\langle h, v\rangle_{1,W} = 0$, and (for $k \ge 2$)
   $$\Delta_1^{\text{up}}\,v \;=\; \frac{2k + 1}{n}\,v.$$
3. *(Exact 2-mode Hodge decomposition & exact harmonic fraction)* $u^*$ decomposes **exactly** into two orthogonal Hodge eigenmodes:
   $$u^* \;=\; \frac{3}{2k + 1}\,h \;+\; \frac{1}{2k + 1}\,v, \qquad \frac{\|P_{\mathcal{H}^1} u^*\|_{1,W}^2}{\bar{a}} \;=\; \frac{3k + 3}{4k + 2} \;\xrightarrow{k \to \infty}\; \frac{3}{4}.$$
4. *(Exact $\theta = 0$ SOS maximality)* On the translation-invariant subspace $\mathcal{V}_0 = \{f(i, i+s) = c_s\}$, the scaled up-Laplacian $H(0) := n\,\Delta_1^{\text{up}}|_{\mathcal{V}_0}$ satisfies the exact sum-of-squares identity
   $$(2k + 1) I_k - H(0) \;=\; W_0 \;:=\; \frac{1}{3}\sum_{\substack{1 \le a, b, c \le k \\ a + b + c = 2k + 1}} (e_a + e_b + e_c)(e_a + e_b + e_c)^\top \;\succeq\; 0,$$
   proving $\lambda_{\max}(\Delta_1^{\text{up}}|_{\mathcal{V}_0}) = \frac{2k + 1}{n}$ ($k \ge 2$) and showing $u^*$ **saturates the upper harmonic sandwich of Theorem 5.3(1) on $\mathcal{V}_0$ with exact zero slack!** *(Numerical sweep across all $\theta \in [0, 2\pi)$ for $k = 1..20$ confirms $\lambda_{\max}(H(\theta)) \le 2k + 1$ globally on all Fourier blocks; a short closed-form proof for $\theta \ne 0$ remains a pleasant open lemma.)*

**Proof.** Because $n \ge 3k + 1$, no wrap-around triangles exist: every unordered triangle of $W$ has the unique form $\{i, i+a, i+a+b\}$ with $1 \le a, b$ and $a + b \le k$. On any translation-invariant cochain $c = (c_1, \dots, c_k)$, $\delta_0^* c = 0$ trivially and $(\delta_1 c)(i, i+a, i+a+b) = c_a + c_b - c_{a+b}$.
- **(1)** For $h_s = s$, $h_a + h_b - h_{a+b} = a + b - (a + b) = 0$, so $h \in \mathcal{H}^1$.
- **(2)–(3)** Notice $u^*_s = 1 = \frac{3}{2k+1} s + \frac{1}{2k+1}(2k+1-3s)$, and $\sum_{s=1}^k s(2k+1-3s) = (2k+1)\frac{k(k+1)}{2} - 3\frac{k(k+1)(2k+1)}{6} = 0$, so $h \perp v$! Moreover, for every triple $(a, b, a+b)$ with $a+b \le k$, $v_a + v_b - v_{a+b} = (2k+1-3a)+(2k+1-3b)-(2k+1-3(a+b)) = 2k+1$. Summing over all triangles incident to step $r \in \{1, \dots, k\}$: step $r$ appears as $a$ in $(k - r)$ triangles (sign $+1$), as $b$ in $(k - r)$ triangles (sign $+1$), and as $a + b$ in $(r - 1)$ triangles (sign $-1$), so
  $$(H(0) v)_r = \big[2(k - r) - (r - 1)\big](2k + 1) = (2k + 1 - 3 r)(2k + 1) = (2k + 1) v_r.$$
  Dividing by $n$ gives $\Delta_1^{\text{up}} v = \frac{2k+1}{n} v$. The harmonic fraction is $\frac{\|\frac{3}{2k+1} h\|^2}{\|u^*\|^2} = \frac{9}{(2k+1)^2}\cdot\frac{k(k+1)(2k+1)/6}{k} = \frac{3k+3}{4k+2}$.
- **(4)** On $K_{2k+1} = C_{2k+1}^{\pm\{1..k\}}$, every unordered pair has a unique cyclic step in $\{1, \dots, k\}$, and $\mathcal{L}_1^{\text{Hodge}}(K_{2k+1}) = (2k + 1) I$. Restricting to $\theta = 0$ (where $\Delta_1^{\text{down}} = 0$), the triangles of $K_{2k+1}$ partition identically into the non-wrapping triangles ($a + b \le k$, contributing $H(0)$) and the wrapping triangles ($1 \le a, b, c \le k$, $a + b + c = 2k + 1$, each unordered wrapping triangle appearing $3$ times in the ordered sum, contributing $W_0$). Hence $H(0) + W_0 = (2k + 1) I_k$. $\square$

### 5.5 `[CONJECTURE]` Scalar Local Frustration Audit (Including Turn 66's `D15`)
Round 8's **Scalar Local Frustration** (minimizing the exact local star quadratic $Q_\ell(u_\ell) = \sum_{i,j\in I_\ell} x_i x_j G_{ij}(1 + u_{\ell i} u_{\ell j})$ over $u_\ell \in [-1, 1]^{I_\ell}$ with $\sum_{i \in I_\ell} x_i u_{\ell i} = \delta_\ell$) remains **100% undefeated** across all tested binary gap graphs — including Turn 66's 7-site witness `D15` ($r = (64,160,128,96,224,224,1)$, $N = 897$, $E_G = \{02,03,12,13,45,06,26\}$, $a = \frac{603521}{1609218}$), which broke the subset LP (`-56655488/215798547627`). As confirmed in [verify_ext3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/datg_ext3_analytic_resolvent/verify_ext3.py) (Sec. 7e), even the single unweighted 3-spoke square on $\{0, 2, 6\}$ at pivots $4, 5$ proves the exact rational lower bound
$$D_{\text{loc}}(\text{D15}) \;\ge\; \frac{3}{2}\sigma^2 - Z + \frac{64512}{897^3} \;=\; \frac{15375648}{647395642881} \;\approx\; +2.375 \times 10^{-5} \;>\; 0.$$

---

## 6. Concrete Next Steps (Lean 4 Formalization Queue & Analytic Proof Roadmap)

### A. Immediate 0-`sorry` Lean 4 Formalization Targets (Ordered by Value-to-Effort)
All proofs in Sections 1–5 above use purely finite algebraic identities, Bernstein polynomials, Cauchy–Schwarz, and matrix trace identities — zero heavy measure theory or contour integration is required:
1. **LHP & Indefinite-Gap RHP Proof of `L09` ($q = 3$) & `L09-q4` ($q = 4$)** (Theorems 1.1, 1.2, 2.2, 2.3, 2.5):
   - Lemma 2.1 (`P_1(t, w) >= 0`) and Lemma 2.4 (3-line RHP bound) are 10-line `ring` + `nlinarith` lemmas in Lean 4.
   - All zero-subdivision Bernstein certificates ($c_0..c_2$ for $q = 3$, $c_0..c_4$ for $q = 4$, and finite-truncation root caps $N = 6, 9$) check directly by `norm_num` + `ring`.
   - Together these prove `L09` and `L09-q4` (hence `FredholmBinomialHolds 3` and `4`!) in Lean 4 for **every** PSD-gap, regular tournament, symmetric, and small-indefinite-gap soft kernel!
2. **Binary-Only Resolvent Separation Suite (`R4a`–`R4d`)** (Theorems 4.1–4.4):
   - Immediately upgrades `IsBinaryOffDiag` in [Core.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Core.lean) from an unused predicate into a working spectral/resolvent calculus (all 4 proofs are pure `Finset.sum` + Cauchy–Schwarz).
3. **General-Graph Hodge–Kendall–Babington Smith Law, Harmonic Sandwich, & Exact 2-Mode Circulants** (Theorems 5.1, 5.3, 5.4):
   - Pairs directly with `weighted_bochner_weitzenbock` in [HodgeAndFredholm.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/HodgeAndFredholm.lean) and provides the first exact all-$q$ Hodge spectral characterization of the extremal CH circulants $C_{qk+1}^{1..k}$.
4. **Riccati Flow & All-$k$ Hilbert–Schmidt Lyapunov Monotonicity** (Theorems 3.1–3.2):
   - Extends `universal_resolvent_accretivity` symmetrically to $[-4, 4]$ and adds the first nonlinear resolvent Lyapunov theorem to `LeanCH/DATG/`.

### B. Deep Analytic Proof Roadmap (Attacking Unrestricted `L09-AllQ` & `CH(3)`/`CH(q)`)
Our results pinpoint the **exact remaining analytic bottleneck** for `L09` ($q = 3$) and `L09-AllQ`:
- **What is now completely solved:** Every kernel whose gap operator has $\lambda_{\min}(G_P) \ge -\frac{2 c_0^{[q]}(a)}{5a}$ (including ALL PSD-gap kernels, ALL tournaments, ALL symmetric kernels, and an open RHP neighborhood) is **completely proved** by spectral Möbius positivity alone!
- **Where spectral-only bounds stop (and why binary tooth is essential):** When $G_P$ has a large negative eigenvalue $\lambda_{\min}(G_P) \ll -2\tau_*(a)$ (as in `K_4 □ K_3` where $\lambda_{\min}(G_P) = -\frac{1}{3}$, or dense bipartite/multipartite gap graphs), a non-principal eigenvalue $\lambda_k = x_k + i y_k$ can enter the right half-plane $x_k > \tau_*(a)$ with large imaginary part $y_k$, where $\operatorname{Re}((\frac{\lambda_k}{1-R\lambda_k})^3)$ can be negative. **Crucially, fractional kernels (`D13` Pauli $K_4 \square K_3$, `D16` $C_4^{\text{hd}}$) exploit this exact RHP window to break `FredholmBinomial`!**
- **The exact next analytic bridge to build:** Couple **Theorem 4.3 (`R4c`: 3-sector binary `QFree(3)` resolvent-trace inequality)** and **Theorem 5.3 (Hodge–KBS harmonic-fraction sandwich)** directly into the RHP spectral budget! Specifically:
  1. On a binary `QFree(3)` digraph, large RHP eigenvalues of $B = -\frac{1}{2} G_P + K_P$ require simultaneously aligning large negative eigenvectors of $G_P$ (cut/multipartite gap modes) with large imaginary modes of $K_P$ — which Theorem 5.3 constrains via the harmonic-fraction upper bound $\|P_{\mathcal{H}^1} u\|_{1,W}^2 \le \bar{a}(1 - \frac{t_3}{6\bar{a}\lambda_{\max}^{\text{up}}})$.
  2. Test whether the **coupled `L09` + binary HS envelope** (comparing $2\operatorname{tr}(M_R^3)$ against the forced growth of $\|\widetilde{M}_R\|_F^2$ in `R4b`/`R4c` vs. the Markov contraction ceiling $\frac{a}{(1-aR)^2}$ in Theorem 3.1(4)) yields an obstruction to $\lambda_k$ having simultaneously large $x_k > 0$ and large $y_k$ on binary `QFree(3)`/`QFree(4)` digraphs!
  3. Prove the clean open lemma from Theorem 5.4(4): $\lambda_{\max}(H(\theta)) \le 2k + 1$ for all $\theta \in [0, 2\pi)$ and all $k \ge 2$ on $C_n^{1..k}$, completing the global (all-frequency) saturation of Theorem 5.3(1) by all tight CH circulants $C_{qk+1}^{1..k}$.
