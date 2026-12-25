# Wave 11 Slot 8: Binary Four-Sector Resolvent + Schur Non-Normality (`L09-AllQ` / Goal 3) and Entropic Sinkhorn–Schrödinger $n\log n$ Metric Scaling

**Scope.** Execution of Blueprint B Pillar 4 (Track A) and the Blueprint B Moonshot (Track B) from [carbon_extend_datg_extremal_analytic/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_extend_datg_extremal_analytic/report.md), anchored against [sec10_resolvent.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex), [AnalyticResolventDATG.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AnalyticResolventDATG.lean) (`P57`), [datg_ext3_analytic_resolvent/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/datg_ext3_analytic_resolvent/report.md) (`D51`, `V44`), and [LEADS_LEDGER.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md).

**Standalone Verification.** All rational Bernstein certificates, rational obstruction witnesses, complex Schur decompositions, four-sector separation tests, damped-Newton log-domain Sinkhorn scalings, and exact Gauss–Kronrod thermodynamic integrals are reproduced in [verify_slot8_resolvent_sinkhorn.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot8_binary_resolvent_sinkhorn/verify_slot8_resolvent_sinkhorn.py), verified under `python -u -B -W error` with `np.seterr(all="raise")` (**`EXIT=0`, `0` warnings, `5.06s`**).

---

## Executive Scorecard

| Item | Status | Sharp Mathematical Outcome |
| :--- | :--- | :--- |
| **A1.** Split Schur Non-Normality `(4.1a)`–`(4.1c)` + Exact Commutator `[B, B*] = [G_P, K_P]` + Perron Eberlein Bound | **`[PROVED]`** | Corrects two algebraic typos in Blueprint B `(4.1)`–`(4.2)` (`-\sigma^2` not `-\frac{3}{2}\sigma^2`; `[B, B^*] = [G_P, K_P]` without `\frac{1}{\sqrt{2}}`), splits the Schur defect evenly ($\frac{1}{2}\|N\|_F^2$ each to real/imaginary budgets), and proves the Lean-ready Perron lower bound $\|N\|_F \ge \sqrt{2a^2 + \|[G_P, K_P]\|_F / \sqrt{2}} - \sqrt{2}\,a$. |
| **A2.** Constant-3 RHP Zone (`Rx \le 1/36`) & Global Zero-Linear-Term RHP Möbius Lemma (`C = 24, p = 5`) | **`[PROVED]`** | Elementary 3-line calculus-free proof via $3 - 18r + 96r^3 = 3(1-4r)^2(1+2r) \ge 0$, eliminating the $O(R)$ denominator penalty of `Thm 10.2(2)(c)`. |
| **A3.** Upgraded Schur+RHP Closure of `L09` ($q=3$) & `L09-q4` ($q=4$) + Spectrum-Free Corollary | **`[PROVED]`** | Pushes the unconditional RHP closure ceiling from $\tau \le \frac{c_0^{[q]}(a)}{5a}$ to $\tau_{\mathrm{im}} \le \frac{c_0^{[q]}(a) + a\Delta_{\mathrm{SN}}}{3(a - \Delta_{\mathrm{SN}})}$ (**$1.67\times$** universal gain even at $\Delta_{\mathrm{SN}} = 0$, up to **$4.44\times$** on `prime_4[0d]`, immediately closing `T3[I_4][hd]` and all high-non-normality kernels with $\Delta_{\mathrm{SN}} \ge \Delta_{\mathrm{SN}}^*$). Certified by zero-subdivision exact `Fraction` Bernstein polynomials on all four endpoints. |
| **A4.** Binary Four-Sector Resolvent Separation `R4e` `(4.3)` & Universal All-$R$ Orientation Congruence `R4f` | **`[PROVED]`** | Proves four-sector entrywise nonnegativity $s_I, s_{\mathcal{A}}, s_{\mathcal{A}^\top}, s_{\mathcal{G}} \ge 0$, $s_{\mathcal{A}} \ge 2\operatorname{tr}(\widetilde{A}_{\mathrm{bin}}\widetilde{M}_R^2)$, $s_{\mathcal{A}} + s_{\mathcal{G}} \ge 2\operatorname{tr}(\widetilde{M}\widetilde{M}_R^2) + 2R\operatorname{tr}(\widetilde{M}^2\widetilde{M}_R^2)$ strictly rejecting `0.9 C_7`, `C_4^{hd}`, and `D13` $K_4 \square K_3$ Pauli ($-\frac{5}{1152}$ and 48 negative entries in $M_R$); proves $\widetilde{M}_R - \widetilde{M}_R^\top = (I - R\widetilde{M})^{-1}(\widetilde{M} - \widetilde{M}^\top)(I - R\widetilde{M}^\top)^{-1}$ without Eulerianity, giving an all-$R$ resolvent Schur imaginary floor. |
| **A5.** Closing Unrestricted Binary `L09` / `LiteralCH3` via Spectrum + Schur Non-Normality Alone | **`[OBSTRUCTED]`** | Almost all binary $\mathrm{QFree}(3,4)$ kernels enter the unclosed RHP window by $3.7\times$–$51\times$ ($\tau_{\mathrm{im}} \to \frac{\sqrt{3}}{4\pi} \approx 0.13783$). An exact $4 \times 4$ normal spectrum at $a = \frac{3}{8}, \tau_{\mathrm{im}} = \frac{1}{8}$ satisfies binary `(4.1a)`–`(4.1b)` yet yields $2T_3 = -\frac{1}{32} < 0 < \frac{1}{64}$; spectrum-only bounds hit a hard ceiling $\le 0.07582$ ($a = 1/3$) / $\le 0.08181$ ($a = 3/8$) even with zero LHP penalty, while twisted binary kernels (`BLK_SAT24[hd]`) have $\Delta_{\mathrm{SN}} = 4.38 \times 10^{-4}$ with $\tau_{\mathrm{im}} = 0.08586$. Closing unrestricted binary `L09` requires entrywise/spectral coupling via `R4e` + `R4f`, not spectrum + $\|N\|_F^2$ alone. |
| **B1–B3.** Weighted Sinkhorn–Schrödinger Foundations `(M.1)`–`(M.4)`, $H(x)$ Conservation Law, Eulerian & Non-Eulerian $O(u^2)$ Curvature Laws | **`[PROVED]`** | Complete Lean-ready proofs for arbitrary $x \in \Delta_n$ ($x > 0$): girth repulsion `(M.2)`, Exact Primal–Dual Entropic Variational Principle with KL remainder (generalizing `(M.4)`), exact thermodynamic integral $\int_0^\infty \sum S_{ij} d_D\,d\beta = H(x)$ (unweighted: $n\log n$), small-$\beta$ girth bound, Osborne limit, exact Eulerian $O(u^2)$ law, and **exact non-Eulerian $d$-out-regular $\pi$-weighted $O(u^2)$ SNC law** $\Phi_{\mathrm{Sink}}(D, \pi; \beta) - B_{q,d}(\beta) = (\mathbb{E}_{i\sim\pi}[|N_2^+(i)|] - d)e^{-2\beta} + O(e^{-3\beta})$. |
| **Kills B1–B3.** Unweighted Pointwise / Rate / Average-Degree Moonshot Majorization | **`[DISPROVED]`** | **Kill B1:** Every non-Eulerian $d$-out-regular digraph has $\frac{1}{n}\Psi_{\mathrm{Osb}}(\theta^*) < d$, refuting BOTH $\Phi_{\mathrm{Sink}} \ge B_{q,d}$ and $-\Phi'_{\mathrm{Sink}} \ge -B'_{q,d}$ at large $\beta$ (minimal witnesses: `C7+clone_8v`, `C9+clone_10v`). **Kill B2:** Eulerian `Eul D21(2,13)` ($52$v, $\mathrm{QFree}(6)$) refutes rate dominance $-\Phi'_{\mathrm{Sink}} \ge -B'_{6, 8}$ at $\beta = 0.7$ (`-0.004126`). **Kill B3:** Eulerian `Eul D21(2,11)` ($44$v, $\mathrm{QFree}(5)$) refutes average-degree $\Phi_{\mathrm{Sink}} \ge B_{5, \overline{d^+}}$ at $\beta = 0.7$ (`-0.002939`). |
| **B4.** All-$\beta$ Sinkhorn Majorization for ALL Finite Abelian Cayley $\mathrm{QFree}(q)$ Digraphs | **`[PROVED]`** | 10-line induction on $|G|$ via Kneser's Addition Theorem + Abel summation proves $|B_m^+(0)| \ge \min(m,q)d + 1$ and $\Phi_{\mathrm{Sink}}(D; \beta) \ge B_{q,d}(\beta)$ for ALL $\beta \ge 0$ and ALL $q \ge 2$. Verified on `3,408/3,408` circulants (`q=3..5`, `0` violations). |
| **B5.** $\pi$-Weighted Sinkhorn Repair (`x = \pi`, simple random walk stationary law) — Four Unconditional Theorems | **`[PROVED]`** | Completely cures Kills B1–B3! Proves: (1) universal 1-step floor $\Phi_{\mathrm{Sink}}(D,\pi;\beta) \ge \log(1 + d_{\mathrm{geom}}(\pi)e^{-\beta})$ and exact $c_1^{\mathrm{Osb}}(D,\pi) = d$ on all $d$-out-regular digraphs via $r_i^{\mathrm{Osb}} = \sqrt{\pi_i}$; (2) 3-line unconditional $q=2$ Rényi-2 Stationary Entropy Theorem $H(\pi) \ge H_2(\pi) \ge \log(2d+1)$; (3) 5-line all-$\beta$ closure of all strongly connected diameter-2 oriented digraphs (incl. all irregular tournaments!) via time-reversal $P^*$; (4) exact All-$q$ Markov–Sinkhorn Shortcut-Ambiguity Master Formula unifying Pillar 2 `(2.2)` & Moonshot `(M.1)`–`(M.4)` and proving $\Phi_{\mathrm{Sink}}(D,\pi;\beta) \ge B_{q,d_{\mathrm{geom}}(\pi)}(\beta)$ for ALL $q$-shortcut-free $\mathrm{QFree}(q)$ digraphs! |
| **B6.** Unrestricted $\pi$-Weighted Sinkhorn Majorization ($\Phi_{\mathrm{Sink}}(D,\pi;\beta) \ge B_{q,d}(\beta)$) & Regular Unweighted Majorization | **`[OPEN]`** | Survived `0` violations across `3,408` circulants, `8/8` non-circulant regular atoms (`W43 §§3–4`, `W_d^{(L)}`), `13/13` irregular/adversarial graphs (Kills B1–B3, `D21_60v`, `D30_144v`, `W43 §5`, `TT_8+G_4`), and deterministic SA (`0` violations). On $d$-out-regular digraphs, $\beta \mapsto \Phi_{\mathrm{Sink}}(D,\pi;\beta) - B_{q,d}(\beta)$ smoothly interpolates between **Caccetta–Häggkvist** at $\beta = 0$ ($H(\pi) \ge \log(qd+1)$) and **Stationary Seymour Second Neighborhood** at $\beta \to \infty$ ($\mathbb{E}_\pi[|N_2^+|] \ge d$). |

---

## Part I (Track A): Binary Four-Sector Resolvent & Schur Non-Normality (`L09-AllQ` / Goal 3)

### A1. Exact Split Schur Non-Normality & Perron-Sharpened Eberlein Commutator `[PROVED]`

Let $(C, x)$ be an equalized soft kernel of order $n$ and density $a \in (0, \frac{1}{2})$: $C \in [0, 1]^{n \times n}$, $C + C^\top \le J$, $x \in \Delta_n$ ($x > 0$), $Cx = a\mathbf{1}$. Set $v = \sqrt{x}$ ($\|v\|_2 = 1$), $P = I - vv^\top$, $\widetilde{M} = X^{1/2} C X^{1/2}$, $W = C + C^\top$, $G = J - W$, $U = C - C^\top$, $\widetilde{G} = X^{1/2} G X^{1/2}$, $\widetilde{U} = X^{1/2} U X^{1/2}$, and
$$B := P\widetilde{M}P, \qquad G_P := P\widetilde{G}P, \qquad K_P := \tfrac{1}{2}P\widetilde{U}P, \qquad \sigma^2 := \sum_{i=1}^n x_i\bigl((Gx)_i - (1 - 2a)\bigr)^2.$$
Since $C = \frac{1}{2}(J - G + U)$ and $P\widetilde{J}P = Pvv^\top P = 0$, we have the exact Hermitian/skew-Hermitian decomposition
$$B = -\tfrac{1}{2}G_P + K_P, \qquad B^\top = -\tfrac{1}{2}G_P - K_P.$$
Let $B|_{v^\perp} = Q(\Lambda + N)Q^*$ be a complex Schur triangularization on $v^\perp$, with eigenvalues $\lambda_k = x_k + iy_k$ ($k = 2, \dots, n$) and strictly upper triangular nilpotent part $N$. Define the binary defect $F_{\mathrm{bin}}(C, x) := \sum_{i,j} x_i x_j C_{ij}(1 - C_{ij}) \ge 0$ (which vanishes identically on binary zero-diagonal kernels, and equals $\frac{1}{4}\sum_i x_i^2$ on half-diagonal binary kernels $C = \frac{1}{2}I + A$).

#### Theorem A1 (Split Schur Non-Normality & Exact Commutator — Correcting Blueprint B `(4.1)`–`(4.2)`) `[PROVED]`

For every equalized soft kernel $(C, x)$ of density $a$:
1. **Exact Split Schur Identities `(4.1a)`–`(4.1c)`:**
   $$\sum_{k=2}^n x_k^2 + \tfrac{1}{2}\|N\|_F^2 = \tfrac{1}{4}\|G_P\|_F^2 \le \frac{a(1 - 2a) - \sigma^2}{2}, \tag{4.1a}$$
   $$\sum_{k=2}^n y_k^2 + \tfrac{1}{2}\|N\|_F^2 = \|K_P\|_F^2 \le \frac{a - \sigma^2}{2}, \tag{4.1b}$$
   $$\sum_{k=2}^n (x_k^2 + y_k^2) + \|N\|_F^2 = \|B\|_F^2 = a(1 - a) - \sigma^2 - F_{\mathrm{bin}}(C, x) - \sum_{i,j} x_i x_j C_{ij} C_{ji}. \tag{4.1c}$$
   On every **zero-diagonal binary oriented** kernel ($C \in \{0, 1\}^{n \times n}$, $C \circ C^\top = 0$), equality holds in all three equations `(4.1a)`–`(4.1c)`. On **half-diagonal binary** kernels ($C = \frac{1}{2}I + A$), equality still holds in `(4.1a)` (since $G_{ii} = 1 - 1 = 0$), while `(4.1b)` equals $\frac{a - \sigma^2 - \frac{1}{2}\sum_i x_i^2}{2} \le \frac{a - \sigma^2}{2}$.
2. **Exact Commutator Identity & Perron-Sharpened Eberlein Lower Bound `(4.2)`:**
   $$[B, B^*] = [B, B^\top] = [G_P, K_P] \qquad \text{(exact, with unit coefficient $1$)}, \tag{4.2a}$$
   $$\|[G_P, K_P]\|_F^2 \le 4\|B\|_F^2\|N\|_F^2 - 2\|N\|_F^4 \qquad \text{(Kress–de Vries–Wegmann)}, \tag{4.2b}$$
   $$\|[G_P, K_P]\|_F \le \sqrt{2}\,\|N\|_F\bigl(2a + \|N\|_F\bigr) \;\Longrightarrow\; \|N\|_F \ge \sqrt{2a^2 + \frac{\|[G_P, K_P]\|_F}{\sqrt{2}}} - \sqrt{2}\,a. \tag{4.2c}$$

*Proof.*
1. Write $N_H = \frac{1}{2}(N + N^*)$ and $N_S = \frac{1}{2}(N - N^*)$. Because $N$ is strictly upper triangular, $N^*$ is strictly lower triangular, so $\operatorname{tr}(N^2) = 0$ and $\langle N, N^* \rangle_F = \operatorname{tr}(N^2) = 0$. Hence
   $$\|N_H\|_F^2 = \tfrac{1}{4}\bigl(\|N\|_F^2 + \|N^*\|_F^2 + 2\operatorname{Re}\langle N, N^*\rangle_F\bigr) = \tfrac{1}{2}\|N\|_F^2, \qquad \|N_S\|_F^2 = \tfrac{1}{2}\|N\|_F^2.$$
   In the Schur basis, $-\frac{1}{2}G_P|_{v^\perp} = \operatorname{Re}(\Lambda) + N_H$ and $K_P|_{v^\perp} = i\operatorname{Im}(\Lambda) + N_S$, and diagonals are orthogonal to strictly triangular matrices, giving $\frac{1}{4}\|G_P\|_F^2 = \sum_{k=2}^n x_k^2 + \frac{1}{2}\|N\|_F^2$ and $\|K_P\|_F^2 = \sum_{k=2}^n y_k^2 + \frac{1}{2}\|N\|_F^2$.
   Now compute $\|G_P\|_F^2$ and $\|K_P\|_F^2$ explicitly using $P = I - vv^\top$ and $\widetilde{G}v = X^{1/2}Gx$, $\widetilde{U}v = X^{1/2}Ux$:
   - From $Cx = a\mathbf{1}$, we have $Ux = 2a\mathbf{1} - Wx = -(1 - 2a)\mathbf{1} + Gx = \delta$, where $\delta := Gx - (1 - 2a)\mathbf{1}$ satisfies $x^\top \delta = 0$ and $\|X^{1/2}\delta\|_2^2 = \sigma^2$.
   - Since $\widetilde{G}v = (1-2a)v + X^{1/2}\delta$, $v^\top \widetilde{G}v = 1 - 2a$, and $\|\widetilde{G}v\|_2^2 = (1-2a)^2 + \sigma^2$:
     $$\|G_P\|_F^2 = \|\widetilde{G}\|_F^2 - 2\|\widetilde{G}v\|_2^2 + (v^\top \widetilde{G}v)^2 = \sum_{i,j} x_i x_j G_{ij}^2 - (1-2a)^2 - 2\sigma^2 \le \sum_{i,j} x_i x_j G_{ij} - (1-2a)^2 - 2\sigma^2 = (1-2a) - (1-2a)^2 - 2\sigma^2 = 2a(1-2a) - 2\sigma^2.$$
     Dividing by $4$ gives `(4.1a)`, with equality whenever $G_{ij} \in \{0, 1\}$ (both zero-diag and half-diag binary kernels!).
   - Since $\widetilde{U}v = X^{1/2}\delta$ and $v^\top \widetilde{U}v = 0$, $\|\widetilde{U}v\|_2^2 = \sigma^2$:
     $$\|K_P\|_F^2 = \tfrac{1}{4}\bigl(\|\widetilde{U}\|_F^2 - 2\|\widetilde{U}v\|_2^2\bigr) = \tfrac{1}{4}\sum_{i,j} x_i x_j (C_{ij} - C_{ji})^2 - \tfrac{1}{2}\sigma^2.$$
     Since $C_{ij}, C_{ji} \ge 0$ and $C_{ij} + C_{ji} \le 1$, $(C_{ij} - C_{ji})^2 \le C_{ij} + C_{ji} - 2C_{ij}C_{ji} \le C_{ij} + C_{ji}$ (with equality on zero-diagonal binary oriented kernels, and exact gap $-\frac{1}{2}\sum_i x_i^2$ on half-diagonal binary kernels since $C_{ii} - C_{ii} = 0$). Summing $\sum_{i,j} x_i x_j(C_{ij} + C_{ji}) = 2a$ yields `(4.1b)`.
   - Adding `(4.1a)` and `(4.1b)` gives `(4.1c)` with exact defect $-\sigma^2$ (note: Blueprint B Eq. `(4.1)` mistakenly wrote $-\frac{3}{2}\sigma^2$ by overcounting the cross-projection of $G_P$ and $K_P$).
2. Direct expansion of $[B, B^\top] = [-\frac{1}{2}G_P + K_P, -\frac{1}{2}G_P - K_P]$ using $G_P^\top = G_P$ and $K_P^\top = -K_P$ yields
   $$[B, B^\top] = \tfrac{1}{2}[G_P, K_P] - \tfrac{1}{2}[K_P, G_P] = [G_P, K_P]$$
   (correcting Blueprint B Eq. `(4.2)`'s spurious $\frac{1}{\sqrt{2}}$ factor). Equation `(4.2b)` is the standard Kress–de Vries–Wegmann (1974) identity on $B|_{v^\perp}$. For `(4.2c)`, write $T = \Lambda + N$ in the Schur basis:
   $$[T, T^*] = [\Lambda, N^*] + [N, \Lambda^*] + [N, N^*].$$
   Since $[\Lambda, N^*]_{ij} = (\lambda_i - \lambda_j)\overline{N_{ji}}$ is strictly lower triangular and $[N, \Lambda^*]_{ij} = (\overline{\lambda_j} - \overline{\lambda_i})N_{ij}$ is strictly upper triangular, they are Frobenius-orthogonal! By Perron–Frobenius on $\widetilde{M} \ge 0$ ($\widetilde{M}v = av$), $|\lambda_i| \le a$ for all $i$, so $|\lambda_i - \lambda_j| \le 2a$ and
   $$\|[\Lambda, N^*] + [N, \Lambda^*]\|_F^2 = 2\sum_{i < j} |\lambda_i - \lambda_j|^2 |N_{ij}|^2 \le 8a^2\|N\|_F^2 \implies \|[\Lambda, N^*] + [N, \Lambda^*]\|_F \le 2\sqrt{2}\,a\|N\|_F.$$
   For the strictly upper triangular matrix $N$, Böttcher–Wenzel (2008) / elementary Cauchy–Schwarz gives $\|[N, N^*]\|_F \le \sqrt{2}\|N\|_F^2$ (for strictly triangular $N$, an elementary 3-line proof uses $\|[N, N^*]\|_F^2 = 2(\|NN^*\|_F^2 - \operatorname{Re}\operatorname{tr}(N^2(N^*)^2)) \le 2\|NN^*\|_F^2 \le 2\|N\|_F^4$, since $\operatorname{tr}(N^2(N^*)^2) = \|N^2\|_F^2 \ge 0$!). By the triangle inequality,
   $$\|[G_P, K_P]\|_F = \|[T, T^*]\|_F \le 2\sqrt{2}\,a\|N\|_F + \sqrt{2}\|N\|_F^2 = \sqrt{2}\|N\|_F(2a + \|N\|_F).$$
   Solving the quadratic in $\|N\|_F \ge 0$ yields `(4.2c)`. $\square$

**Key Consequence (`\Delta_{\mathrm{SN}}` Double Leverage).** Define the combined **non-normality + gap-variance parameter**
$$\Delta_{\mathrm{SN}} := \sigma^2 + \|N\|_F^2 \in \bigl[0,\, a(1 - 2a)\bigr].$$
By `(4.1a)`–`(4.1b)`:
1. **LHP cubic floor boost:** Since $\sum_{k=2}^n x_k = -a$ and $x_k \in [-a, a]$, adding `a` times `(4.1a)` to $\sum_{k=2}^n x_k^3$ gives (for the LHP/real cubic sum) an **extra $+a\,\Delta_{\mathrm{SN}}$** floor in $2\operatorname{tr}(M^3)$ (already at $R=0$, $2\sum_{k=2}^n x_k^2 \le a(1-2a) - \Delta_{\mathrm{SN}}$ reduces the maximum negative LHP cubic loss from $-a \cdot a(1-2a)$ to $-a(a(1-2a) - \Delta_{\mathrm{SN}})$, adding $+a\,\Delta_{\mathrm{SN}}$ directly to $c_0^{[q]}(a)$!).
2. **RHP imaginary-budget shrink:** Writing $\mathcal{R}_{\mathrm{im}} := \{k \ge 2 : x_k > 0,\; y_k \ne 0\}$, `(4.1b)` gives
   $$2\sum_{k \in \mathcal{R}_{\mathrm{im}}} y_k^2 \le 2\sum_{k=2}^n y_k^2 \le a - \Delta_{\mathrm{SN}}.$$
3. **Automatic cap on $\tau_{\mathrm{im}}$:** Define $\tau_{\mathrm{im}} := \max\bigl(0,\; \max_{k \in \mathcal{R}_{\mathrm{im}}} x_k\bigr)$. Because non-real eigenvalues occur in conjugate pairs $x_k \pm iy_k$, `(4.1a)` gives
   $$4\tau_{\mathrm{im}}^2 + \Delta_{\mathrm{SN}} \le 2\sum_{k=2}^n x_k^2 + \Delta_{\mathrm{SN}} \le a(1 - 2a) \implies \tau_{\mathrm{im}} \le \tfrac{1}{2}\sqrt{a(1 - 2a) - \Delta_{\mathrm{SN}}}. \tag{4.1d}$$
   Crucially, **real** RHP eigenvalues ($x_k > 0, y_k = 0$) contribute $+(\frac{x_k}{1 - Rx_k})^3 > 0$ for all $R \in [0, 1/a)$ and can NEVER hurt `L09`!

---

### A2. Constant-3 RHP Zone & Zero-Linear-Term RHP Möbius Cubic Lemma `[PROVED]`

In [sec10_resolvent.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex) (`Thm 10.2(2)(c)`), the RHP lower bound $\operatorname{Re}((\frac{x+iy}{1-R(x+iy)})^3) \ge -\frac{5xy^2}{(1-Rx)^6}$ wasted both the leading constant ($5$ instead of $3$) and had a large linear $O(R)$ blow-up from $(1-Rx)^{-6}$. Both losses are eliminated simultaneously in three lines without calculus.

#### Lemma A2 (Constant-3 Zone & Global Zero-Linear-Term RHP Möbius Bound) `[PROVED]`

Let $x \ge 0$, $y \in \mathbb{R}$, $R \ge 0$ satisfy $s := Rx \in [0, 1)$ and $R^2(x^2 + y^2) < 1$. Then:
1. **(Constant-3 RHP Zone, Lemma A2a):** For all $s = Rx \in [0, \tfrac{1}{36}]$,
   $$\operatorname{Re}\!\left(\left(\frac{x + iy}{1 - R(x + iy)}\right)^3\right) \;\ge\; -3 x y^2.$$
2. **(Global Zero-Linear-Term Bound, Lemma A2b):** For all $s = Rx \in [0, 1)$,
   $$\operatorname{Re}\!\left(\left(\frac{x + iy}{1 - R(x + iy)}\right)^3\right) \;\ge\; -3 x y^2 \left(1 + \frac{24\,(Rx)^2}{(1 - Rx)^5}\right).$$

*Proof.* The cases $x = 0$ (both sides $0$) and $y = 0$ (LHS $= (\frac{x}{1-Rx})^3 \ge 0 = \text{RHS}$) are immediate. Assume $x > 0$, $y \ne 0$, and scale by $R^3 > 0$: set $s = Rx \in (0, 1)$, $w = R^2 y^2 > 0$, $p = s(1 - s) - w$, and $D = (1 - s)^2 + w$. Then
$$R^3 \operatorname{Re}\!\left(\left(\frac{x + iy}{1 - R(x + iy)}\right)^3\right) = \frac{p(p^2 - 3w)}{D^3}.$$
- **Case $w \ge s(1 - s)$:** Set $q := w - s(1 - s) \ge 0$, so $p = -q \le 0$. Because $R^2(x^2 + y^2) < 1$ implies $w < 1 - s^2 \le 1$, we have $0 \le q < w < 1 \implies q^2 < w$, whence $p(p^2 - 3w) = q(3w - q^2) \ge 0$, so LHS $\ge 0 > \text{RHS}$.
- **Case $0 < w < s(1 - s)$:** Write $w = s(1 - s)u$ with $u \in (0, 1)$, so $p = s(1 - s)(1 - u) > 0$ and $D = (1 - s)\bigl((1 - s) + su\bigr)$. Canceling one factor of $(1 - s)$ between numerator and denominator gives
  $$\frac{p(3w - p^2)}{sw D^3} = \frac{3(1 - u) - s(1 - s)\frac{(1 - u)^3}{u}}{(1 - s)^2\bigl((1 - s) + su\bigr)^3}.$$
  Since $(1 - u)^3 - (1 - 3u) = u^2(3 - u) > 0$ on $u \in (0, 1)$, we have $(1 - u)^3 \ge 1 - 3u$, and by AM–GM $3u + \frac{s(1 - s)}{u} \ge 2\sqrt{3s(1 - s)}$; also $(1 - s) + su \ge 1 - s$. Combining these yields the master bound
  $$\frac{p(3w - p^2)}{sw D^3} \;\le\; \frac{3 + 3s(1 - s) - 2\sqrt{3s(1 - s)}}{(1 - s)^5}.$$
  Now apply this to both claims:
  - **Part 1 ($s \in [0, \frac{1}{36}]$):** Let $r = \sqrt{s} \in [0, \frac{1}{6}]$. Since $1 - s \ge \frac{35}{36} > \frac{3}{4}$, $2\sqrt{3s(1 - s)} > 3r$, and by Bernoulli $(1 - s)^5 \ge 1 - 5s$:
    $$3(1 - s)^5 - \bigl(3 + 3s(1 - s) - 2\sqrt{3s(1 - s)}\bigr) \ge 3(1 - 5s) - (3 + 3s - 3r) = 3r(1 - 6r) \ge 0.$$
    Hence $\frac{p(3w - p^2)}{sw D^3} \le 3$, proving Lemma A2a.
  - **Part 2 ($s \in [0, 1)$):** It suffices to show $3 + 3s(1 - s) - 2\sqrt{3s(1 - s)} \le 3(1 - s)^5 + 72 s^2$.
    - On $s \in [0, \frac{1}{4}]$ ($r = \sqrt{s} \in [0, \frac{1}{2}]$): $1 - s \ge \frac{3}{4} \implies 2\sqrt{3s(1 - s)} \ge 3r$, and $(1 - s)^5 = 1 - 5s + s^2\bigl(10 - 10s + s^2(5 - s)\bigr) \ge 1 - 5s + \frac{15}{2}s^2$. Hence
      $$\bigl(3(1 - s)^5 + 72s^2\bigr) - \bigl(3 + 3s(1 - s) - 2\sqrt{3s(1 - s)}\bigr) \ge 3\bigl(1 - 5s + \tfrac{15}{2}s^2\bigr) + 72s^2 - (3 + 3s - 3s^2 - 3r) = r\bigl(3 - 18r + \tfrac{195}{2}r^3\bigr) \ge r\bigl(3 - 18r + 96r^3\bigr) = 3r(1 - 4r)^2(1 + 2r) \ge 0.$$
    - On $s \in [\frac{1}{4}, 1)$: dropping $-2\sqrt{3s(1 - s)} \le 0$ and $3(1 - s)^5 \ge 0$, we have $3 + 3s(1 - s) \le 3 + \frac{3}{4} = \frac{15}{4} < \frac{9}{2} = 72(\frac{1}{4})^2 \le 72s^2$.
  Hence $\frac{p(3w - p^2)}{sw D^3} \le 3\bigl(1 + \frac{24 s^2}{(1 - s)^5}\bigr)$ for all $s \in [0, 1)$. $\square$

*(Remark: Numerically, the exact Constant-3 zone extends to $s_0 \approx 0.04919$; the closed rational threshold $s \le \frac{1}{36}$ suffices for zero-subdivision Lean proofs.)*

---

### A3. Upgraded Schur+RHP Closure Theorem for `L09` ($q=3$) and `L09-q4` ($q=4$) `[PROVED]`

Recall from [sec10_resolvent.tex](file:///c:/Users/briel/OneDrive/Documents/lean-ch/paper/datg/sections/sec10_resolvent.tex) (`Thm 10.1`–`10.2`) that the all-$R$ resolvent obstruction `L09-AllQ` is $2\operatorname{tr}(M_R^3) \ge \mathcal{B}_q'''(R, a)$ on $R \in [0, 1/a)$, where for $q \in \{3, 4\}$, `Thm 10.2(1)` already closes $R \ge R_*^{(q)}(a)$ with $R_*^{(3)}(a) = \frac{3}{5a}$ and $R_*^{(4)}(a) = \frac{2}{3a}$ (and `P57` / [AnalyticResolventDATG.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AnalyticResolventDATG.lean) formalizes the exact series decomposition $\sum_{k=0}^\infty c_k^{[q]}(a) R^k$, where $c_k^{[q]}(a) \ge 0$ for all $k \ge 0$ and $c_0^{[3]}(a) = (1-2a)(4a - 1 - 2a^2)$, $c_0^{[4]}(a) = a^2(4a - 1)$).

#### Theorem A3 (Upgraded Schur+RHP Closure for `L09` and `L09-q4`) `[PROVED]`

Let $(C, x)$ be an equalized soft kernel of density $a \in [\frac{1}{3}, \frac{1}{2})$ (for $q = 3$) or $a \in (\frac{1}{4}, \frac{1}{3}]$ (for $q = 4$), with Schur non-normality + gap-variance parameter $\Delta_{\mathrm{SN}} = \sigma^2 + \|N\|_F^2$ (or any valid lower bound $\Delta \in [0, \Delta_{\mathrm{SN}}]$, e.g., from `(4.2c)`). If
$$\tau_{\mathrm{im}} := \max\bigl(0,\; \max\{x_k : k \ge 2,\; y_k \ne 0\}\bigr) \;\le\; \frac{c_0^{[q]}(a) + a\,\Delta_{\mathrm{SN}}}{3\bigl(a - \Delta_{\mathrm{SN}}\bigr)}, \tag{A3.1}$$
then $2\operatorname{tr}(M_R^3) \ge \mathcal{B}_q'''(R, a)$ holds for **ALL** $R \in [0, 1/a)$.

*Proof (100% Algebraic, Zero Calculus, Zero Subdivisions).*
For $R \ge R_*^{(q)}(a)$ ($R_*^{(3)} = \frac{3}{5a}$, $R_*^{(4)} = \frac{2}{3a}$), `Thm 10.2(1)` (`P57`) closes unconditionally. Fix $R \in [0, R_*^{(q)}(a)]$.
1. **Schur-upgraded LHP + series floor:** Following `Thm 10.2(2)(a)` (`P57`) on all eigenvalues $k \ge 2$ with $x_k \le 0$ and dropping positive contributions $(\frac{x_k}{1 - Rx_k})^3 > 0$ from real RHP eigenvalues ($x_k > 0, y_k = 0$), the identity $2\sum_{k=2}^n x_k^2 \le a(1-2a) - \Delta_{\mathrm{SN}}$ from `(4.1a)` strengthens the constant term of the LHP lower bound from $c_0^{[q]}(a)$ to $c_0^{[q]}(a) + a\,\Delta_{\mathrm{SN}}$:
   $$2\operatorname{tr}(M_R^3) - \mathcal{B}_q'''(R, a) \;\ge\; \bigl(c_0^{[q]}(a) + a\,\Delta_{\mathrm{SN}}\bigr) + c_2^{[q]}(a)R^2 + c_3^{[q]}(a)R^3 + c_4^{[q]}(a)R^4 + 2\sum_{k \in \mathcal{R}_{\mathrm{im}}} \operatorname{Re}\!\left(\left(\frac{\lambda_k}{1 - R\lambda_k}\right)^3\right).$$
2. **Zone I ($0 \le R \le \frac{1}{36\tau_{\mathrm{im}}}$):** For every $k \in \mathcal{R}_{\mathrm{im}}$, $0 < Rx_k \le R\tau_{\mathrm{im}} \le \frac{1}{36}$. By Lemma A2a and `(4.1b)` ($2\sum_{k \in \mathcal{R}_{\mathrm{im}}} y_k^2 \le a - \Delta_{\mathrm{SN}}$),
   $$2\sum_{k \in \mathcal{R}_{\mathrm{im}}} \operatorname{Re}\!\left(\left(\frac{\lambda_k}{1 - R\lambda_k}\right)^3\right) \;\ge\; -3\tau_{\mathrm{im}}\cdot\Bigl(2\sum_{k \in \mathcal{R}_{\mathrm{im}}} y_k^2\Bigr) \;\ge\; -3\tau_{\mathrm{im}}(a - \Delta_{\mathrm{SN}}) \;\ge\; -\bigl(c_0^{[q]}(a) + a\,\Delta_{\mathrm{SN}}\bigr),$$
   by hypothesis `(A3.1)`. Dropping $c_2^{[q]}R^2 + c_3^{[q]}R^3 + c_4^{[q]}R^4 \ge 0$ closes Zone I identically!
3. **Universal cubic cap $\tau_{\mathrm{im}} < \frac{13}{50}a$:** Combining `(A3.1)` with $\Delta_{\mathrm{SN}} \le a(1-2a) - 4\tau_{\mathrm{im}}^2$ from `(4.1d)` yields
   $$3\tau_{\mathrm{im}}\bigl(a - a(1-2a) + 4\tau_{\mathrm{im}}^2\bigr) \le c_0^{[q]}(a) + a\bigl(a(1-2a) - 4\tau_{\mathrm{im}}^2\bigr).$$
   Using the exact identity $c_0^{[4]}(a) + a^2(1-2a) \equiv 2a^3$ (and for $q=3$, $2a^3 - (c_0^{[3]}(a) + a^2(1-2a))$ has exact Bernstein coefficients $[0, 0, \frac{1}{4}] \ge 0$ on $[\frac{1}{3}, \frac{1}{2}]$), the RHS is $\le 2a^3 - 4a\tau_{\mathrm{im}}^2$. Setting $u := \tau_{\mathrm{im}}/a \ge 0$ and dividing by $2a^3$ gives
   $$6u^3 + 2u^2 + 3u \le 1.$$
   Since $6(\frac{13}{50})^3 + 2(\frac{13}{50})^2 + 3(\frac{13}{50}) = \frac{63791}{62500} > 1$, monotonicity forces **$\tau_{\mathrm{im}} < \frac{13}{50}a$** for all $\Delta_{\mathrm{SN}}$ and both $q \in \{3, 4\}$!
4. **Zone II ($\frac{1}{36\tau_{\mathrm{im}}} \le R \le R_*^{(q)}(a)$):** By Lemma A2b and `(A3.1)` (which cancels the leading $-3\tau_{\mathrm{im}}(a - \Delta_{\mathrm{SN}})$ against $c_0^{[q]}(a) + a\Delta_{\mathrm{SN}}$), the remaining residual to verify is
   $$R^2\Bigl(c_2^{[q]}(a) + c_3^{[q]}(a)R + c_4^{[q]}(a)R^2\Bigr) \;\ge\; 24\cdot\frac{3\tau_{\mathrm{im}}^3(a - \Delta_{\mathrm{SN}}) R^2}{(1 - R\tau_{\mathrm{im}})^5}.$$
   Cancel $R^2 > 0$. From `(4.1d)` and `(A3.1)` we bound the numerator cleanly in terms of $u_{\tau} := \frac{13}{50}$:
   $$3\tau_{\mathrm{im}}(a - \Delta_{\mathrm{SN}}) \le c_0^{[q]}(a) + a\Delta_{\mathrm{SN}} \le 2a^3 - 4a\tau_{\mathrm{im}}^2 \implies 24\cdot 3\tau_{\mathrm{im}}^3(a - \Delta_{\mathrm{SN}}) \le 24\bigl(2u_\tau^2 - 4u_\tau^4\bigr)a^5 =: K_{\mathrm{num}}\,a^5.$$
   On $R \in [R_{\min}, R_{\max}]$ with $R_{\min} := \frac{1}{36 u_\tau a} = \frac{25}{234 a}$ and $R_{\max} := \frac{u_{\mathrm{cap}}}{a}$ ($u_{\mathrm{cap}} = \frac{3}{5}$ for $q=3$, $\frac{2}{3}$ for $q=4$), linearize $c_4^{[q]}(a)R^2 \ge c_4^{[q]}(a)R_{\min} R$. The function
   $$\psi(R) := \Bigl(c_2^{[q]}(a) + \bigl(c_3^{[q]}(a) + c_4^{[q]}(a)R_{\min}\bigr)R\Bigr)(1 - R u_\tau a)^5$$
   is **log-concave** (hence unimodal!) on $[R_{\min}, R_{\max}]$ because both factors are positive linear powers. Therefore $\min_{R \in [R_{\min}, R_{\max}]} \psi(R) = \min\{\psi(R_{\min}), \psi(R_{\max})\}$. Clearing $a^2$, both endpoint inequalities $\psi(R_{\min}) - K_{\mathrm{num}}a^5 > 0$ and $\psi(R_{\max}) - K_{\mathrm{num}}a^5 > 0$ are exact degree-7 univariate polynomials in $a$ with strictly positive zero-subdivision Bernstein coefficients on $[lo, hi]$ (verified in exact `Fraction` arithmetic in `verify_slot8_resolvent_sinkhorn.py`):

| Regime | Interval $[lo, hi]$ | $u_{\mathrm{cap}}$ | $\min \mathrm{Bernstein}(P_1(R_{\min}))$ | $\min \mathrm{Bernstein}(P_2(R_{\max}))$ |
| :--- | :---: | :---: | :---: | :---: |
| **`q = 3` (`L09`)** | $[\frac{1}{3}, \frac{1}{2}]$ | $\frac{3}{5}$ | **`+9.8376e-04 > 0`** | **`+2.2819e-03 > 0`** |
| **`q = 4` (`L09-q4`)** | $[\frac{1}{4}, \frac{1}{3}]$ | $\frac{2}{3}$ | **`+1.2597e-04 > 0`** | **`+1.3763e-04 > 0`** |

This completes the unconditional proof of Theorem A3. $\square$

#### Corollary A3.1 (Spectrum-Free Non-Normality Closure) `[PROVED]`

Whenever $\Delta_{\mathrm{SN}} = \sigma^2 + \|N\|_F^2$ (or the commutator lower bound $\sigma^2 + (\sqrt{2a^2 + \|[G_P, K_P]\|_F/\sqrt{2}} - \sqrt{2}\,a)^2$ from `(4.2c)`) satisfies
$$\tfrac{1}{2}\sqrt{a(1 - 2a) - \Delta_{\mathrm{SN}}} \;\le\; \frac{c_0^{[q]}(a) + a\,\Delta_{\mathrm{SN}}}{3(a - \Delta_{\mathrm{SN}})},$$
then `(A3.1)` holds automatically by `(4.1d)` and `L09` holds for all $R \in [0, 1/a)$ **without computing any eigenvalues**. Numerically, this closes every equalized kernel with $\Delta_{\mathrm{SN}} \ge 0.081972$ ($73.8\%$ of $a(1-2a)$) at $(q=3, a=\frac{1}{3})$, $\Delta_{\mathrm{SN}} \ge 0.064891$ ($69.2\%$) at $(q=3, a=\frac{3}{8})$, $\Delta_{\mathrm{SN}} \ge 0.056667$ ($70.8\%$) at $(q=3, a=0.4)$, and $\Delta_{\mathrm{SN}} \ge 0.101041$ ($82.5\%$) at $(q=4, a=\frac{2}{7})$.

---

### A4. Binary RHP Census & Exact Spectrum-Only Obstruction `[OBSTRUCTED]`

Running `verify_slot8_resolvent_sinkhorn.py` across regular/circulant, prime saturated, twisted `D27`, `D21`, `D30` 144v, lexicographic blowups, and deterministic SA-searched binary $\mathrm{QFree}(3,4)$ kernels gives:

| Kernel | $q$ | $a$ | $\sigma^2$ | $\|N\|_F^2$ | $\tau_{\mathrm{im}}$ | `Thm 10.2` old $\tau$ | **Thm A3 new $\tau$** | Gain | $\min_R(2\operatorname{tr}(M_R^3) - \mathcal{B}_q''')$ |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `C4^1[hd]` | 3 | 0.3750 | 0.00000 | 0.00000 | 0.12500 | 0.02917 | 0.04861 | **1.67x** | `+0.00e+00` |
| `C7^{1,2}[0d]` | 4 | 0.2857 | 0.00000 | 0.00000 | 0.05728 | 0.00816 | 0.01361 | **1.67x** | `-1.59e-17` |
| `C7^{1,2}[hd]` | 3 | 0.3571 | 0.00000 | 0.00000 | 0.12871 | 0.02776 | 0.04626 | **1.67x** | `-6.16e-17` |
| `C13^{1..4}[hd]` | 3 | 0.3462 | 0.00000 | 0.00000 | 0.13227 | 0.02577 | 0.04295 | **1.67x** | `+5.23e-17` |
| `C15^{1,2,4,8}[0d]` | 4 | 0.2667 | 0.00000 | 0.00000 | 0.03333 | 0.00356 | 0.00593 | **1.67x** | `-2.22e-17` |
| `C19^{3,4,5,6,18}[0d]` | 4 | 0.2632 | 0.00000 | 0.00000 | 0.06600 | 0.00277 | 0.00462 | **1.67x** | `+4.67e-17` |
| `C5^1(QF4)[hd]` | 4 | 0.3000 | 0.00000 | 0.00000 | 0.16180 | 0.01200 | 0.02000 | **1.67x** | `+8.77e-03` |
| `C7_sep3_15v(D27)[0d]` | 4 | 0.2769 | 0.00282 | 0.01352 | 0.04685 | 0.00596 | 0.01635 | **2.74x** | `-1.88e-17` |
| `C7_r4_13v(D27)[hd]` | 3 | 0.3428 | 0.00261 | 0.00732 | 0.11440 | 0.02498 | 0.04629 | **1.85x** | `+4.56e-03` |
| `C10_5pair_28v(D27)[0d]` | 4 | 0.2820 | 0.00525 | 0.01240 | 0.07197 | 0.00723 | 0.01912 | **2.65x** | `+0.00e+00` |
| `C4[C4]_16v[hd]` | 3 | 0.3438 | 0.00000 | 0.00000 | 0.09375 | 0.02521 | 0.04202 | **1.67x** | `-1.08e-19` |
| `prime_1[0d]` | 4 | 0.2759 | 0.00197 | 0.01970 | 0.04104 | 0.00571 | 0.01816 | **3.18x** | `+1.91e-17` |
| `prime_2[0d]` | 4 | 0.2712 | 0.00485 | 0.01812 | 0.03388 | 0.00460 | 0.01673 | **3.64x** | `+2.07e-17` |
| `prime_2[hd]` | 3 | 0.3434 | 0.00495 | 0.01299 | 0.11264 | 0.02512 | 0.05049 | **2.01x** | `+6.87e-03` |
| `prime_4[0d]` | 4 | 0.2667 | 0.00474 | 0.02039 | 0.03373 | 0.00356 | 0.01579 | **4.44x** | `+4.44e-17` |
| `SAT14[hd]` | 3 | 0.3581 | 0.00008 | 0.00466 | 0.10808 | 0.02788 | 0.04869 | **1.75x** | `> 0` |
| `BLK_SAT24[hd]` | 3 | 0.3359 | 0.00022 | 0.00022 | 0.08586 | 0.02304 | 0.03859 | **1.67x** | `> 0` |
| `P7_flip1[0d]` | 3 | 0.4118 | 0.00407 | 0.00796 | 0.00000 | 0.02640 | 0.04945 | **1.87x** | `+1.83e-01` (**CLOSED**) |
| `T3[I_4][hd]` | 3 | 0.3750 | 0.00000 | 0.00000 | 0.00000 | 0.02917 | 0.04861 | **1.67x** | `+2.08e-01` (**NEWLY CLOSED**) |
| `D30_144v[0d]` | — | 0.2500 | 0.01189 | 0.02095 | 0.05209 | — | — | — | equalized at $a = \frac{1}{4}$ |
| `D21(1,4)_12v` / `D21_60v` | — | 0.2500 | 0.00000 | $\le 2\text{e-}5$ | $\le 1\text{e-}5$ | — | — | — | non-equalizable ($a = \frac{1}{4}$) |

*Verification precision:* Across all tested kernels, Split Schur `(4.1a)`–`(4.1b)` holds with max error `3.33e-16`, `[B, B*] = [G_P, K_P]` holds with max error `1.48e-16`, Perron commutator LB `(4.2c)` holds with min slack `+1.53e-16`, KDW `(4.2b)` holds with min gap `+1.52e-32`, and deterministic Track A SA on $n=11$ binary $\mathrm{QFree}(3)$ (`15` accepted moves, `max tau_im = 0.08724`) finds `0` `L09` violations. On `T3[I_4][hd]`, $\tau_{\mathrm{all}} = \frac{1}{24} = 0.04167 > 0.02917$, so it was open under `Thm 10.2(2)(c)` and is now closed BOTH by ignoring real RHP eigenvalues ($\tau_{\mathrm{im}} = 0$) and by the $5/3\times$ boost ($0.04167 \le 0.04861$).

#### Theorem A4 (Exact Spectrum-Only RHP Obstruction) `[OBSTRUCTED]`

No proof using ONLY the eigenvalue multiset $\{\lambda_k\}$ and the exact binary Schur constraints `(4.1a)`–`(4.1b)` (even with exact $\sum x_k = -a$ and $\Delta_{\mathrm{SN}} = 0$) can close `L09` at $R = 0$ on the binary $\mathrm{QFree}(3)$ RHP window $\tau_{\mathrm{im}} \le 0.138$:
1. **Explicit $4 \times 4$ Rational Witness at $a = \frac{3}{8}$:** The normal spectrum $\lambda_1 = \frac{3}{8}$, $\lambda_2 = -\frac{1}{8}$, $\lambda_{3,4} = \frac{1}{8} \pm i\frac{\sqrt{6}}{8}$ satisfies $\sum_{k=2}^4 x_k = -\frac{3}{8} = -a$, exact binary `(4.1a)` $\sum_{k=2}^4 x_k^2 = \frac{3}{64} = \frac{a(1-2a)}{2}$, exact binary `(4.1b)` $\sum_{k=2}^4 y_k^2 = \frac{3}{16} = \frac{a}{2}$, and $\tau_{\mathrm{im}} = \frac{1}{8} = 0.125$ (matching `C4^1[hd]`!), yet violates `L09` at $R = 0$ with
   $$2\sum_{k=1}^4 \lambda_k^3 = -\frac{1}{32} \;<\; 0 \;<\; \frac{1}{64} = (3a - 1)^2 = \mathcal{B}_3'''(0, \tfrac{3}{8}).$$
2. **Hard Spectrum-Only Ceiling:** By Cauchy–Schwarz on LHP eigenvalues ($\sum_{\mathrm{LHP}} (-x_k)^3 \ge S_x^2 / (a + 2\tau_{\mathrm{im}})$), ANY spectrum-only bound at $\Delta_{\mathrm{SN}} = 0$ fails above $\tau_{\mathrm{im}} = 0.06574$ at $a = \frac{1}{3}$ (`0.07582` even if the LHP cubic penalty is deleted!) and above $\tau_{\mathrm{im}} = 0.07743$ at $a = \frac{3}{8}$ (`0.08181` with zero LHP penalty). Meanwhile tight normal half-diag circulants $C_{3k+1}^{1..k,\mathrm{hd}}$ have $\Delta_{\mathrm{SN}} = 0$ and $\tau_{\mathrm{im}} \to \frac{\sqrt{3}}{4\pi} \approx 0.13783$, and non-normal twisted kernels like `BLK_SAT24[hd]` have $\Delta_{\mathrm{SN}} = 4.38 \times 10^{-4}$ while $\tau_{\mathrm{im}} = 0.08586$.

**Diagnosis:** While Theorem A3 gives a clean, Lean-ready $1.67\times$–$4.44\times$ upgrade and closes all high-non-normality kernels, closing unrestricted binary `L09` / `LiteralCH3` **cannot** proceed via eigenvalues + $\|N\|_F^2$ alone — it must couple the entrywise binary positivity of `R4e` (below) with the resolvent trace.

---

### A5. Four-Sector Binary Resolvent Separation (`R4e`) & Universal All-$R$ Orientation Signal (`R4f`) `[PROVED]`

#### Theorem A5 (`R4e` Four-Sector Binary Positivity & `R4f` Universal All-$R$ Orientation Congruence) `[PROVED]`

Let $A \in \{0, 1\}^{n \times n}$ be the zero-diagonal adjacency matrix of ANY $\mathrm{QFree}(3)$ digraph ($A_{ii} = 0$, $A \circ A^\top = 0$, $A \circ A^2 = 0$), with arbitrary positive weights $x \in \Delta_n$ (NO equalization required!), $\widetilde{M} = X^{1/2} A X^{1/2}$, and $\widetilde{M}_R = \widetilde{M}(I - R\widetilde{M})^{-1} = \sum_{m=1}^\infty R^{m-1}\widetilde{M}^m$ for $R \in [0, 1/\rho(\widetilde{M}))$. Partition $[n]^2$ into four disjoint sectors: $\mathcal{I} = \{(i,i)\}$, $\mathcal{A} = \{(i,j) : A_{ij} = 1\}$, $\mathcal{A}^\top = \{(i,j) : A_{ji} = 1\}$, and $\mathcal{G} = \{(i,j) : i \ne j,\, A_{ij} = A_{ji} = 0\}$.

1. **Four-Sector Positivity & Binary Separation `R4e` (Blueprint B `(4.3)`):** Writing $s_{\mathcal{S}}(R) := 2\sum_{(i,j)\in\mathcal{S}} (\widetilde{M}_R^2)_{ji}(\widetilde{M}_R)_{ij}$,
   $$2\operatorname{tr}(\widetilde{M}_R^3) = s_{\mathcal{I}}(R) + s_{\mathcal{A}}(R) + s_{\mathcal{A}^\top}(R) + s_{\mathcal{G}}(R), \qquad s_{\mathcal{I}}, s_{\mathcal{A}}, s_{\mathcal{A}^\top}, s_{\mathcal{G}} \ge 0, \tag{4.3a}$$
   $$s_{\mathcal{A}}(R) \;\ge\; 2\operatorname{tr}\bigl(\widetilde{M}\widetilde{M}_R^2\bigr) = 2\beta'(R), \tag{4.3b}$$
   $$s_{\mathcal{A}}(R) + s_{\mathcal{G}}(R) \;\ge\; 2\operatorname{tr}\bigl(\widetilde{M}\widetilde{M}_R^2\bigr) + 2R\operatorname{tr}\bigl(\widetilde{M}^2\widetilde{M}_R^2\bigr). \tag{4.3c}$$
   *(Notice `R4e` uses $\mathrm{QFree}(3)$ + binarity crucially: `(4.3b)` uses $(\widetilde{M}_R)_{ij} = \sqrt{x_i x_j}(1 + R^2(AXA^2)_{ij} + \dots) \ge \widetilde{M}_{ij}$ on $\mathcal{A}$, and `(4.3c)` uses that $(A^2)_{ij} > 0 \implies (i, j) \in \mathcal{A} \cup \mathcal{G}$ because $A$ has no loops, no 2-cycles, and no 3-cycles, so $\operatorname{supp}(\widetilde{M}^2) \subseteq \mathcal{A} \cup \mathcal{G}$!)*
2. **Universal All-$R$ Orientation Signal Congruence `R4f` (Generalizing §8 Thm 8.2(3) without Eulerianity):** For ANY real matrix $\widetilde{M}$ and any $R$ with $I - R\widetilde{M}$ invertible,
   $$\widetilde{M}_R - \widetilde{M}_R^\top \;=\; (I - R\widetilde{M})^{-1}\bigl(\widetilde{M} - \widetilde{M}^\top\bigr)(I - R\widetilde{M}^\top)^{-1}. \tag{4.4a}$$
   In particular, for every equalized zero-diagonal binary oriented kernel $(A, x)$ of density $a$, letting $B_R := B(I - RB)^{-1}$ on $v^\perp$ with Schur nilpotent part $N_R$,
   $$\sum_{k=2}^n \left(\operatorname{Im}\frac{\lambda_k}{1 - R\lambda_k}\right)^2 + \tfrac{1}{2}\|N_R\|_F^2 \;=\; \tfrac{1}{4}\|B_R - B_R^\top\|_F^2 \;\ge\; \frac{a - \sigma^2}{2\,\|I - RB\|_{\mathrm{op}}^4}. \tag{4.4b}$$

*Proof.*
1. Since $\widetilde{M} \ge 0$ entrywise, $\widetilde{M}_R = \sum_{m=1}^\infty R^{m-1}\widetilde{M}^m \ge \widetilde{M} + R\widetilde{M}^2 \ge 0$ entrywise and $\widetilde{M}_R^2 \ge 0$ entrywise, giving $s_{\mathcal{S}} \ge 0$ for every sector $\mathcal{S}$. On $\mathcal{A}$, $(\widetilde{M}_R)_{ij} \ge \widetilde{M}_{ij} = \sqrt{x_i x_j}$, and $\widetilde{M}_{ij} = 0$ off $\mathcal{A}$, yielding `(4.3b)`. Because $A$ is $\mathrm{QFree}(3)$, $(A^2)_{ii} = 0$ (no 2-cycles) and $(A^2)_{ij} A_{ji} = 0$ (no 3-cycles), so $\operatorname{supp}(\widetilde{M}^2) \subseteq \mathcal{A} \cup \mathcal{G}$; multiplying $(\widetilde{M}_R)_{ij} \ge \widetilde{M}_{ij} + R(\widetilde{M}^2)_{ij}$ by $2(\widetilde{M}_R^2)_{ji} \ge 0$ and summing over $\mathcal{A} \cup \mathcal{G}$ yields `(4.3c)`.
2. Write $\widetilde{M}_R = \frac{1}{R}\bigl((I - R\widetilde{M})^{-1} - I\bigr)$ (or multiply directly on the left by $I - R\widetilde{M}$ and on the right by $I - R\widetilde{M}^\top$):
   $$(I - R\widetilde{M})(\widetilde{M}_R - \widetilde{M}_R^\top)(I - R\widetilde{M}^\top) = \widetilde{M}(I - R\widetilde{M}^\top) - (I - R\widetilde{M})\widetilde{M}^\top = \widetilde{M} - \widetilde{M}^\top.$$
   Inverting $(I - R\widetilde{M})$ and $(I - R\widetilde{M}^\top)$ yields `(4.4a)` identically. Restricting to $v^\perp$ gives $B_R - B_R^\top = (I - RB)^{-1}(B - B^\top)(I - RB^\top)^{-1}$. Since $\|XYZ\|_F \ge \|Y\|_F / (\|X^{-1}\|_{\mathrm{op}}\|Z^{-1}\|_{\mathrm{op}})$, applying the imaginary Schur identity `(4.1b)` to $B_R$ and using $\frac{1}{4}\|B - B^\top\|_F^2 = \|K_P\|_F^2 = \frac{a - \sigma^2}{2}$ gives `(4.4b)`. $\square$

**Strict Separation from Fractional/Pauli `D13`/`D16` Killers (Verified in `verify_slot8_resolvent_sinkhorn.py`):**
- Passes on **6/6** binary $\mathrm{QFree}(3)$ digraphs (`C7^{1,2}`, `C10^{1,2,3}`, `C15^{1,2,4,8}`, `D21(1,4)`, `C7_sep3`, `prime_2`) with error $< 10^{-12}$.
- **Strictly rejects** fractional scaled `0.9 C_7^{1,2}` (at $R = 0.05$, $s_{\mathcal{A}} - 2\operatorname{tr}(\widetilde{A}_{\mathrm{bin}}\widetilde{M}_R^2) = -0.00017 < 0$ because $0.9 < 1$ breaks binary saturation!).
- **Strictly rejects** half-diagonal `C_4^{hd}` (at $R = 0.3/a$, $s_{\mathcal{A}} - 2\operatorname{tr}(\widetilde{M}\widetilde{M}_R^2) = -0.01214 < 0$ because diagonal mass lies on $\mathcal{I}$).
- **Strictly rejects** `D13` $24 \times 24$ Pauli $K_4 \square K_3$ (`0.5 tr(M^3) = -5/1152` exact, and $M_R$ has **48 strictly negative entries**, destroying entrywise positivity outright!).

---

## Part II (Track B): Entropic Sinkhorn–Schrödinger $n\log n$ Metric Scaling & $\pi$-Weighted Repair

### B1. Weighted Sinkhorn–Schrödinger Foundations `(M.1)`–`(M.4)` & Thermodynamic Conservation `[PROVED]`

Let $D = (V, A)$ be a strongly connected $\mathrm{QFree}(q)$ digraph ($q \ge 2$) on $n = |V|$ vertices with shortest-path distance matrix $d_D(i, j) \in \mathbb{Z}_{\ge 0}$, so $d_D(i, i) = 0$ and $d_D(i, j) + d_D(j, i) \ge q + 1$ for all $i \ne j$. Fix any strictly positive target marginal $x \in \Delta_n$ ($x_i > 0$, $\sum_i x_i = 1$; the unweighted Blueprint B case corresponds to rescaling by $n$ at $x = \frac{1}{n}\mathbf{1}$). For every inverse temperature $\beta \ge 0$, define the strictly positive Gibbs kernel $K_{ij}(\beta) := e^{-\beta d_D(i, j)}$.

#### Theorem B1 (Weighted Sinkhorn–Schrödinger Existence, `(M.1)`–`(M.4)`, & Primal–Dual Principle) `[PROVED]`

For every $\beta \ge 0$ and $x \in \Delta_n$ ($x > 0$):
1. **Unique Symmetric-Tilt Factorization `(M.1)`:** There exists a unique matrix $S(\beta; x) \in \mathbb{R}_{>0}^{n \times n}$ with $S\mathbf{1} = S^\top\mathbf{1} = x$ of the form
   $$S_{ij}(\beta; x) = p_i(\beta)\,p_j(\beta)\,\frac{r_i(\beta)}{r_j(\beta)}\,e^{-\beta d_D(i, j)}, \qquad p_i(\beta) > 0,\quad r_i(\beta) > 0,\quad \prod_{i=1}^n r_i(\beta) = 1.$$
   In particular, $S_{ii}(\beta; x) = p_i(\beta)^2 \in (0, x_i]$.
2. **Multiplicative Girth Repulsion `(M.2)`:** For all $i \ne j$, the tilt factors $r_i/r_j$ cancel identically:
   $$S_{ij}(\beta; x)\,S_{ji}(\beta; x) \;=\; S_{ii}(\beta; x)\,S_{jj}(\beta; x)\,e^{-\beta(d_D(i,j) + d_D(j,i))} \;\le\; S_{ii}(\beta; x)\,S_{jj}(\beta; x)\,e^{-(q+1)\beta}.$$
3. **Exact Primal–Dual Entropic Variational Principle (Strict Generalization of `(M.4)`):** Define the **weighted Sinkhorn free energy**
   $$\Phi_{\mathrm{Sink}}(D, x; \beta) \;:=\; -\sum_{i=1}^n x_i \log\frac{S_{ii}(\beta; x)}{x_i} \;=\; -\sum_{i=1}^n x_i \log\frac{p_i(\beta)^2}{x_i}.$$
   For **EVERY** row-stochastic Markov kernel $Q \in \mathbb{R}_{\ge 0}^{n \times n}$ with stationary law $x^\top Q = x^\top$, writing $P_Q := \operatorname{diag}(x)Q$,
   $$\Phi_{\mathrm{Sink}}(D, x; \beta) \;=\; \sum_{i=1}^n x_i H(Q_{i,\cdot}) - \beta\sum_{i,j=1}^n x_i Q_{ij}\,d_D(i, j) + D_{\mathrm{KL}}\bigl(P_Q \,\|\, S(\beta; x)\bigr), \tag{B1.1}$$
   where $H(Q_{i,\cdot}) = -\sum_j Q_{ij}\log Q_{ij}$ and $D_{\mathrm{KL}}(P_Q \| S) = \sum_{i,j} x_i Q_{ij} \log\frac{x_i Q_{ij}}{S_{ij}} \ge 0$, with equality iff $Q_{ij} = S_{ij}(\beta; x)/x_i$. In particular,
   $$\Phi_{\mathrm{Sink}}(D, x; \beta) \;=\; \max_{\substack{Q\text{ row-stoch.}\\ x^\top Q = x^\top}}\left[\sum_{i=1}^n x_i H(Q_{i,\cdot}) - \beta\sum_{i,j=1}^n x_i Q_{ij}\,d_D(i, j)\right]. \tag{B1.2}$$
   *(At uniform $x$, substituting any $Q$ with $x^\top Q = x^\top$ — in particular the geometric resolvent kernel $Q_u^{(0)} = (1-u)(I-uP)^{-1}$ with $x = \pi$ — yields Blueprint B Eq. `(M.4)` with exact KL remainder and zero gauge residue!)*
4. **Universal Thermodynamic Conservation Law `(M.3)`:** $\beta \mapsto \Phi_{\mathrm{Sink}}(D, x; \beta)$ is real-analytic, strictly decreasing, and convex on $[0, \infty)$ with $\Phi_{\mathrm{Sink}}(D, x; 0) = H(x) = -\sum_i x_i \log x_i$, $\lim_{\beta\to\infty}\Phi_{\mathrm{Sink}}(D, x; \beta) = 0$, derivative
   $$-\Phi'_{\mathrm{Sink}}(D, x; \beta) \;=\; \sum_{i,j=1}^n S_{ij}(\beta; x)\,d_D(i, j), \tag{B1.3}$$
   and exact universal conservation integral (unweighted: $\int_0^\infty \sum_{i,j} S_{ij}^{\mathrm{unw}} d_D\,d\beta = n\log n$):
   $$\int_0^\infty \left(\sum_{i,j=1}^n S_{ij}(\beta; x)\,d_D(i, j)\right) d\beta \;=\; H(x). \tag{B1.4}$$

*Proof.*
1. Since $K_{ij}(\beta) > 0$ for all $i,j$, Sinkhorn's theorem (convex minimization of $F_\beta(u, v) = \sum_{i,j} e^{u_i + v_j - \beta d_D(i,j)} - \sum_i x_i(u_i + v_i)$ modulo $(u, v) \mapsto (u + c\mathbf{1}, v - c\mathbf{1})$) gives unique $(u, v)$ normalized by $\sum_i(u_i - v_i) = 0$. Setting $p_i = e^{(u_i+v_i)/2}$ and $r_i = e^{(u_i-v_i)/2}$ gives `(M.1)`.
2. Immediate from $S_{ij}S_{ji} = p_i^2 p_j^2 e^{-\beta(d_D(i,j) + d_D(j,i))}$ and $\mathrm{QFree}(q) \implies d_D(i,j) + d_D(j,i) \ge q + 1$.
3. Expand $D_{\mathrm{KL}}(P_Q \| S)$ using $\log S_{ij} = \log p_i + \log p_j + \log r_i - \log r_j - \beta d_D(i, j)$ and $P_Q\mathbf{1} = P_Q^\top\mathbf{1} = x$:
   $$\sum_{i,j} x_i Q_{ij}(\log r_i - \log r_j) = \sum_i x_i \log r_i - \sum_j x_j \log r_j = 0 \qquad \text{(exact gauge cancellation!)},$$
   $$\sum_{i,j} x_i Q_{ij}(\log p_i + \log p_j) = 2\sum_i x_i \log p_i = \sum_i x_i \log S_{ii}.$$
   Hence $D_{\mathrm{KL}}(P_Q \| S) = \sum_i x_i \log x_i - \sum_i x_i H(Q_{i,\cdot}) - \sum_i x_i \log S_{ii} + \beta\sum_{i,j} x_i Q_{ij} d_D(i, j)$, which rearranges identically to `(B1.1)`. Nonnegativity of $D_{\mathrm{KL}}$ gives `(B1.2)`.
4. Convexity of $\Phi_{\mathrm{Sink}}$ in $\beta$ follows directly from `(B1.2)` (supremum of affine functions of $\beta$). At the dual minimizer $(u(\beta), v(\beta))$ of $F_\beta$, $\sum_{i,j} S_{ij} = 1$ and $\sum_i x_i(u_i + v_i) = \sum_i x_i \log S_{ii}$, so $F_\beta(u(\beta), v(\beta)) = 1 - \sum_i x_i \log S_{ii} = 1 - H(x) + \Phi_{\mathrm{Sink}}(D, x; \beta)$. Differentiating and using $\nabla_{u,v} F_\beta(u(\beta), v(\beta)) = 0$ (envelope theorem) yields $\Phi'_{\mathrm{Sink}}(D, x; \beta) = \frac{\partial F_\beta}{\partial \beta} = -\sum_{i,j} S_{ij}(\beta; x) d_D(i, j)$. At $\beta = 0$, $S_{ij}(0; x) = x_i x_j \implies S_{ii}(0; x) = x_i^2 \implies \Phi_{\mathrm{Sink}}(D, x; 0) = H(x)$. As $\beta \to \infty$, $Q = I$ in `(B1.2)` gives $\Phi_{\mathrm{Sink}} \ge 0$, while $S_{ii} \to x_i$ gives $\Phi_{\mathrm{Sink}} \to 0$. Integrating `(B1.3)` over $[0, \infty)$ gives `(B1.4)`. $\square$

---

### B2. Exact Small-$\beta$, Large-$\beta$ Osborne, Eulerian $O(u^2)$, and Non-Eulerian $d$-Out-Regular $O(u^2)$ SNC Laws `[PROVED]`

#### Theorem B2 (Small-$\beta$ & Large-$\beta$ Exact Asymptotics) `[PROVED]`

Let $D$ be strongly connected $\mathrm{QFree}(q)$ and $x \in \Delta_n$ ($x > 0$), with $u := e^{-\beta}$.
1. **Small-$\beta$ Girth Floor:**
   $$-\Phi'_{\mathrm{Sink}}(D, x; 0) = \sum_{i,j=1}^n x_i x_j d_D(i, j) = \tfrac{1}{2}\sum_{i \ne j} x_i x_j\bigl(d_D(i,j) + d_D(j,i)\bigr) \;\ge\; \frac{q + 1}{2}\bigl(1 - \|x\|_2^2\bigr).$$
2. **Large-$\beta$ Weighted Osborne Limit:** As $\beta \to \infty$ ($u \downarrow 0$), $r(\beta; x) \to r^{\mathrm{Osb}}(x)$ uniquely minimizing the strictly convex Osborne energy $\Psi_{\mathrm{Osb}}(\theta; x) := \sum_{(i,j)\in A} \sqrt{x_i x_j}\,e^{\theta_i - \theta_j}$ (normalized by $\sum_i \theta_i = 0$), and
   $$\Phi_{\mathrm{Sink}}(D, x; \beta) \;=\; c_1^{\mathrm{Osb}}(D, x)\,u + O(u^2), \qquad c_1^{\mathrm{Osb}}(D, x) := \min_{\theta \in \mathbb{R}^n} \sum_{(i,j)\in A} \sqrt{x_i x_j}\,e^{\theta_i - \theta_j}. \tag{B2.1}$$
3. **Exact Eulerian $O(u^2)$ Curvature Law (Unweighted, $x = \frac{1}{n}\mathbf{1}$):** If $D$ is **Eulerian** ($d_i^+ = d_i^- = d_i$ for all $i$), then $r^{\mathrm{Osb}} = \mathbf{1}$ and
   $$\Phi_{\mathrm{Sink}}(D; \beta) \;=\; \overline{d}\,u + \left(\frac{|N_2(D)|}{n} - \frac{1}{2n}\sum_{i=1}^n d_i^2\right) u^2 + O(u^3), \tag{B2.2}$$
   where $|N_2(D)| = |\{(i, j) : d_D(i, j) = 2\}|$. On any **$d$-regular** $\mathrm{QFree}(q)$ digraph, subtracting $B_{q,d}(\beta) = \log(1 + d\sum_{m=1}^q u^m) = d u + (d - \frac{d^2}{2})u^2 + O(u^3)$ gives
   $$\Phi_{\mathrm{Sink}}(D; \beta) - B_{q, d}(\beta) \;=\; \left(\frac{|N_2(D)|}{n} - d\right) u^2 + O(u^3). \tag{B2.3}$$
4. **Exact Non-Eulerian $d$-Out-Regular $\pi$-Weighted $O(u^2)$ SNC Law:** Let $D$ be ANY strongly connected **$d$-out-regular** digraph (arbitrarily non-Eulerian!) and let $\pi$ be the stationary law of its simple random walk ($\pi^\top A = d\pi^\top$). Then the weighted Osborne minimizer has the **exact closed form** $r_i^{\mathrm{Osb}}(\pi) = c\sqrt{\pi_i}$, giving $c_1^{\mathrm{Osb}}(D, \pi) = d$ identically, AND
   $$\Phi_{\mathrm{Sink}}(D, \pi; \beta) - B_{q, d}(\beta) \;=\; \left(\sum_{i=1}^n \pi_i |N_2^+(i)| - d\right) e^{-2\beta} + O(e^{-3\beta}). \tag{B2.4}$$

*Proof.*
1. Symmetrize $(i, j) \leftrightarrow (j, i)$ and apply $d_D(i, j) + d_D(j, i) \ge q + 1$ for $i \ne j$.
2. Expand $p_i(u) = \sqrt{x_i}(1 + \alpha_i u + O(u^2))$ and $r_i(u) = e^{\theta_i^*}(1 + O(u))$ in $S\mathbf{1} = S^\top\mathbf{1} = x$ at order $u$: $2 x_i \alpha_i + \sum_{j: i\to j} \sqrt{x_i x_j} e^{\theta_i^* - \theta_j^*} = 0$ and $2 x_i \alpha_i + \sum_{j: j\to i} \sqrt{x_j x_i} e^{\theta_j^* - \theta_i^*} = 0$, which is precisely $\nabla \Psi_{\mathrm{Osb}}(\theta^*; x) = 0$. Summing $-2 x_i \alpha_i$ over $i$ gives $\Phi_{\mathrm{Sink}}(D, x; \beta) = \Psi_{\mathrm{Osb}}(\theta^*; x) u + O(u^2)$.
3. For unweighted Eulerian $D$, $\theta^* = 0$ and $\alpha_i = -\frac{d_i}{2}$. Expand $p_i = 1 - \frac{d_i}{2} u + \gamma_i u^2 + O(u^3)$ and $r_i = 1 + \eta_i u + O(u^2)$. At $O(u^2)$, row sum $i$ reads
   $$2\gamma_i + \tfrac{d_i^2}{4} + \sum_{j: i\to j}\bigl(-\tfrac{d_i}{2} - \tfrac{d_j}{2} + \eta_i - \eta_j\bigr) + |N_2^+(i)| = 0.$$
   Summing over $i = 1, \dots, n$, Eulerianity ($d_i^+ = d_i^- = d_i$) causes $\sum_{i\to j}(\eta_i - \eta_j) = \sum_i(d_i^+ - d_i^-)\eta_i = 0$ to cancel identically, and $\sum_{i\to j} d_j = \sum_j d_j^- d_j = \sum_j d_j^2$, leaving $\sum_i (2\gamma_i + \frac{d_i^2}{4}) = \sum_i d_i^2 - |N_2(D)|$. Since $-\log S_{ii} = -\log(1 - d_i u + (2\gamma_i + \frac{d_i^2}{4})u^2 + O(u^3)) = d_i u + (\frac{d_i^2}{2} - (2\gamma_i + \frac{d_i^2}{4}))u^2 + O(u^3)$, averaging over $i$ gives `(B2.2)` and `(B2.3)`.
4. For $d$-out-regular $D$ at $x = \pi$, substitute $r_i^* = \sqrt{\pi_i}$ into $W^*_{ij} := \sqrt{\pi_i\pi_j}\frac{r_i^*}{r_j^*}A_{ij} = \pi_i A_{ij}$: row sum $i$ is $\sum_j \pi_i A_{ij} = d\pi_i$ and column sum $j$ is $\sum_i \pi_i A_{ij} = (\pi^\top A)_j = d\pi_j$, so $r^* = \sqrt{\pi}$ satisfies $\nabla\Psi_{\mathrm{Osb}}(\theta^*; \pi) = 0$ identically, giving $c_1^{\mathrm{Osb}}(D, \pi) = \sum_{i,j} \pi_i A_{ij} = d$. Now expand $p_i(u) = \sqrt{\pi_i}(1 - \frac{d}{2}u + \gamma_i u^2 + O(u^3))$ and $r_i(u) = \sqrt{\pi_i}(1 + \eta_i u + O(u^2))$. For $d_D(i, j) = 2$, $S_{ij} = \sqrt{\pi_i\pi_j}\frac{\sqrt{\pi_i}}{\sqrt{\pi_j}}u^2 + O(u^3) = \pi_i u^2 + O(u^3)$ (exact cancellation of $\sqrt{\pi_j}$!). Summing row sums at $O(u^2)$ over $i$, stationarity $\pi^\top A = d\pi^\top$ again kills $\sum_{i\to j}\pi_i(\eta_i - \eta_j) = \sum_i d\pi_i\eta_i - \sum_j (\pi^\top A)_j\eta_j = 0$ identically! Hence $\sum_i \pi_i(2\gamma_i + \frac{d^2}{4}) - d^2 + \sum_i \pi_i |N_2^+(i)| = 0$, giving $c_2(D, \pi) = \frac{d^2}{2} - \sum_i \pi_i(2\gamma_i + \frac{d^2}{4}) = \sum_i \pi_i |N_2^+(i)| - \frac{d^2}{2}$. Subtracting $d - \frac{d^2}{2}$ from $B_{q,d}(\beta)$ yields `(B2.4)`. $\square$

*Verification precision (`verify_slot8_resolvent_sinkhorn.py`):* `(M.1)`–`(M.4)` and both unweighted ($n\log n$) and $\pi$-weighted ($H(\pi)$) thermodynamic integrals pass to `1e-13`–`1e-16` on `C7^{1,2}`, `D21(1,4)`, `prime_0`, `C9^{1,2}`; Eulerian `(B2.2)` on `Eul D21(2,7)` matches `pred = -27.50000` vs `emp(b=13) = -27.49967`; non-Eulerian $d$-out-regular `(B2.4)` on `C7+clone_8v` matches `r_Osb = sqrt(pi)` to `1e-11` and `E_pi[|N_2^+|] - d = +0.285714` vs `emp(b=12) = +0.285712`.

---

### B3. Three Exact Refutations of Unweighted Moonshot Majorization `[DISPROVED]`

Let $B_{q, d}(\beta) := \log\bigl(1 + d\sum_{m=1}^q e^{-m\beta}\bigr)$ be the tight-circulant benchmark from Blueprint B §3. Ruthless kill-testing disproves **all three** unweighted pointwise/rate/average-degree conjectures:

1. **Kill B1 (`[DISPROVED]` — Universal Non-Eulerian Large-$\beta$ Refutation):** Let $D$ be ANY strongly connected, $d$-out-regular, **non-Eulerian** $\mathrm{QFree}(q)$ digraph. At $\theta = 0$, the gradient of the unweighted Osborne objective is $\nabla \Psi_{\mathrm{Osb}}(0)_i = d_i^+ - d_i^- = d - d_i^- \not\equiv 0$, so by strict convexity
   $$\frac{1}{n}c_1^{\mathrm{Osb}}(D) = \frac{1}{n}\min_\theta \Psi_{\mathrm{Osb}}(\theta) \;<\; \frac{1}{n}\Psi_{\mathrm{Osb}}(0) = d.$$
   By Theorem B2(2), BOTH $\Phi_{\mathrm{Sink}}(D; \beta) < B_{q, d}(\beta)$ AND $-\Phi'_{\mathrm{Sink}}(D; \beta) < -B'_{q, d}(\beta)$ for all sufficiently large $\beta$!
   - **Minimal Witness ($q = 3, n = 8, d = 2$):** `C7+clone_8v` (clone vertex $0$ of $C_7^{1,2}$ and redirect arc $5 \to 0$ to $5 \to 7$): `osb_avg = 1.94562 < 2`, $\Phi(2) - B_{3,2}(2) = \mathbf{-0.001729}$, Rate$(4) - (-B'_{3,2}(4)) = \mathbf{-0.000774}$.
   - **Minimal Witness ($q = 4, n = 10, d = 2$):** `C9+clone_10v`: `osb_avg = 1.95482 < 2`, $\Phi(2) - B_{4,2}(2) = \mathbf{-0.001783}$, Rate$(4) - (-B'_{4,2}(4)) = \mathbf{-0.000656}$.
2. **Kill B2 (`[DISPROVED]` — Eulerian Pointwise Rate Refutation):** Even restricting to **Eulerian** $\mathrm{QFree}(q)$ digraphs ($\delta^+ = d$), pointwise rate dominance $-\Phi'_{\mathrm{Sink}}(D; \beta) \ge -B'_{q, d}(\beta)$ FAILS!
   - **Witness:** `Eul D21(2, 13)` ($n = 52$, Eulerian $[1,2,1]^{13}$-blowup of $D_{21}(2,13)$, $\mathrm{QFree}(6)$, $\delta^+ = 8$, $\overline{d^+} = 8.5$): at $\beta = 0.7$, $-\Phi'_{\mathrm{Sink}}(0.7) - (-B'_{6, 8}(0.7)) = \mathbf{-0.004126 < 0}$ (even though $\Phi_{\mathrm{Sink}} > B_{6,8}$ everywhere).
3. **Kill B3 (`[DISPROVED]` — Eulerian Average-Degree $\Phi$ Refutation):** Replacing $\delta^+$ by $\overline{d^+}$ fails even for Eulerian $\mathrm{QFree}(5)$ digraphs!
   - **Witness:** `Eul D21(2, 11)` ($n = 44$, Eulerian $\mathrm{QFree}(5)$, $\overline{d^+} = 8.5$): at $\beta = 0.7$, $\Phi_{\mathrm{Sink}}(0.7) - B_{5, 8.5}(0.7) = \mathbf{-0.002939 < 0}$ (explaining `(B2.2)`'s variance penalty $-\frac{1}{2n}\sum d_i^2 = -\frac{\overline{d}^2 + \mathrm{Var}(d)}{2}$!).

---

### B4. Proved Positive Theorems: Abelian Cayley All-$\beta$ Closure & $\pi$-Weighted Sinkhorn Repair `[PROVED]`

#### Theorem B4 (All-$\beta$ Sinkhorn Majorization for ALL Finite Abelian Cayley $\mathrm{QFree}(q)$ Digraphs) `[PROVED]`

Let $G$ be ANY finite Abelian group and $S \subseteq G \setminus \{0\}$ with $|S| = d \ge 1$ such that the Cayley digraph $D = \mathrm{Cay}(G, S)$ is strongly connected and $\mathrm{QFree}(q)$ ($q \ge 2$). Then:
1. For every $m \ge 0$, the $m$-step out-ball $B_m^+(0) := \{g \in G : d_D(0, g) \le m\} = \bigcup_{k=0}^m kS$ satisfies
   $$|B_m^+(0)| \;\ge\; \min(m, q)\,d + 1.$$
2. Consequently, for **ALL** $\beta \ge 0$,
   $$\Phi_{\mathrm{Sink}}(D; \beta) \;=\; \log\left(\sum_{g \in G} e^{-\beta d_D(0, g)}\right) \;\ge\; B_{q, d}(\beta) \;=\; \log\left(1 + d\sum_{m=1}^q e^{-m\beta}\right).$$

*Proof (8-Line Kneser Sumset Induction + Abel Summation).*
1. **Out-Ball Growth via $m$-Fold Kneser:** Set $A := \{0\} \cup S$ ($|A| = d + 1$), so $B_m^+(0) = mA$. We prove simultaneously by strong induction on $|G|$ that for every finite Abelian group $G$ and $S \subseteq G \setminus \{0\}$ ($|S| = d \ge 0$) with $\mathrm{Cay}(G, S) \in \mathrm{QFree}(q)$: (i) $|mA| \ge md + 1$ for all $0 \le m \le q$, and (ii) $|G| \ge qd + 1$.
   - The base $d = 0$ is trivial ($|mA| = 1 \le |G|$). Assume $d \ge 1$.
   - For any $1 \le m \le q - 1$, let $H := \operatorname{Stab}(mA) \le G$. Because $0 \in mA$, we have $H \subseteq mA$. Because $\mathrm{Cay}(G, S)$ is $\mathrm{QFree}(q)$, $mA \cap (-S) = \emptyset$ (otherwise $-s \in mA$ yields $0 = s + (-s) \in S + mA$, a directed cycle of length $\in [1, m + 1] \subseteq [1, q]$). Thus $H \cap (-S) = \emptyset$, and since $H = -H$, **$H \cap S = \emptyset$**. Writing $t := |A + H|/|H|$, the $d$ elements of $S$ lie entirely in the $t - 1$ non-trivial cosets of $H$, so $d \le (t - 1)|H|$. By the $m$-fold Kneser Addition Theorem,
     $$|mA| \;\ge\; m|A + H| - (m - 1)|H| \;=\; m(t - 1)|H| + |H| \;\ge\; md + |H| \;\ge\; md + 1.$$
   - In particular, $(q - 1)A$ and $-S$ are disjoint subsets of $G$, giving $|G| \ge |(q - 1)A| + |-S| \ge ((q - 1)d + 1) + d = qd + 1$, proving (ii).
   - For $m = q$, let $H_q := \operatorname{Stab}(qA) \le G$ and $t_q := |A + H_q|/|H_q|$. If $H_q = G$, then $|qA| = |G| \ge qd + 1$. Otherwise $H_q \subsetneq G$, so by the induction hypothesis applied to $S_H := S \cap H_q$ on the strictly smaller group $H_q$ ($\mathrm{Cay}(H_q, S_H) \in \mathrm{QFree}(q)$), $|H_q| \ge q|S_H| + 1$. Meanwhile $|S \setminus H_q| \le (t_q - 1)|H_q|$, so $q$-fold Kneser yields
     $$|qA| \;\ge\; q(t_q - 1)|H_q| + |H_q| \;\ge\; q\bigl(d - |S_H|\bigr) + \bigl(q|S_H| + 1\bigr) \;=\; qd + 1.$$
   - For $m > q$, $|mA| \ge |qA| \ge qd + 1 = \min(m, q)d + 1$.
2. **Abel Summation to All-$\beta$ Sinkhorn Majorization:** Because $D = \mathrm{Cay}(G, S)$ is vertex-transitive, Sinkhorn uniqueness forces $p_i(\beta) = p(\beta)$ and $r_i(\beta) = 1$ for all $i \in G$, so $S_{ii}(\beta) = \bigl(\sum_{g \in G} e^{-\beta d_D(0, g)}\bigr)^{-1}$ and $\Phi_{\mathrm{Sink}}(D; \beta) = \log\sum_{g \in G} e^{-\beta d_D(0, g)}$. Setting $N_m := |\{g \in G : d_D(0, g) = m\}| = |B_m^+(0)| - |B_{m-1}^+(0)|$ and $u := e^{-\beta} \in (0, 1]$, summation by parts gives
   $$e^{\Phi_{\mathrm{Sink}}(D; \beta)} - e^{B_{q, d}(\beta)} \;=\; \sum_{m=0}^\infty \bigl(N_m - d\mathbf{1}_{1 \le m \le q} - \mathbf{1}_{m=0}\bigr)u^m \;=\; (1 - u)\sum_{m=1}^\infty \Bigl(|B_m^+(0)| - \bigl(\min(m, q)d + 1\bigr)\Bigr)u^m \;\ge\; 0,$$
   since $1 - u \ge 0$ and every bracketed term is $\ge 0$ by Step 1. Taking $\log$ gives $\Phi_{\mathrm{Sink}}(D; \beta) \ge B_{q, d}(\beta)$ for ALL $\beta \ge 0$. $\square$

*(This proof is completely elementary, completely Lean-ready, and proves $|B_m^+(0)| \ge \min(m, q)d + 1$ for every $m$ — not just $m = q$! Verified on `3,408/3,408` Abelian circulants for $q = 3, 4, 5$, `0` violations.)*

---

#### Theorem B5 (The $\pi$-Weighted Sinkhorn Repair — Four Unconditional Theorems) `[PROVED]`

To cure Kills B1–B3 on arbitrary irregular, non-Eulerian strongly connected $\mathrm{QFree}(q)$ digraphs $D = (V, A)$ with $\delta^+(D) \ge d$, take the canonical target marginal to be the **stationary distribution $\pi$ of the simple random walk** $P_{ij} := A_{ij}/d^+(i)$ ($\pi^\top P = \pi^\top$), and define the **stationary geometric mean out-degree**
$$d_{\mathrm{geom}}(\pi) \;:=\; \exp\!\left(\sum_{i=1}^n \pi_i \log d^+(i)\right) \;\ge\; \delta^+(D) \;\ge\; d.$$

1. **Universal 1-Step Floor & Osborne–Entropy Inequality (Cures Kill B1):** For EVERY strongly connected digraph $D$ and EVERY $\beta \ge 0$,
   $$\Phi_{\mathrm{Sink}}(D, \pi; \beta) \;\ge\; \log\bigl(1 + d_{\mathrm{geom}}(\pi)\,e^{-\beta}\bigr) \;\ge\; \log\bigl(1 + d\,e^{-\beta}\bigr), \tag{B5.1}$$
   $$c_1^{\mathrm{Osb}}(D, \pi) \;\ge\; d_{\mathrm{geom}}(\pi) \;\ge\; \delta^+(D) \;\ge\; d, \tag{B5.2}$$
   with **exact equality** $c_1^{\mathrm{Osb}}(D, \pi) = d$ on every $d$-out-regular digraph (Theorem B2(4)).
2. **Unconditional $q = 2$ Rényi-2 Stationary Entropy Theorem (3-Line Proof):** For EVERY strongly connected oriented graph ($q = 2$, $\delta^+(D) \ge d$),
   $$\Phi_{\mathrm{Sink}}(D, \pi; 0) \;=\; H(\pi) \;\ge\; H_2(\pi) := -\log\|\pi\|_2^2 \;\ge\; \log(2d + 1). \tag{B5.3}$$
3. **Unconditional All-$\beta$ Closure of ALL Strongly Connected Diameter-2 Oriented Digraphs (Including ALL Irregular Tournaments!):** For EVERY strongly connected oriented graph of diameter $2$ (and in particular EVERY strongly connected tournament of arbitrary irregularity!), for **ALL** $\beta \ge 0$,
   $$\Phi_{\mathrm{Sink}}(D, \pi; \beta) \;\ge\; B_{2, d_{\mathrm{geom}}(\pi)}(\beta) \;\ge\; B_{2, d}(\beta). \tag{B5.4}$$
   More generally, if every arc $(i, j) \in A$ lies on a directed $(q+1)$-cycle (so $d_D(j, i) = q$ whenever $i \to j$), then $\Phi_{\mathrm{Sink}}(D, \pi; \beta) \ge \log\bigl(1 + d_{\mathrm{geom}}(\pi)(e^{-\beta} + e^{-q\beta})\bigr)$ for all $\beta \ge 0$.
4. **All-$q$ Markov–Sinkhorn Shortcut-Ambiguity Master Formula & Shortcut-Free Closure (Unifying Blueprint B Pillar 2 `(2.2)` & Moonshot `(M.1)`–`(M.4)`):** Let $(X_0, X_1, \dots, X_q)$ be the stationary Markov chain with $X_0 \sim \pi$ and kernel $P$, and let $T \in \{0, 1, \dots, q\}$ be an independent random stopping time with $\mathbb{P}(T = 0) = c_0 := 1/Z$, $\mathbb{P}(T = m) = c_m := d_{\mathrm{geom}}(\pi)e^{-m\beta}/Z$ ($1 \le m \le q$), where $Z := 1 + d_{\mathrm{geom}}(\pi)\sum_{m=1}^q e^{-m\beta} = e^{B_{q, d_{\mathrm{geom}}(\pi)}(\beta)}$. Then for **EVERY** strongly connected $\mathrm{QFree}(q)$ digraph $D$ and **EVERY** $\beta \ge 0$:
   $$\Phi_{\mathrm{Sink}}(D, \pi; \beta) \;\ge\; B_{q, d_{\mathrm{geom}}(\pi)}(\beta) \;+\; \sum_{m=1}^q c_m\Bigl(H(X_m \mid X_0) - \log d_{\mathrm{geom}}(\pi)\Bigr) \;-\; H_\beta(T \mid X_0, X_T), \tag{B5.5}$$
   where every excess term $H(X_m \mid X_0) - \log d_{\mathrm{geom}}(\pi) \ge 0$! Consequently, if $D$ is **$q$-shortcut-free** (meaning the supports of $I, P, P^2, \dots, P^q$ are pairwise disjoint, so $H_\beta(T \mid X_0, X_T) = 0$ identically), then
   $$\Phi_{\mathrm{Sink}}(D, \pi; \beta) \;\ge\; B_{q, d_{\mathrm{geom}}(\pi)}(\beta) \;\ge\; B_{q, d}(\beta) \qquad (\forall \beta \ge 0). \tag{B5.6}$$

*Proof.*
1. Plug $Q = (1 - \alpha) I + \alpha P$ with $\alpha = \frac{d_{\mathrm{geom}}(\pi)e^{-\beta}}{1 + d_{\mathrm{geom}}(\pi)e^{-\beta}}$ into the Exact Primal Variational Principle `(B1.2)`. Since $I$ and $P$ have disjoint supports (no self-loops), $H(Q_{i,\cdot}) = H_2(\alpha) + \alpha \log d^+(i)$, and $\sum_{i,j} \pi_i Q_{ij} d_D(i, j) = \alpha$ (since $d_D(i, j) = 1$ on $\operatorname{supp}(P)$). Hence
   $$\Phi_{\mathrm{Sink}}(D, \pi; \beta) \ge H_2(\alpha) + \alpha\log d_{\mathrm{geom}}(\pi) - \beta\alpha = \log\bigl(1 + d_{\mathrm{geom}}(\pi)e^{-\beta}\bigr).$$
   Comparing the $O(e^{-\beta})$ coefficient as $\beta \to \infty$ gives `(B5.2)` directly! (Alternatively, apply Jensen's inequality directly to $\Psi_{\mathrm{Osb}}(\theta; \pi) = \sum_{i\to j}\pi_i P_{ij}\cdot \frac{d^+(i)\sqrt{\pi_j}}{\sqrt{\pi_i}}e^{\theta_i - \theta_j}$: $\log\Psi_{\mathrm{Osb}} \ge \sum_{i\to j}\pi_i P_{ij}(\log d^+(i) + \frac{1}{2}\log\pi_j - \frac{1}{2}\log\pi_i + \theta_i - \theta_j) = \sum_i \pi_i \log d^+(i)$ because $\pi^\top P = \pi^\top$ cancels both $\frac{1}{2}\log\pi$ and $\theta$!)
2. For any oriented graph ($A + A^\top \le J - I$), $\pi^\top A \pi = \frac{1}{2}\pi^\top(A + A^\top)\pi \le \frac{1}{2}(1 - \|\pi\|_2^2)$. Meanwhile $\pi^\top P = \pi^\top$ and $P_{ij} = A_{ij}/d^+(i) \le A_{ij}/d$ give
   $$\|\pi\|_2^2 = \pi^\top P \pi \le \frac{1}{d}\,\pi^\top A \pi \le \frac{1}{2d}\bigl(1 - \|\pi\|_2^2\bigr) \implies (2d + 1)\|\pi\|_2^2 \le 1 \implies H(\pi) \ge H_2(\pi) = -\log\|\pi\|_2^2 \ge \log(2d + 1).$$
3. Define the **time-reversed Markov kernel** $P^*_{ij} := \frac{\pi_j P_{ji}}{\pi_i}$, which is row-stochastic with $\pi^\top P^* = \pi^\top$ and supported on $A^\top$. Its stationary conditional entropy equals that of $P$:
   $$\sum_{i=1}^n \pi_i H(P^*_{i,\cdot}) = -\sum_{i,j} \pi_j P_{ji}\log\frac{\pi_j P_{ji}}{\pi_i} = -\sum_{j,i} \pi_j P_{ji}\log P_{ji} - \sum_j \pi_j\log\pi_j + \sum_i \pi_i\log\pi_i = \sum_j \pi_j \log d^+(j) = \log d_{\mathrm{geom}}(\pi)!$$
   If $D$ is oriented of diameter $2$, then $I$, $P$, and $P^*$ have **pairwise disjoint supports** ($I$ on $d_D = 0$, $P$ on $d_D = 1$, $P^*$ on $d_D = 2$ since $j \to i$ implies $d_D(i, j) = 2$!). Plugging $Q = c_0 I + c_1 P + c_2 P^*$ with $(c_0, c_1, c_2) = (1, d_{\mathrm{geom}}e^{-\beta}, d_{\mathrm{geom}}e^{-2\beta})/Z$ into `(B1.2)` gives
   $$\Phi_{\mathrm{Sink}}(D, \pi; \beta) \ge H(c) + (c_1 + c_2)\log d_{\mathrm{geom}}(\pi) - \beta(c_1 + 2c_2) = \log\bigl(1 + d_{\mathrm{geom}}(\pi)(e^{-\beta} + e^{-2\beta})\bigr) = B_{2, d_{\mathrm{geom}}(\pi)}(\beta).$$
   The exact same substitution on a $C_{q+1}$-covered $\mathrm{QFree}(q)$ digraph (where $d_D(i, j) = q$ on $\operatorname{supp}(P^*)$) gives $\log(1 + d_{\mathrm{geom}}(\pi)(e^{-\beta} + e^{-q\beta}))$.
4. Plug the mixture $Q := \sum_{m=0}^q c_m P^m$ (stationary: $\pi^\top Q = \pi^\top$) into `(B1.2)`. By the chain rule for Shannon entropy on $(X_0, T, X_T)$ (with $T \perp X_0$):
   $$H(X_T \mid X_0) = H(T, X_T \mid X_0) - H(T \mid X_0, X_T) = H(c) + \sum_{m=1}^q c_m H(X_m \mid X_0) - H_\beta(T \mid X_0, X_T).$$
   Meanwhile, because every $m$-step walk has length $m \ge d_D(X_0, X_m)$, the expected distance satisfies $\mathbb{E}[d_D(X_0, X_T)] \le \sum_{m=1}^q m c_m$. Since $H(c) + \sum_{m=1}^q c_m(\log d_{\mathrm{geom}}(\pi) - m\beta) = \log Z = B_{q, d_{\mathrm{geom}}(\pi)}(\beta)$, substituting into `(B1.2)` gives `(B5.5)`! Finally, for every $m \ge 1$, the Markov property + stationarity gives
   $$H(X_m \mid X_0) \;\ge\; H(X_m \mid X_0, X_{m-1}) \;=\; H(X_m \mid X_{m-1}) \;=\; H(X_1 \mid X_0) \;=\; \log d_{\mathrm{geom}}(\pi),$$
   so every summand $H(X_m \mid X_0) - \log d_{\mathrm{geom}}(\pi) \ge 0$! When $D$ is $q$-shortcut-free, $(X_0, X_T)$ uniquely determines $T$, so $H_\beta(T \mid X_0, X_T) = 0$ and `(B5.6)` follows immediately. $\square$

---

### B5. Surviving Open Conjectures & Exact `CH(q)`–`SNC` Thermodynamic Interpolation `[OPEN]`

Both surviving Sinkhorn conjectures passed **100%** of all tests in [verify_slot8_resolvent_sinkhorn.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot8_binary_resolvent_sinkhorn/verify_slot8_resolvent_sinkhorn.py) (`0` violations across `3,408` circulants, `8/8` non-circulant regular atoms incl. `W43 §§3–4` and `W_d^{(L)}`, `13/13` irregular/adversarial graphs incl. Kills B1–B3, `D21_60v`, `D30_144v`, `W43 §5`, `TT_8+G_4`, `T8_diam2`, `C4[I2,I3,I2,I3]`, plus deterministic SA with `31` valid irregular moves and `18,000+` $d$-out-regular SNC SA moves):

| Graph (`pi_suite`, all `0` violations) | $n$ | $q$ | $d$ | $c_1^{\mathrm{Osb}}(D,\pi)$ | $d_{\mathrm{geom}}(\pi)$ | $H(\pi)$ | $\min_{\beta \in \{0,0.3,1,2.5,5\}}(\Phi_\pi - B_{q,d})$ | $H_1(T \mid X_0, X_T)$ |
| :--- | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| `C7+clone_8v` *(Kill B1)* | 8 | 3 | 2 | 2.000 | 2.000 | 2.0449 | **`+0.00001`** | 0.1265 |
| `C9+clone_10v` *(Kill B1)* | 10 | 4 | 2 | 2.000 | 2.000 | 2.2742 | **`+0.00001`** | 0.1515 |
| `Eul D21(2,13)` *(Kill B2)* | 52 | 6 | 8 | 8.521 | 8.515 | 3.9495 | **`+0.00335`** | 0.4079 |
| `Eul D21(2,11)` *(Kill B3)* | 44 | 5 | 8 | 8.521 | 8.515 | 3.7825 | **`+0.00335`** | 0.4003 |
| `TT_8 + G_4` *(irreg $q=2$)* | 12 | 2 | 4 | 4.393 | 4.372 | 2.4384 | **`+0.00261`** | 0.1552 |
| `T8_diam2` *(diam-2 tourn)* | 8 | 2 | 3 | 3.437 | 3.424 | 2.0731 | **`+0.00291`** | 0.1725 |
| `C4[I2,I3,I2,I3]` *(3-SF)* | 10 | 3 | 2 | 2.449 | 2.449 | 2.2822 | **`+0.00301`** | **0.0000** |
| `C15^{1,2,4,8}` *(Abelian)* | 15 | 3 | 4 | 4.000 | 4.000 | 2.7081 | **`+0.00009`** | 0.2712 |
| `D21(1,4)_12v` | 12 | 3 | 3 | 3.377 | 3.366 | 2.4752 | **`+0.00251`** | 0.2195 |
| `D21_60v` | 60 | 3 | 17 | 19.022 | 18.983 | 4.0854 | **`+0.02438`** | 0.4242 |
| `D30_144v` *(prime no-dom)* | 144 | 3 | 42 | 44.725 | 44.589 | 4.9648 | **`+0.05177`** | 0.4433 |
| `C7_sep3_15v` *(`D27`)* | 15 | 3 | 3 | 3.856 | 3.810 | 2.6729 | **`+0.00576`** | 0.2181 |
| `W43_sec5_k2` | 41 | 2 | 12 | 16.898 | 16.827 | 3.7084 | **`+0.05567`** | 0.2282 |

**Conjecture B6 (`[OPEN]` — Repaired $\pi$-Weighted Sinkhorn Majorization):** For every strongly connected $\mathrm{QFree}(q)$ digraph $D$ with $\delta^+(D) \ge d$ and simple random walk stationary distribution $\pi$,
$$\Phi_{\mathrm{Sink}}(D, \pi; \beta) \;\ge\; B_{q, d}(\beta) \qquad (\forall \beta \ge 0).$$
*(Special case: for every $d$-regular $\mathrm{QFree}(q)$ digraph, $\pi = \frac{1}{n}\mathbf{1}$, reducing to unweighted regular Sinkhorn majorization.)*

**Why Conjecture B6 Is Deep (Exact Boundary Calibration):** On any $d$-out-regular $\mathrm{QFree}(q)$ digraph, Theorems B1 and B2(4) show that the single convex curve $\beta \mapsto \Phi_{\mathrm{Sink}}(D, \pi; \beta) - B_{q, d}(\beta)$ interpolates smoothly between TWO famous open conjectures in digraph theory:
- **$\beta = 0$ boundary:** $\Phi_{\mathrm{Sink}}(D, \pi; 0) \ge B_{q, d}(0) \iff H(\pi) \ge \log(qd + 1)$, which implies full unrestricted **Caccetta–Häggkvist $\mathrm{CH}(q)$** via $\log n \ge H(\pi) \ge \log(qd+1)$! (Already proved unconditionally at $q = 2$ in 3 lines by Theorem B5(2)!)
- **$\beta \to \infty$, $O(e^{-\beta})$ boundary:** **Exact zero cancellation** $d e^{-\beta} - d e^{-\beta} = 0$ via $r_i^{\mathrm{Osb}}(\pi) = c\sqrt{\pi_i}$ (Theorem B2(4))!
- **$\beta \to \infty$, $O(e^{-2\beta})$ boundary:** $\Phi_{\mathrm{Sink}}(D, \pi; \beta) - B_{q, d}(\beta) = (\mathbb{E}_{i\sim\pi}[|N_2^+(i)|] - d)e^{-2\beta} + O(e^{-3\beta})$, which implies the **Stationary-Weighted Seymour Second Neighborhood Inequality** $\mathbb{E}_{i\sim\pi}[|N_2^+(i)|] \ge d$ (hence Seymour's Second Neighborhood Conjecture for ALL $d$-out-regular oriented graphs — and the Average Second Neighborhood Inequality $\frac{1}{n}\sum_i |N_2^+(i)| \ge d$ for all $d$-regular oriented graphs)!

---

## Part III: Lean-Ready Formalization Blueprints

*(Read-only specification — no `.lean` files were edited.)*

### Track A Lean Blueprint (Target: `LeanCH/DATG/BinarySchurResolvent.lean`, extending `P57` / `AnalyticResolventDATG.lean`)
1. `theorem split_schur_real_imag_defect`: Given finite-dimensional unitary Schur form $T = \Lambda + N$ of $B|_{v^\perp} = -\frac{1}{2}G_P + K_P$ with $N$ strictly upper triangular, proves $\sum_{k=2}^n x_k^2 + \frac{1}{2}\|N\|_F^2 = \frac{1}{4}\|G_P\|_F^2 \le \frac{a(1-2a) - \sigma^2}{2}$ and $\sum_{k=2}^n y_k^2 + \frac{1}{2}\|N\|_F^2 = \|K_P\|_F^2 \le \frac{a - \sigma^2}{2}$ (via `trace_sq_strictUpperTriangular = 0`).
2. `theorem commutator_eq_GP_KP` & `theorem perron_eberlein_nonnormality_lb`: Proves $[B, B^\top] = [G_P, K_P]$ by `ring` / matrix algebra and $\|[G_P, K_P]\|_F \le \sqrt{2}\|N\|_F(2a + \|N\|_F)$ via `norm_commutator_strictUpperTriangular` ($\|[N, N^*]\|_F \le \sqrt{2}\|N\|_F^2$).
3. `lemma mobius_rhp_const3_zone` & `lemma mobius_rhp_zero_linear_bound`: Pure `nlinarith` / `positivity` proofs of Lemma A2a ($s \le \frac{1}{36}$) and Lemma A2b ($C = 24, p = 5$) using the exact identity `3 - 18*r + 96*r^3 = 3*(1 - 4*r)^2*(1 + 2*r)`.
4. `theorem l09_schur_rhp_upgrade_q3` & `theorem l09_schur_rhp_upgrade_q4`: Imports `P57` (`AnalyticResolventDATG.lean`) and verifies the four exact `ℚ` Bernstein endpoint polynomials (`min > 0`) via `norm_num`, proving `2 * tr(M_R^3) ≥ B_q'''(R, a)` for all $R \in [0, 1/a)$ whenever $\tau_{\mathrm{im}} \le \frac{c_0^{[q]}(a) + a\Delta_{\mathrm{SN}}}{3(a - \Delta_{\mathrm{SN}})}$.
5. `theorem four_sector_binary_separation_R4e` & `theorem resolvent_orientation_congruence_R4f`: Pure finite-sum / matrix-inverse identities requiring zero spectral theory.

### Track B Lean Blueprint (Target: `LeanCH/DATG/SinkhornMetricDATG.lean`)
1. `theorem sinkhorn_girth_repulsion` (`(M.2)`) and `theorem sinkhorn_primal_dual_kl` (`(B1.1)`–`(B1.2)`): Pure finite-sum identities using `Finset.sum_sub_distrib` (gauge cancellation of $\log r_i - \log r_j$) and Gibbs' inequality $D_{\mathrm{KL}} \ge 0$.
2. `theorem sinkhorn_thermodynamic_conservation` (`(B1.4)`): Envelope derivative on convex dual $F_\beta(u(\beta), v(\beta))$ + FTC on $[0, \infty)$.
3. `theorem abelian_cayley_ball_growth_kneser` & `theorem abelian_cayley_sinkhorn_majorization` (Theorem B4): Induction on `Fintype.card G` using Kneser's theorem + `Finset.sum_by_parts` (Abel summation).
4. `theorem stationary_renyi2_oriented_entropy` (Theorem B5(2)): 10-line Lean proof of $H(\pi) \ge H_2(\pi) \ge \log(2d+1)$ using `Real.log_le_log` and $\pi^\top A \pi \le \frac{1}{2}(1 - \|\pi\|_2^2)$.
5. `theorem pi_sinkhorn_one_step_osborne`, `theorem pi_sinkhorn_diam2_closure`, and `theorem pi_sinkhorn_shortcut_ambiguity_master` (Theorem B5(1,3,4)): Direct substitutions of $Q = (1-\alpha)I + \alpha P$, $Q = c_0 I + c_1 P + c_2 P^*$, and $Q = \sum_{m=0}^q c_m P^m$ into `sinkhorn_primal_dual_kl`!

---

## Part IV: Wall & Disproof Audit (`W01`–`W44`, `D01`–`D52`)

| Ledger ID | Relation to Wave 11 Slot 8 Findings |
| :--- | :--- |
| **`D13`** (`K_4 \square K_3` Pauli) & **`D16`** (`C_4^{hd}`, fractional `L09` killers) | **Strictly separated by Theorem A5 (`R4e`):** `0.9 C_7` (`-0.00017`), `C_4^{hd}` (`-0.01214`), and `K_4 \square K_3` (`0.5 tr(M^3) = -5/1152`, `48` negative entries in $M_R$) all fail binary four-sector positivity `R4e`, while 6/6 binary $\mathrm{QFree}(3)$ digraphs pass. |
| **`D21` / `W43`** (`D21(k, qk+1)`, `D21_60v`, `W43 §§3–5`) | Eulerian blowups of `D21(2, 13)` and `D21(2, 11)` deliver **Kills B2 & B3** against unweighted rate & average-degree Sinkhorn. Conversely, **ALL** of `D21(1,4)`, `D21_60v`, `W43 §§3–4` (regular), and `W43 §5` (irregular) pass **$\pi$-weighted Sinkhorn Conjecture B6** with strictly positive margins (`+0.00251` to `+0.05567`). |
| **`D27` / `D30`** (Twisted gadgets & `D30` 144v prime no-dom) | In Track A, `D27` (`C7_sep3`, `C10_5pair`) and prime saturated graphs (`prime_1/2/4`) enjoy the largest Theorem A3 Schur threshold gains (**$2.65\times$–$4.44\times$**), yet remain outside the spectrum+$\|N\|_F^2$ window (confirming Theorem A4). In Track B, `D30_144v` and `C7_sep3_15v` pass $\pi$-weighted Sinkhorn with large slacks (`+0.05177`, `+0.00576`). |
| **`D33` / `D40` / `W34` / `W42`** (`EQC(2)`, `SNC`, local neighborhood barriers) | Theorem B2(3)–(4) reveals the exact analytical link: at $O(e^{-2\beta})$, regular unweighted Sinkhorn is equivalent to **Average `EQC(2)`** ($\frac{1}{n}|N_2(D)| \ge d$), and non-Eulerian $d$-out-regular $\pi$-weighted Sinkhorn is equivalent to **Stationary `SNC`** ($\mathbb{E}_\pi[|N_2^+|] \ge d$). Local `W43` violations of vertexwise `EQC(2)` (e.g. `W_d^{(L)}` with $\min |N_2^+| = d - 1$) STILL have positive global/stationary averages (`+1/(2d-1)`), explaining why `W43` does not kill B6. |
| **`D51` / `V44` / `P57` / `L09`** (`sec10_resolvent.tex`, `AnalyticResolventDATG.lean`) | Track A strictly upgrades `Thm 10.2(2)(c)`'s RHP ceiling by $1.67\times$–$4.44\times$ (Theorem A3) with zero-subdivision rational Bernstein proofs compatible with `P57`, while proving Theorem A4 (`[OBSTRUCTED]`): eigenvalues + $\|N\|_F^2$ alone hit a hard wall at $\tau_{\mathrm{im}} \le 0.082 < 0.138$, pinpointing that future `L09` progress MUST inject entrywise `R4e` / `R4f` structure directly into the trace. |
| **`P02` / `W10` / `W19` / `W24` / `W32`** (Equalized binary `QFree(3)` normal-closure / moment-cone walls) | Consistent with `P02` (no normal equalized zero-diag $\mathrm{QFree}(3)$ at $a \ge \frac{1}{3}$), every zero-diag non-normal kernel gains $\Delta_{\mathrm{SN}} > 0$ in Theorem A3, but `BLK_SAT24[hd]` shows $\Delta_{\mathrm{SN}}$ can shrink to $4.38 \times 10^{-4}$ near the boundary — so `P02` does not provide a uniform $\Delta_{\mathrm{SN}} \ge \Delta_{\mathrm{SN}}^*$ gap. In Track B, the $\pi$-weighted Markov–Sinkhorn Master Formula `(B5.5)` escapes moment-cone / spectral walls altogether by staying strictly inside finite-graph Shannon entropy + shortest-path geometry, isolating $H_\beta(T \mid X_0, X_T)$ (shortcut ambiguity) as the sole remaining obstruction to unrestricted `CH(q)`. |
